From Candidate Require Import ProofBatch0002 ProofBatch0076 ProofBatch0073 ProofBatch0057 ProofBatch0000 ProofBatch0013 ProofBatch0023 ProofBatch0012 ProofBatch0003 ProofBatch0069 ProofBatch0020 ProofBatch0046 ProofBatch0053 ProofBatch0068 ProofBatch0039 ProofBatch0038 ProofBatch0054 ProofBatch0001 ProofBatch0067 ProofBatch0045 ProofBatch0056 ProofBatch0044 ProofBatch0051 ProofBatch0011 ProofBatch0006 ProofBatch0040 ProofBatch0028 ProofBatch0070 ProofBatch0071 ProofBatch0055 ProofBatch0130 ProofBatch0134 ProofBatch0088 ProofBatch0019 ProofBatch0128 ProofBatch0133 ProofBatch0079 ProofBatch0074 ProofBatch0089 ProofBatch0062 ProofBatch0124 ProofBatch0087 ProofBatch0036 ProofBatch0026 ProofBatch0024 ProofBatch0033 ProofBatch0052 ProofBatch0066 ProofBatch0035 ProofBatch0084 ProofBatch0092 ProofBatch0094 ProofBatch0077 ProofBatch0117 ProofBatch0064 ProofBatch0075 ProofBatch0058 ProofBatch0029 ProofBatch0021 ProofBatch0034 ProofBatch0118 ProofBatch0007 ProofBatch0018 ProofBatch0116 ProofBatch0047 ProofBatch0080 ProofBatch0086 ProofBatch0025 ProofBatch0127 ProofBatch0014 ProofBatch0115 ProofBatch0090 ProofBatch0010 ProofBatch0104 ProofBatch0102 ProofBatch0078 ProofBatch0032 ProofBatch0131 ProofBatch0004 ProofBatch0081 ProofBatch0061 ProofBatch0083 ProofBatch0129 ProofBatch0072 ProofBatch0059 ProofBatch0063 ProofBatch0060 ProofBatch0042 ProofBatch0082 ProofBatch0022 ProofBatch0037 ProofBatch0043 ProofBatch0005 ProofBatch0031 ProofBatch0101 ProofBatch0091 ProofBatch0123 ProofBatch0122 ProofBatch0103 ProofBatch0120 ProofBatch0125 ProofBatch0126 ProofBatch0132 ProofBatch0113 ProofBatch0114 ProofBatch0119 ProofBatch0099 ProofBatch0048 ProofBatch0096 ProofBatch0097 ProofBatch0085 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE Require Parameters.

Module Qz3600.
Import Qz4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.

Import Qz18ac Qz18ad Qz161 Qz1642.
Import pan_commonProps.
Import Qz18b0 Qz18af.
Import Qz18ef Qz18ee Qze51 Qz1444 Qz14f4.

Import HostMemory.
Import Qz3395 Qz35fa.
Theorem mark_keeps_untouched (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
untouched_storage s tx fence ->gas_cell t tx 32=gas_cell s tx 32 ->
untouched_storage t tx fence.
Proof.
intros R Member Different Slot M T K V Run ((tab & TxName & (Dom & Field) & Root & Below & End) & Next) Preserve.
split.
- refine(mark_keeps_storage s t bs tx msg fence first owns in_block row dst key value ret R Member Different Slot M T K V Run _ Preserve).
exists tab;exact(conj TxName(conj(conj Dom Field)(conj Root(conj Below End)))).
- intros a Name;rewrite Preserve,Field in Name;injection Name as <-.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.

unfold gas_cell.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact(Next _ Field)|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz3600.

Module Qz3601.
Import Qz3.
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
Import Qzd6a Qzdb Qz1edc Qz172a Qz46 Qzd57 Qzdd7 Qz260 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.

Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3395 Qz3600 Qzf76 Qz1f18 Qz17 Qz19d Qz1a3 Qz1 Qz39b Qz6af.
Theorem mark_keeps_rollback (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns tx 72 ->owns log journal_bytes ->
owner_journal s tx log ->untouched_storage s tx fence ->
owner_journal t tx log /\untouched_storage t tx fence.
Proof.
intros Group Member Side Slot M T K V Run Tx Log OldJournal St.
pose proof Group as(hp & _ & fresh & _ & H & Al & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _ & _ & _ & Bounds).
destruct(setter_layout_globals s t hp ret M H Al Max Run)as(_ & (top & Last & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns in_block row dst key value ret
Group Member Slot M T K V Run))as Keep.
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72 _ Tx).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
2:{ refine(mark_keeps_untouched s t bs tx msg fence first owns in_block row dst key value ret
Group Member _ Slot M T K V Run St (Cells 32 ltac:(lia))).
destruct in_block as[[]|];try exact I;cbn[List.In]in Side;lia. }
destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals t)journal_key=Some(ValWord n))
by(rewrite(set_journal_globals s t _ (proj1 M) Run _ (or_introl eq_refl));exact Count).
destruct(Bounds _ _ Log)as(_ & _ & Below).
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(Keep log journal_bytes _ Log).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c s t tx log hp n top n H Count (N.le_refl _) Old Last (proj1 Grow) Next D B _ Cells _).
* intros off r I Field Ready b len x Seg In.
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Ne:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact Logic.I. intros ->;cbn[List.In]in Side,I;lia. }
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret spec j r hp
Group Member Nj Ne Slot ltac:(now rewrite Off) (proj1 Ready) M T K V Run b len x Seg In).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & prevKey & val & Cell & K0 & V0 & off & I & Dom & Link).
exists tab,prevKey,val;rewrite !Record by lia.
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Link|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz3601.

Module Qz3602.
Import Qzdea.
Import Qz3.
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
Import Qzd6a Qzdb Qz1edc Qz172a Qz46 Qzd57 Qzdd7 Qz260 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.

Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3395 Qz3600 Qzf76 Qz1f18 Qz17 Qz19d Qz1a3 Qz1 Qz39b Qz6af.

Import Qz1a7a Qz3601 Qz1a78 Qz66d Qzefd Qz1a52 Qz11fa Qz30dc Qz170c Qz9f7 Qz18ac Qz6b5.

Definition mark_query (s:S)(side:option bool)row dst key (owns:word 64->N->Prop):=
match side with
| None => True
| Some block => (block=true ->row=account_index_table) /\
(query_tx_key s dst key \/ (w2n key+record_key_size row<=dimword 64 /\
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a)))
end.
Theorem mark_fee_links (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns bs 80 ->owns fence(w2n first-w2n fence) ->mark_query s in_block row dst key owns ->
owns tx 72 ->owns log journal_bytes ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Group Member Side Slot M ArgD Key Val Run BsOwn FenceOwn Query TxOwn Log (Links & J) St.
destruct(mark_keeps_rollback s t bs tx msg fence first owns log in_block row dst key value ret
Group Member Side Slot M ArgD Key Val Run TxOwn Log J St)as(Jt & Stt).
refine(conj(conj _ Jt)Stt).
destruct in_block as[block|].
{ destruct Query as(Only & Q).
destruct block;[exact(payment_runtime_set_by s t bs tx msg fence first owns true row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)|
exact(payment_runtime_set_by s t bs tx msg fence first owns false row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)]. }
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns None row dst key value ret Group Member Slot M ArgD Key Val Run))as W.
destruct Group as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(row_binding_member s msg _ _ row Warm Member)as(pre & r & post & WarmEq & ((_ & Dptr) & _)).
cbn[mark_holder]in Slot;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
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
exact(reusable_set_segment s t hp r key value ret (proj1(proj1 Gr r It)) H Max M ArgD Key Val Run b len a
Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
destruct(setter_layout_globals s t hp ret M H A Max Run)as(Names & (top & Pt & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns L Cold Pt (proj1 Grow)
_ _ Dom Byte Links);rewrite Names by(cbn;tauto);assumption.
Qed.
End Qz3602.

Module Qz3603.
Import alignment.
Import Qz339b Qz3602 Qz35fd Qz35fa Qz353f Qz1e28 Qzdd7 Qzd64 Qzd5c Qz66d Qzdf9.
Import Qz1e2f Qz4c8 Qz352.
Import Qzd8a Qz2e4 Qz4c9 Qz1e27 Qz1e32 Qz1e39 Qz18c6 Qz18c7 Qz18ca Qz339a Qz18c9 Qz4c6 Qz5e6 Qz1e20 Qzea1 Qz1e2e.
Import Qz3399.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qze5 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import extra.
Import Qz973 Qz6b0 Qz9fd Qz1e25 Qz1e28 Qz972 Qz18c5 Qz66d Qzd64 Qz889 Qz6b5 Qz6b3 Qzd66 Qz183 Qz992 Qz7f Qz6b7 Qz2f5.
Import Qz1e29 Qz1e26 Qz3396.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal (s t:S) side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder side bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
mark_query s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q (Seed & Fee & St) Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed))) Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached Qz1d.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow (proj1 Seed))as Post.
destruct Seed as(Seed & Saved);destruct KeyAt as(bs0 & Bs0 & Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
set(key:=block_key_address bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(mark_journal call z (Some false) (Build_record_table 40 52 56 8) dst key (n2w 1) v Sub
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(cbn;tauto) Slot Mx Dst Key Val Eval _ (conj Seed Saved) Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped x ->
(field=Qz972.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow (Seed & Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key & Named & Query).
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_journal call z (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v Sub
ltac:(now left) ltac:(now left) Slot M D K V Eval _ (conj Seed Saved) Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(mark_journal call z (Some true) account_index_table dst key (n2w 1) v Sub
ltac:(apply in_or_app;right;now left) I Slot M D K V Eval _ (conj Seed Saved) Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Qz3603.

Module Qz3604.
Import Qz35fd Qz35fc Qzdd7 Qz260.
Import Qz3603.
Import Qz1e2f Qz4c8 Qz352.
Import Qzd8a Qz2e4 Qz4c9 Qz1e27 Qz1e32 Qz1e39 Qz18c6 Qz18c7 Qz18ca Qz339a Qz18c9 Qz4c6 Qz5e6 Qz1e20 Qzea1 Qz1e2e.
Import Qz3399.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qze5 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import extra.
Import Qz973 Qz6b0 Qz9fd Qz1e25 Qz1e28 Qz972 Qz18c5 Qz66d Qzd64 Qz889 Qz6b5 Qz6b3 Qzd66 Qz183 Qz992 Qz7f Qz6b7 Qz2f5.
Import Qz1e29 Qz1e26 Qz3396.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).



Theorem warm_phase_journal (en u z:S) q args p ls rt o lower:
mapped en ->frame_record ev ->dispatch_phase msg addresses ev en owns q (strlit "warm_address") u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer (strlit "warm_address")=true ->calls_here q (strlit "warm_address") args ->
reached dispatch_body en q u ->Qz7e.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->finish_or_error o ->
lower<=clock z ->active_child call ev ->P call ->
active_child en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(outer_dispatch_cold q _ args W Outer Here eq_refl). }
unfold dispatch_buffer_site in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(delegated_read_shape q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(copied_warm_shape q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(copied_warm_preserves mid u z q key ev p ls rt o lower P (fun _=>False)
(proj1(path_mapped _ _ _ _ M Path)) Name At Warm Enter Ac Run Flow Time Seed _ (path_mapped _ _ _ _ M V) _)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal (@globals _ _) Same) (f_equal (@memaddrs _ _)Same) (f_equal (@be _ _)Same)
(fun a _ _=>f_equal (fun m=>m a)(f_equal (@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:ordinary_warm_target s msg dst).
{ assert(EvMid:active_child mid ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev Path));exact Active. }
exact(copied_warm_target_before_set mid u s q ev msg dst (proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _ (path_mapped _ _ _ _ M V) Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None (Build_record_table 152 20 24 4) dst key (n2w 1) ret Sub ltac:(now left) I (proj1 Target) Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec (proj1 Old) Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top addresses Al Size)].
Qed.
End Storage.
End Qz3604.

Module Qz3605.
Import Qz35fd Qz35fc Qzdd7 Qz260 Qzd57.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz45b Qz5f Qz2ac Qz4ff Qz6cf Qz484 Qz482 Qz481 Qz63 Qz7e Qz17 Qz466 Qzf0b Qz18be Qz1599 Qz67b Qz18b7 Qz175c Qz18b4 Qz4b Qz162 Qzc2d Qzc30 Qz46 Qz1 Qz2b7 Qz2ff Qz22 Qz5 Qz3 Qz6cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4c9 Qz18d4 Qz464 Qz51 Qz50 Qz18c0 Qz31f Qz9ff Qz2a5 Qz2f5 ProtectedGlobal Qz18e4 Qz954 Qz31c Qz945 Qz17bd Qz1a2.
Import Qz9b7 Qz45f Qz972 Qz18c5.

Import Qz18e6 Qz18e5 Qz3393 Qz2c81 Qz3392 Qz338a Qz1d Qze5 Qzdb Qz46 Qzdf8 Qz12c7 Qz1a3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz7e.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1d.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(checked_callee_tree x z f args body ls rt r P lower account_atom account_leaf 5 M _ _ _ Non
(account_writer_checked f W NC NB) Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
exact(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
split.
+ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Qz3605.

Module Qz3606.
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
Import Qzd6a Qzdb Qz1edc Qz172a Qz46 Qzd57 Qzdd7 Qz260 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.

Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_scratch (e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Start BS Size Owned Prefix Group H Last Grow Bs Ts D B Keep Below Key (Links & OldJournal) St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a L Fit;apply Keep;lia).
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_links_window e site bs tx msg fence first hp top owns key 64 low
Group H Last Grow ltac:(right;split;lia) (or_introl Owned) Bs Ts D B Start (or_intror Prefix) Keep Links).

- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & Width & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
key 64 b len Owned Seg)as Away.
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
(n2w 88) (w2n bs+80-88) b len Prefix Seg)as LowGap.
unfold segment_apart in LowGap;change(w2n(n2w 88:word 64))with 88 in LowGap.
unfold contained_word in In;unfold segment_apart in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & k & val & Cell & K & V & off & I & Dom & Slot).
exists tab,k,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz3606.

Module Qz3607.
Import Qz35fd Qz3606 Qzdd7 Qz260 Qz3605 Qz339d Qz1915 Qzd0d Qzdf9.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz889 Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qze5 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Definition journal_read_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz7e.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & tab & ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(reached_trans _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
destruct Seed as(Seed & Fee & St).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BSKey KeyLog
_ _ (proj1(proj1(proj1 Seed))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.
End Qz3607.

Module Qz3608.
Import Qz35fd Qz3606 Qzdd7 Qz260 Qz3605 Qz339d Qz1915 Qzd0d Qzdf9.
Import Qz4b9 Qz51 Qz6d1 Qz4ac.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d7b Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18f7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qzd63 Qz18b1 Qz18ef Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz18d4 Qz18c0 Qz466 Qz461.
Import Qz18ee Qz18f3 Qz18af Qz9fd Qz9f7.
Local Opaque evaluate guest_table guestAst.

Import Qz2d7d Qz18f3 Qz1e76 Qz2d7e.

Import Qz3393 Qz3391 Qz3386 Qz1aae Qz175c Qz18cf Qzdfe Qz4c6 Qz1da2 Qz6d8 Qz9e0 Qz38f Qze5 Qz4b Qz2d9d Qz18ee Qz46 Qz1830.
Section Witness.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en (s t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->opened_child_layout after ev ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth dispatch_body en ->reached dispatch_body en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->launch_flow r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root (Rec & _ & rec0 & Cur & Ahead) At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)) & Fee & St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=guest_table)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(path_code _ _ C _ _ Hit)as Code.
destruct(witness_flow_return s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:input_nibble_order (set_clock k s0) w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read s w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
pose proof(account_witness_registered_owned input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(witness_word_kept s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
assert(Check:List.forallb(Qz2f5.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns (block_key_address bs) (w2n w)
Le BSKey KeyLog _ Prefix (proj1 Gr) Ptr Top (proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) Dom Byte (fun a Lw Hi _=>Keep a Lw Hi) LogBefore
(run_keeps_key _ _ (proj1 Check)(after_block_read,s) Code (proj2 Check) _ _ Run) Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(account_witness_index_separation input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa _ ltac:(lia) BT Ix Run Cut).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub (proj1 Gr))(proj2 Gr)).
- split.
+ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval (set_clock k s0) s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,s) Code eq_refl _ _ Run)
Name Keep (proj1 Gr) Cold Cache)).
+ split.
* destruct(regular_rows_older s t bs tx msg fence first owns h (proj1 Gr) Prefix Ptr Q Dom Byte (eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia) High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(account_row_at_heap t bs tx msg fence first owns h top (proj1 Grt) Top Rows)))).
* destruct(reached_depth_record_order _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth s _ (path_code _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite frame_slot_offset by lia;reflexivity).
split.
-- exact(eq_trans(witness_high_cell input ctxt s0 k en s t v nib (ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia) Ptr Max Sp ltac:(lia) U Pa Cut Bound ltac:(lia) Run) Link).
-- assert(Eq:forall i,i<=168 ->gas_cell t msg i=gas_cell s msg i).
{ intros;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Qz3608.

Module Qz3609.
Import Qz33ab Qz35fd Qz35fe Qz35ff Qz3604 Qz3605 Qz3603 Qz3607 Qz3608 Qzd57.
Import Qz1e30 Qz5e6.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.
Import Qz339c Qz18c5.
Import Qz339d Qzd6b Qzd62 Qz9ec.
Import Qz3394.
Import Qz339e Qzebb Qz9e0 Qz6de Qz437 Qz1e18 Qz46.
Import Qz12c7.
Import Qz339a Qz4c9 Qz6c3 Qzdcc Qz352 Qz1a2 Qz2f5.
Import Qz31f.
Import Qz3393 Qz18b7 Qz175c Qz18b4 Qz4b5 Qz7e Qz461 Qz4ab Qze7a.
Import Qze8e Qz4c6.
Import Qz339f Qz1915.
Import Qz3391.
Import Qz3388.
Import Qz3390 Qz18f8.

Import Qz322 Qz3238 Qz33a2 Qz13e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qz3 Qz4ab Qz2a5 Qze89 Qz1 Qzebd Qz437 Qzd68 Qzdf8 Qz1757 Qzd8a Qz22 Qz18b4 Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz2ff Qz60f Qz2e4 Qze7a Qze01 Qz390 Qz155e Qz155c Qzd8e Qz7e Qz9ff Qz50 Qz51 Qz33a3 Qz33a7 Qz1a73 Qz1e1e Qz18a4 Qz18a9 Qz1e17 Qz18b7 Qz175c Qz18be Qz1e18 Qz4b9 Qz1a3 Qzf0b Qz1e1c Qz5 Qz1d Qz9df Qz162 Qzde9 Qz1c8 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz338e Qz33a8 Qz3385 Qz329b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet) msg fence first owns /\index_message_separation s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,add_interval
(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal (after:S) frame:=
forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz7e.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->J frame call ->J frame y.

Theorem journal_helpers input ctxt s0 k (after depth:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1d.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->active_child after frame ->mapped depth ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->

w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
delegation_journal after frame ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order (_ & Plain) Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 M);
apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:active_child call frame).
{ unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare depth site x (proj1 M)depth_keeps_active Visit));exact Ev. }
unfold depth_helper in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(entry_reached depth_prepare depth site x _ args dispatch_body ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur (proj1 Data0))as(Recipient & Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o (path_mapped _ _ _ _ M Entry) Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re (proj1 I)) _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,add_interval (message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len)
by(intros b len O;exact(Inc b len (Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r (path_mapped _ _ _ _ M Entry) (Order call Entry) RegionR V H E Run Valid Init).
+ pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(entry_reached depth_prepare depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf) Writer NotCopy Other H E Run Valid Bound
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Sub)) Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower process_child_tail after p sub Decls Begin Origin (reached_trans _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub) Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(entry_reached dispatch_body call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(reached_trans _ _ _ _ _ _ FromCall Inside) CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA (or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_intror eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qz972.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qz972.transaction_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_introl eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(declaration_domain guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0 (reached_trans _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ M Leaf)) Writer E Inside).
Qed.

End Tail.
End Qz3609.

Module Qz360a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz6c3 Qzdb Qz3 Qz2f5 Qz4ab Qze89 Qz1 Qz4b5 Qzdcc Qz12c7 Qzd68 Qz352 Qz46 Qze5 Qzdf8 Qz1757 Qzd8a Qz18b4 Qz45b Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz18bf Qz18c6 Qz2ff Qz2e4 Qze7a Qze01 Qzd8e Qz31f Qz7e Qz9ff Qz461 Qz51 Qz18b7 Qz175c Qz18be Qz4b9 Qz1a3 Qzf0b Qz5 Qz1d Qz9df Qz162 Qz1c8 Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2c75 Qz338a Qz3392 Qz3391 Qz329b Qz3385 Qz3388 Qz4b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3393 Qz1da9 Qz1d8f Qz1dc8 Qz6c4 Qz9ae Qz2f4.
Local Example delegation_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop (call head:S) written:
mapped call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
reached deleg_body call authorizations_loop head ->
heap_ptr_at call written ->written_frame call head written ->Data call ->
(registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation head msg) ->Data head.
Proof.
intros M Rec Region Path H (Names & Dom & Byte & (hp & h & P & Q & Le) & Keep)
((Gr & Ix) & (Cold & Cache) & Fields) Scan.
pose proof(proj1(proj1 Scan))as(top & os & fs & wm & Ptr & A & Max & _).
unfold heap_ptr_at in H,P,Q;rewrite H in P;injection P as <-.
unfold heap_ptr_at in Ptr;rewrite Ptr in Q;injection Q as <-.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48
H Ptr A (conj Le Max) ltac:(lia) ltac:(lia) ltac:(lia) World _ Dom Byte _ Cold Cache).
+ intros k [-> | ->];apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
- refine(transfer_fields_message_write call head bs tx msg fence first addresses written top 48 ev owns (proj1 Gr) Region
H Ptr Le ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte _ _ _ Fields).
+ apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
+ unfold gas_cell;apply Keep;right.
destruct Rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite frame_slot_offset by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.
End Qz360a.

Module Qz360b.
Import Qz67b.
Import Qz51 Qze5 Qz4c8.
Import Qzd6b Qzd62 Qz1822 Qz9e0 Qzf0b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz972 Qz1e30 Qz1e38 Qz1502 Qz9b7 Qzdb Qz2f5 Qz4ab Qz1e2e Qz1e2f Qz1e2d Qz4b5 Qz1da2 Qz1e33 Qz1e35 Qz5e6 Qz4c9 Qz18c8 Qz18c7 Qz1e39 Qz4c8 Qzdcc Qz437 Qz12c7 Qzd68 Qz352 Qz436 Qzdf8 Qzd8a Qz22 Qz31c Qz18b4 Qze9f Qz45b Qz17 Qz38f Qz18e6 Qz1e2b Qz1e32 Qz1e26 Qz1e29 Qz18ca Qz1e2c Qz1e27 Qz18c6 Qz18d3 Qz1e2a Qz2ff Qz60f Qz2e4 Qz4c6 Qz1fed Qz1e40 Qz31f Qz7e Qz9ff Qz1e36 Qz18b7 Qz175c Qz18be Qz4b9 Qz1a3 Qz5 Qz1d Qz9ec Qz1a2 Qz1830 Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws
after depth call frame msg tx log buf dir floor fence first packet stop w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let owns:=add_interval(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->
opened_child_layout after frame ->reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body call ->
active_child call frame ->gas_cell call frame 112=Word msg ->ordinary_recipient_cells call msg bs ->
gas_cell call frame 168=Word w ->ordinary_warm_target call msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
lower<=clock(snd(evaluate(dispatch_body,call))) ->scan call ->
(forall q name xs u p loc sh r z,
dispatch_data_writer name=true ->name<>strlit "memcpy" ->dispatch_outer_site q name=true ->
calls_here q name xs ->reached dispatch_body call q u ->Qz7e.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->finish_or_error r ->active_child sub frame ->
scan sub ->scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory sub a) /\
forall gate,reached dispatch_body call dispatch_alloc gate ->dispatch_warm_header gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo
Origin Root Layout To Eq Entry Active L AtCall HandleCall (FieldCall & HeadCall) MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Mc);apply(scalar_frame_access call frame _ Mc (proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,
dispatch_data_writer name=true ->name<>strlit "memcpy" ->dispatch_outer_site q name=true ->
calls_here q name xs ->reached dispatch_body call q u ->Qz7e.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->finish_or_error r ->active_child sub frame ->
scan sub ->scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(entry_reached dispatch_body call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in *;cbn[set_locals dec_clock set_clock clock]in *;lia. }
pose proof(initialized_bitmap_arenas start u q xs lower M (declaration_base _ _ _ D) U P H Seen TimeU)as Arena.
exact(bitmap_registered_scan u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen) Arena En Ex Out Reg (or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) Pl Bo). }
pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
pose proof(entry_reached q u q u name xs p loc sh (reached_root _ _) H En)as Called.
refine(dispatch_account_scan u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen) W NoCopy OtherName H En Ex Out ltac:(lia) Reg
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ V(reached_trans _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib & Nw & Bound).
destruct(proj1(proj1 Gw))as(hp & os & fs & ws0 & Ptr & Al & Max & BsRoom & TxRoom & FenceRoom & MsgRoom & FirstRoom & _).
pose proof(block_key_above_record bs ltac:(lia))as KeyStart.
exact(ordinary_witness_scan input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D
(reached_trans _ _ _ _ _ _ Root Rel) Nw Bound Sponge PlBs ltac:(lia) BoArr FloorBound ltac:(lia) BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(reached_trans _ _ _ _ _ _ Called It)as FromCall.
pose proof(reached_trans _ _ _ _ _ _ V FromCall)as Nested.
pose proof(entry_reached dispatch_body call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(ordinary_storage_key_scan a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root After))
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet inner a D Origin After)
PlBs KeyBo KeyArr ltac:(lia) Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet & SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(ordinary_dispatch_code_set start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M
(reached_trans _ _ _ _ _ _ Root After)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a D Origin After) Ec R Good Gr). }
assert(ColdOrWarm:((tab=Qz972.transaction_reads \/tab=block_reads) /\dispatch_low_address a bs) \/
tab=warm_addresses \/~dispatch_low_address a bs).
{ destruct(classic(dispatch_low_address a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable & Low)|Rest].
{ subst inner g;destruct Hc as[_ <-].
exact(ordinary_dispatch_address_set a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global Nested)) ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(outer_dispatch_cold q name xs W Outer H).
exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ Mc V)) W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=Qz972.transaction_reads \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:recipient_call_mark q=true).
{ pose proof(ordinary_creation_read_excluded call u frame msg bs q name xs (proj1 Mc) Active
(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl) L AtCall V H)as Cold.
change(plain_dispatch_read q=false)in Cold;unfold dispatch_outer_site in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(recipient_call_mark q);auto;discriminate. }
apply Away;subst inner;exact(primary_dispatch_read_key call u a frame msg bs q name xs p loc sh _ (proj1 Mc) Active
(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl) L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl).
assert(Keep:forall a,warm_header_address frame msg w a ->memory gate a=memory call a).
{ refine(proj2(allocation_scan_prefix call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) fence first owns Mc Active (proj1 Layout) Cells Ext ltac:(lia) _ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen (Gr & Words) Equery RunQ FlowQ.
unfold allocation_query_site in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(ordinary_creation_read_excluded call us frame msg bs qs fn argv (proj1 Mc) Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(dispatch_recipient_call_key call us frame msg bs qs fn argv (proj1 Mc) Active Dom L AtCall Seen HereQ Primary)as(ptr & NamedQ & LoQ & HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(entry_reached dispatch_body call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:active_child (set_locals l1(dec_clock us))frame).
{ unfold active_child;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mc) dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(registered_scan_same_data us (set_locals l1(dec_clock us)) bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl
ltac:(left;left;right;auto) Gr). }
destruct(recipient_writer_site qs fn argv Primary HereQ)as(WQ & NoCopyQ & OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(recipient_call_shape qs fn argv Primary HereQ)as(NameQ & ->).
destruct(passed_read_key us fn b1 l1 sh1 ptr (strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_ & KeyQ).
assert(SlotQ:gas_cell (set_locals l1(dec_clock us))msg 152=Word w).
{ unfold gas_cell;change(memory us (msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq & osq & fsq & wsq & _ & _ & MaxQ & BsEnd & TxEnd & FenceEnd & MsgEnd & QEnd & _).
pose proof(block_key_above_record bs ltac:(lia))as KeyStart.
assert(Frames:forall a,warm_header_address frame msg w a ->memory t1 a=memory us a).
{ refine(primary_query_headers input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M
(reached_trans _ _ _ _ _ _ Global Inside) Mu Primary HereQ Equery KeyQ LoQ HiQ
(proj1 Layout) SlotQ ltac:(lia) Ext Sponge PlBs ltac:(lia) BoArr FloorBound ltac:(lia) BufEnd
Pl Bo KeyBo KeyArr ltac:(lia) U P _ _ _ RunQ FlowQ ltac:(lia) SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet inner0 u1 D Origin
(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read u1 pl D Origin
(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))) NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(ordinary_witness_scratch_cap start after depth u1 frame (proj1 M)
(reached_trans _ _ _ _ _ _ Root To) Eq Layout (reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold ordinary_warm_target,gas_cell in *;split;[|split];
rewrite Keep by(unfold warm_header_address;auto);assumption.
Qed.

Lemma gate_ownership {F}(s:state 64 F) bs tx msg fence first owns
(base:word 64->N->Prop) (bo arr packet stop:word 64):
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,base b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
runtime_tables_owning s bs tx msg fence first
(add_interval(fun b len=>base b len \/ (b=bo /\len=receipt_region_size bo arr)) packet stop).
Proof.
intros(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & Bl & Tr & Wa & (Gr & Distinct) & ND & Bounds)
Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready & Avoid);split;[exact Ready|].
intros b len c l [[Base | (-> & ->)]|(-> & ->)] Seg.
+ exact(Avoid _ _ _ _ (Sub _ _ Base) Seg).
+ destruct(Avoid _ _ _ _ Big Seg);unfold receipt_region_size,segment_apart in *;[left|right];lia.
+ exact(Avoid _ _ _ _ Pack Seg).
- intros b len [[Base | (-> & ->)]|(-> & ->)].
+ exact(Bounds _ _ (Sub _ _ Base)).
+ pose proof(Bounds _ _ Big);unfold receipt_region_size in *;lia.
+ exact(Bounds _ _ Pack).
Qed.
End Qz360b.

Module Qz360c.
Import Qz1830 Qz436.
Import Qz360b Qz1822 Qzf0b Qz31c Qz60f Qz18be Qz1e2c.
Import Qz1e30 Qz5e6.
Import Qz1e35 Qze89 Qz1e2d Qz33ab Qzdf8.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.
Import Qz339c Qz18c5.
Import Qz339d Qzd6b Qzd62 Qz9ec.
Import Qz3394.
Import Qz339e Qzebb Qz9e0 Qz6de Qz437 Qz1e18 Qz46.
Import Qz12c7.
Import Qz339a Qz4c9 Qz6c3 Qzdcc Qz352 Qz1a2 Qz2f5.
Import Qz31f.
Import Qz3393 Qz18b7 Qz175c Qz18b4 Qz4b5 Qz7e Qz461 Qz4ab Qze7a.
Import Qze8e Qz4c6.
Import Qz339f Qz1915.
Import Qz3391.
Import Qz3388.
Import Qz3390 Qz18f8.

Import Qz322 Qz3238 Qz33a2 Qz13e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qz3 Qz4ab Qz2a5 Qze89 Qz1 Qzebd Qz437 Qzd68 Qzdf8 Qz1757 Qzd8a Qz22 Qz18b4 Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz2ff Qz60f Qz2e4 Qze7a Qze01 Qz390 Qz155e Qz155c Qzd8e Qz7e Qz9ff Qz50 Qz51 Qz33a3 Qz33a7 Qz1a73 Qz1e1e Qz18a4 Qz18a9 Qz1e17 Qz18b7 Qz175c Qz18be Qz1e18 Qz4b9 Qz1a3 Qzf0b Qz1e1c Qz5 Qz1d Qz9df Qz162 Qzde9 Qz1c8 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz338e Qz33a8 Qz3385 Qz329b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites (after:S) (frame:word 64):=
(forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz7e.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->
Data frame y /\forall w,gas_cell after frame 168=Word w ->ordinary_warm_target after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,authorization_header_address frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->opened_child_layout after frame ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->frame_record frame ->gas_cell after frame 112=Word msg ->
message_warm_handle after frame msg ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->w2n stop<=scratchStart ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link (w & Ev & Slot & Handle) Recipient (w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);
apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:gas_cell depth frame 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Facts:ordinary_recipient_cells en msg bs /\gas_cell en frame 168=Word w /\ordinary_warm_target en msg w).
{ refine(dispatch_seed_from_delegation depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold gas_cell;rewrite Mem;exact Slot) _ Floor ltac:(lia) _ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold gas_cell in *;rewrite Mem;auto.
- unfold ordinary_warm_target,gas_cell in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(delegation_entry_memory depth x q args (proj1 Md)Visit Here) Same)as Copy.
pose proof(entry_reached depth_prepare depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(empty_depth_no_delegation depth x frame msg te q (proj1 Md) Cur
(scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl) DepthLink Env Zero Visit)as Bad.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:active_child c frame)by(unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite (f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M (f_equal snd Copy) (reached_domain _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit) _ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia) Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia) BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia) ltac:(lia) Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init)))) Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep)) gate AtGate).
Qed.
End Tail.
End Qz360c.

Module Qz360d.
Import Qz35f9 Qz35fc Qz35fd Qz3609 Qz260 Qzd57.
Import Qz360a Qz360c Qz1e41 Qz1dc8 Qz1d90 Qz1da9 Qz1da6 Qz6c4 Qz6af Qz1853 Qz45f Qz152 Qz50.
Import Qz1830 Qz436.
Import Qz360b Qz1822 Qzf0b Qz31c Qz60f Qz18be Qz1e2c.
Import Qz1e30 Qz5e6.
Import Qz1e35 Qze89 Qz1e2d Qz33ab Qzdf8.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.
Import Qz339c Qz18c5.
Import Qz339d Qzd6b Qzd62 Qz9ec.
Import Qz3394.
Import Qz339e Qzebb Qz9e0 Qz6de Qz437 Qz1e18 Qz46.
Import Qz12c7.
Import Qz339a Qz4c9 Qz6c3 Qzdcc Qz352 Qz1a2 Qz2f5.
Import Qz31f.
Import Qz3393 Qz18b7 Qz175c Qz18b4 Qz4b5 Qz7e Qz461 Qz4ab Qze7a.
Import Qze8e Qz4c6.
Import Qz339f Qz1915.
Import Qz3391.
Import Qz3388.
Import Qz3390 Qz18f8.

Import Qz322 Qz3238 Qz33a2 Qz13e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qz3 Qz4ab Qz2a5 Qze89 Qz1 Qzebd Qz437 Qzd68 Qzdf8 Qz1757 Qzd8a Qz22 Qz18b4 Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz2ff Qz60f Qz2e4 Qze7a Qze01 Qz390 Qz155e Qz155c Qzd8e Qz7e Qz9ff Qz50 Qz51 Qz33a3 Qz33a7 Qz1a73 Qz1e1e Qz18a4 Qz18a9 Qz1e17 Qz18b7 Qz175c Qz18be Qz1e18 Qz4b9 Qz1a3 Qzf0b Qz1e1c Qz5 Qz1d Qz9df Qz162 Qzde9 Qz1c8 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz338e Qz33a8 Qz3385 Qz329b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1d.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop (after:S) frame:
mapped start ->reached Qz1d.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+journal_bytes<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active (Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_count_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns (proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
Qed.
End Tail.
End Qz360d.

Module Qz360e.
Import Qz35fd Qz50.
Import lemmas.
Import Qz3393 Qz35fc Qz353f Qz35fa Qzdd7 Qz260 Qzd57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz6c3 Qzdb Qz3 Qz2f5 Qz4ab Qze89 Qz1 Qz4b5 Qzdcc Qz12c7 Qzd68 Qz352 Qz46 Qze5 Qzdf8 Qz1757 Qzd8a Qz18b4 Qz45b Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz18bf Qz18c6 Qz2ff Qz2e4 Qze7a Qze01 Qzd8e Qz31f Qz7e Qz9ff Qz461 Qz51 Qz18b7 Qz175c Qz18be Qz4b9 Qz1a3 Qzf0b Qz5 Qz1d Qz9df Qz162 Qz1c8 Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2c75 Qz338a Qz3392 Qz3391 Qz329b Qz3385 Qz3388 Qz4b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.

Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma same_journal (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp & old & fresh & warm & Ptr & _).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) Fee St).
intros;now rewrite (f_equal fst Eq:memory t=memory s).
Qed.

Theorem depth_replay (after depth finish handler:S) v:
runtime_tables_owning after bs tx msg fence first owns ->
fee_links tx log after ->untouched_storage after tx fence ->
reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
mapped depth ->active_child depth ev ->frame_record ev ->handler_frame_cells ev ->
D depth ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
lower<=clock finish ->state_frame handler=state_frame finish ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J call ->J y) ->

fee_links tx log handler /\untouched_storage handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq (reached_domain _ _ _ _ Hit)
(Qzdf8.reached_byte_order _ _ _ _ Hit) Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
Bound depth finish _ M Active Rec Cells (conj Data Seed) Own Run ltac:(simpl;auto) Cut Calls)as(F & Links & Stored).
refine(same_journal finish handler (proj1(proj1(proj1 F))) Own _ _ _ Links Stored).
- exact(f_equal memory_globals Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.
End Qz360e.

Module Qz360f.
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
Import Qzd6a Qzdb Qz1edc Qz172a Qz46 Qzd57 Qzdd7 Qz260 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.
Lemma fee_links_allocation {F}(e site:state 64 F)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
table_heap_frame e site hp top ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->fee_links tx log site.
Proof.
intros Group [H Last Al [Grow _] Bs Ts D B Keep] Below Key (Links & OldJournal).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
split.
- refine(payment_links_packet e site bs tx msg fence first hp top owns hp 0 Group H Last Grow ltac:(lia)
(or_intror eq_refl) Bs Ts D B _ Links).
intros x Bound _;exact(Keep x Bound).
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
unfold contained_word in In;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz360f.

Module Qz3610.
Import Qz18a0 Qz1e5b.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cba Qz1eef Qz1cc4 Qz32a3 Qzd6c Qzf0b.

Import Qz20dc Qz2f5 Qz2a5 Qz1 Qz3a4 ProtectedGlobal Qz155a Qz17 Qzdb Qz11fa Qz436.
Import pan_commonProps.


Import Qz3380 Qz155e Qz155f.
Import list.


Import Qz3381 Qz3384 Qzdea Qz7e Qz50 Qz2ff.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1589 Qzf3c Qzf3d Qzf3b Qzf3e Qze01 Qz38f Qzd8a Qz60f Qze5 Qz2a5 ProtectedGlobal Qz2f5 Qz659 Qz1 Qz2a0 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3385 Qz158b Qz2da4.
Import Qzd62 Qz3 Qz18f8 Qz1735 Qz17bb Qz191e Qz45b Qz17 Qz2ff Qz945 Qz31f Qz7e Qz323a Qz30fa Qz1a7e Qz18a4 Qz5 Qz67b Qz162 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import Qz1a7d Qz1924 Qz1a59 Qz191d Qz40a Qz1a6b Qz1eda Qz3380.


Import Qz3428 Qz8c Qz260 Qz33aa Qz390 Qz1a7e.
Local Example restore_keeps_ev:
call_global_check (strlit "ev")(preserves_key (strlit "ev") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_handler_cache (start h t:S) child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:
mapped h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->
has_word h(strlit "prep_reservoir")bank ->
caller_table_links h ->creation_journal_bounds bs tx log bo arr floor ->
floored_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
cache_journal_clear h bs arr tx log ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds (prior & Live & Floor) Clear Eval Init.
destruct(returning_handler_error_word h t _ Eval)as(err & Err).
destruct(returning_handler_cleanup h t _ Eval)as(_ & EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl EndRun)as(u & Call & Rest).
pose proof(mapped_preserved _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet /\active_child u child /\locals u=locals h).
{ destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & value & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in *.
split.
- apply(process_exit_frame start z (set_locals (locals h) z) bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior
Mh (caller_table_links_frame h en eq_refl Links) Bounds (rollback_live_p_frame h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item (live_cache_same en h world item Cache eq_refl eq_refl eq_refl) Place b len Seg Up Late
count i hp r N Lt Slot H (reusable_ready_frame en h hp r eq_refl Ready) No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(active_child z child);unfold active_child.
rewrite(full_globals_sound (strlit "ev") _ (preserves_key_sound (strlit "ev") 9) _ restore_keeps_ev en z _ (proj1 Mh) Body).
exact Ev. }
destruct Both as((world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables) & Evu & Names).
assert(Keys:forall k,List.In k (map strlit ["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores (Check k I) u t _ (proj1 Mu) Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(cleanup_heap_word u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);
unfold has_word;rewrite Names;assumption. }
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite frame_slot_offset in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame u t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame u t hp hp world item Ready (N.le_refl _) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Reg Cell;pose proof(cache_regions_fit u hp world item Low Ready b len Reg)as Fit.
unfold contained_word in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold segment_apart in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(runtime_message_field_frame u t bs tx msg fence first owns hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia)
Tables Region Ptr Top A (conj(N.le_refl _)Cap) _ Dom Byte Keep).
intros k [-> | ->];apply Keys;cbn;tauto.
Qed.
End Qz3610.

Module Qz3611.
Import Qzd77.
Import Qz51.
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
Import Qzd6b Qz18a0 Qzd62 Qzdb Qz3 Qz4ac Qz18f8 Qz1ce2 Qz1b61 Qz2d8f Qz12c7 Qzd68 Qz13ae Qz436 Qz46 Qze5 Qz2d9f Qz2da1 Qz13af Qz7f Qzdf8 Qzd8a Qz22 Qzd57 Qz2f0 Qz45b Qz17 Qz944 Qz6d1 Qz2ff Qz60f Qz2e4 Qz67e Qzd63 Qz945 Qz2ee Qz1177 Qz19d Qz31f Qz7e Qz2d9c Qz50 Qz1a74 Qz338b Qz338c Qz18f3 Qz18a4 Qz18a9 Qz1b30 Qz18be Qz2d9d Qz2d9e Qz1c44 Qz1a3 Qz5 Qz67b Qz1d Qz162 Qzde9 Qz13b2 Qz1a2 Qz1b2f Qz1830 Qz189c.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz3388 Qz3390 Qz329b Qz1915 Qz1e76 Qz1eef Qzd6b Qzf0b Qz50.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.


Import Qz3391 Qz18af Qz18ad Qz1852 Qz66d Qzd66 Qz18ee Qz162 Qz4b.
Import alignment.
Import lemmas.


Import Qz2ca5 Qz2ca3 Qz2ca4 Qz1da9.

Lemma wrapper_tx_rows (s en after:S) bs tx msg fence first packet stop h owns:
message_tables_owning s bs tx msg fence first owns ->
cold_message_rows s bs tx fence ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->
tx_rows_ready after tx.
Proof.
intros (p & _ & _ & _ & H & _ & _ & _ & Tx & Fm & Mf & Fp & _) Cold
[Ptr Top _ [Mono _] _ _ Dom Byte Keep]
[Ph Th _ _ _ _ D B K].
pose proof(eq_trans(eq_sym H)Ptr)as EPtr;injection EPtr as <-.
pose proof(eq_trans(eq_sym Top)Ph)as EPh;injection EPh as <-.
pose proof(tx_rows_of_cold s bs tx fence p Cold H ltac:(lia))as R.
pose proof(tx_rows_ready_low s en tx p stop R H Top Mono Dom Byte ltac:(lia) Keep)as Mid.
exact(tx_rows_ready_low en after tx stop stop Mid Top Th (N.le_refl _) D B ltac:(lia) K).
Qed.

Lemma loop_head_tx_rows (after call head:S) tx written:
tx_rows_ready after tx ->memory_globals call=memory_globals after ->
memaddrs call=memaddrs after ->be call=be after ->
heap_ptr_at call written ->w2n tx+72<=w2n written ->
written_frame call head written ->tx_rows_ready head tx.
Proof.
intros Rd Eq D B H Fit (_ & Dh & Bh & (hp & top & Hp & Ht & Le) & Keep).
pose proof(eq_trans(eq_sym H)Hp)as EHp;injection EHp as <-.
assert(Ha:heap_ptr_at after written)by(unfold heap_ptr_at;rewrite<-(f_equal snd Eq:globals call=globals after);exact H).
assert(R:tx_rows_ready call tx).
{ refine(tx_rows_ready_low after call tx written written Rd Ha H (N.le_refl _) D B Fit _).
intros a _;rewrite(f_equal fst Eq:memory call=memory after);reflexivity. }
exact(tx_rows_ready_low call head tx written top R H Ht Le Dh Bh Fit (fun a Bound=>Keep a(or_introl Bound))).
Qed.
End Qz3611.

Module Qz3612.
Import Qz21b1.
Import Qz13e7 Qz14e7.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.

Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3265.
Import Qz1ccc Qz333d Qzd62 Qzd6b Qz16f4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz9fd Qz15ba Qz1cba Qz1eef Qz329b Qz3385 Qz20dc Qz1f40 Qz12ff Qz32c5 Qzc31.
Import Parameters.


Import Qz3443 Qz2c92 Qz1a59 Qz18bb.
Definition cache_below (s:S) cut:=
forall world item,live_cache s world item ->witness_storage_cache s cut world item.

Lemma cache_below_seed (s:S) cut:heap_ptr_at s cut ->cache_below s cut.
Proof.
intros H w i (h & Ptr & _ & _ & _ & Ready).
pose proof(heap_fold s cut h H Ptr)as ->;exact Ready.
Qed.

Lemma packet_lookup (start s t:S) hp top cut bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop):
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
w2n bs<=w2n cut ->w2n cut<=w2n hp ->
(forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->
lookup_kept s t bs tx msg other ->cache_below s cut ->
runtime_tables_owning s bs tx msg fence first other ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
cache_below t cut /\creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(witness_cache_word_frame s t cut cut world item Old (N.le_refl _) Dom Byte W (fun a _=>Mem a))as NewCut.
assert(New:live_cache t world item).
{ pose proof Live as(_ & _ & _ & _ & Low & _).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low
(witness_cache_word_frame s t cut top world item Old ltac:(lia) Dom Byte W (fun a _=>Mem a)))))). }
assert(P:cache_placed t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
pose proof(runtime_read_transport s t bs tx msg fence first other _ hp top Both (fun _ _ O=>or_introl O)
H Read Top Al Grow BG TG Dom Byte)as Next.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz3612.

Module Qz3613.
Import Qz1444.
Import Qz21b1.
Import Qz13e7 Qz14e7.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.

Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3265.
Import Qz1ccc Qz333d Qzd62 Qzd6b Qz16f4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz9fd Qz15ba Qz1cba Qz1eef Qz329b Qz3385 Qz20dc Qz1f40 Qz12ff Qz32c5 Qzc31.
Import Parameters.


Import Qz3443 Qz2c92 Qz1a59 Qz18bb.

Import Qz3612 Qz3392.
(* A cache may be mutated later in execution. During authorization, keeping
   the storage table's placement words is enough to retain its old bound. *)
Lemma cache_below_instance (s t:S)cut world item:
cache_below s cut ->live_cache s world item ->live_cache t world item ->cache_below t cut.
Proof.
intros Low Old New w i Actual.
destruct(live_cache_unique t world item w i New Actual)as(-> & ->).
destruct(Low world item Old)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & _).
destruct New as(_ & _ & _ & _ & _ & W & Slot & B & Room & Base & Width & Stride & Min & K & N & O & _ & Body).
exact(conj W(conj Slot(conj B(conj Room(conj Base(conj Width(conj Stride(conj Min(conj K(conj N(conj O(conj Limit Body)))))))))))).
Qed.

Lemma cache_below_header (s t:S) cut world item bs:
cache_below s cut ->live_cache s world item ->cache_placed s world bs ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
cache_below t cut.
Proof.
intros Low Old (_ & _ & _ & tab & _ & _ & _ & _ & Eq & Span & _) G Keep w i New.
pose proof Old as(h & _ & _ & _ & _ & Key & (_ & Field) & _ & Room & Ready).
pose proof New as(top & _ & _ & _ & _ & Key' & (_ & Field') & _ & _ & Ready').
rewrite G,Key in Key';injection Key' as <-.
unfold gas_cell in Field,Field';rewrite Eq in Field;injection Field as ->.
rewrite Keep in Field' by(rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia).
rewrite Eq in Field';injection Field' as Addr.
assert(Word:forall j,j<=80 ->read_table_word t (table_address item) j=read_table_word s (table_address item) j).
{ intros j J;unfold read_table_word,gas_cell;rewrite Keep;[reflexivity| |];rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
assert(Id:i=item).
{ rewrite <-(read_reusable_instance t top i (fresh_instance_is_reusable t top i Ready')),<-Addr.
rewrite <-(read_reusable_instance s h item (fresh_instance_is_reusable s h item Ready))at 2.
unfold read_table_instance;repeat rewrite Word by lia;reflexivity. }
subst i;exact(cache_below_instance s t cut world item Low Old New world item New).
Qed.
End Qz3613.

Module Qz3614.
Import Qz1444.
Import Qz21b1.
Import Qz13e7 Qz14e7.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.

Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3265.
Import Qz1ccc Qz333d Qzd62 Qzd6b Qz16f4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz9fd Qz15ba Qz1cba Qz1eef Qz329b Qz3385 Qz20dc Qz1f40 Qz12ff Qz32c5 Qzc31.
Import Parameters.


Import Qz3443 Qz2c92 Qz1a59 Qz18bb.

Import Qz3612 Qz3392.

Import Qz3613 Qz1e35 Qz18be Qz436 Qzd2f Qz1830 Qz12f9 Qz1da9 Qz1dc8 Qz6c4 Qz9ae Qz2f4 Qz2f5 Qz17 Qz461 Qz51 Qzdf8.

Definition auth_band (start:S) (bs a:word 64):=
w2n a+8<=w2n bs /\w2n sponge_frontier<=w2n a /\digit_workspace_before start a /\input_nibble_order start a.

Lemma auth_band_cases (start:S) bs pl bo frame msg tab a:
(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a ->
(wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.

Local Example auth_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma authorization_cache_bound (start after call head u:S) q ls bs arr tx msg fence first packet written:
mapped call ->memory_globals call=memory_globals after ->
heap_ptr_at call written ->written_frame call head written ->w2n bs<=w2n written ->
reached deleg_body call q u ->
process_cache_exit start after bs arr tx msg fence first packet ->
(forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->
cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H (_ & _ & _ & _ & Words) Bound Path
(world & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live & _) Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:heap_ptr_at after written)by(unfold heap_ptr_at in *;now rewrite <-G).
refine(cache_below_header after _ written world item bs (cache_below_seed _ _ Ptr) Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+ rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+ destruct Work as(Front & _ & (digits & Hp & Early) & nib & Nib & NibEarly).
split;[exact Hi|split;[lia|split]].
* intros d Hd;unfold heap_ptr_at in Hp,Hd;rewrite Hp in Hd;injection Hd as <-;lia.
* intros k K;rewrite Nib in K;injection K as <-;lia.
Qed.
End Qz3614.

Module Qz3615.
Import Qzdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.


Import Qz6c4 Qz1dc8.

Import SourceSemantics Parameters.
Import Qz1d91 Qz1dc9 Qz1dca Qz1dc7 Qz175c Qz18b7 Qz18b4 Qz1853 Qz1d90 Qz6af Qz46 Qz162 Qz4b Qzdf8.

Import Qz195d Qz100d Qz1e44 Qz1d8f.

Import Qz1e45 Qz3393 Qz3392 Qz338a Qze5 Qz4ab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz15ba Qz1967 Qzf0b Qzd6c Qzc30 Qzd6b Qz67b Qzdea Qz2c83.
Section LoopRegions.
Context (start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.

Local Definition Inv (s:S):=layout s /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.
(* The address reservation used by the eventual transfer stays fixed.
   The runtime group may reserve another temporary key during a read. *)
Definition reserved_loop_live u:=Inv u /\Data u.

Theorem reserve_loop (s:S) fresh:
reserved_loop_live s ->runtime_tables_owning s bs tx msg fence first fresh ->
(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros (((hp & a0 & b0 & X & H & A & Cap & Pair & Bound & Pre & Cov & RC & Idx) &
((RT & Cat) & Sep) & Tb & Wt) & _ & Rest) New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _).
unfold heap_ptr_at in Ptr,H';rewrite Ptr in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma reserved_loop_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B (A & C);split.
- destruct A as(L & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->
authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s /\Data s.
Proof.
intros ((L & Rest) & Dat);exact(conj(conj(authorization_layout_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End Qz3615.

Module Qz3616.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Import Qz6c4 Qz1dc8.
Import Qz195d Qz100d.
Import Base.
Import words alignment.
Import lemmas.
Import Qz1 Qz1017 Qz126e Qz1247 Qz93e Qz100e Qz100d Qz101c Qz7e Qz19d.
Import Qz1dc8 Qz191 Qz10c6 Qz1de4 Qz1a2 Qz31f Qz195d.
Import Qz1de5 Qz3c Qz1b Qz1853 Qz486 Qz30c Qz16db Qz3 Qz17 Qz2ff Qz5 Qz46 Qz50 Qz1c92 Qz1c93 Qz66d Qz67b.
Import SourceSemantics Parameters.
Import Qz31a Qz1840 Qz316 Qz5dc Qz78e Qz5dd Qz5db Qz40a Qz5d9.
Import Qz31c Qz1d Qz5e3 Qz43b Qz43c Qz1ad Qz319 Qz2f4 Qz12c7 Qz9ff Qz1a3 Qz4b Qz162.
Import Qz1dc9 Qz1de6.
Open Scope N_scope.

Import Qz2c78.
Definition outside_capture f:=writer_nowarm f &&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma outside_capture_cases f:outside_capture f=true ->
writer_nowarm f=true /\f<>strlit "validate_authorization_checks".
Proof.
unfold outside_capture;intros W;apply andb_prop in W as(A & N);split;[exact A|intros ->;discriminate N].
Qed.






Import Qz2c7b Qz2c7a Qz1e6b.
End Qz3616.

Module Qz3617.
Import Qz3616.
Import Qzdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.


Import Qz6c4 Qz1dc8.

Import SourceSemantics Parameters.
Import Qz1d91 Qz1dc9 Qz1dca Qz1dc7 Qz175c Qz18b7 Qz18b4 Qz1853 Qz1d90 Qz6af Qz46 Qz162 Qz4b Qzdf8.

Import Qz195d Qz100d Qz1e44 Qz1d8f.

Import Qz1e45 Qz3393 Qz3392 Qz338a Qze5 Qz4ab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s (fun _ _=>False).

Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u /\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma loop_live_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B (A & C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import Qz2c78 Qz2c7b Qz1de6 Qz46b Qz1738.





End loop.
End Qz3617.

Module Qz3618.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.

Import Qz2ca3 Qz2cb7 Qz3395 Qzf76 Qz1eda Qz18b0 Qzc2d.
Open Scope N_scope.
Theorem loop_mark_rows {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s(mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
tx_rows_ready s tx ->(forall off,off=16 \/off=48 ->gas_cell t tx off=gas_cell s tx off) ->
tx_rows_ready t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq & Hq & Rd)SlotK.
pose proof RT as(h1 & os & fs & ws & Ptr & Al1 & Cap1 & _).
pose proof(Qz1eda.warm_heap_unique _ hq h1 Hq Ptr)as E0;subst hq.
destruct(setter_layout_globals _ t h1 ret M Ptr Al1 Cap1 Run)as(_ & (top & Ht & At & Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept & Sk & Ready).
destruct(tx_row_specs off Hoff)as(spec & Tin & Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Neq:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact I.
intros E;subst row;cbn in Nrow;lia. }
assert(Sp:gas_cell s tx(record_offset spec)=Word(table_address kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(instance_grow_floor t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp
(fresh_instance_is_reusable s h1 kept Ready)M T Kk V Run).
Qed.

Lemma loop_rows_same {F}(s t:state 64 F)tx:
tx_rows_ready s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->tx_rows_ready t tx.
Proof.
intros(h & H & Rd0)Me Ge Dm Bm.
exists h;split;[unfold heap_ptr_at;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r & Sl & Ry).
exists r;split;[unfold gas_cell;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
End Qz3618.

Module Qz3619.
Import Qz353f Qz35fa Qz35fc Qz360e Qzd57 Qz260 Qz9ec.
Import Qz3618 Qz2ca3 Qz2ca4 Qz2ca8 Qz2cce.
Import Qz1247 Qzf2e Qz461 Qz4b3 Qz52.
Import Qz3615.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz45b Qz5f Qz2ac Qz4ff Qz6cf Qz484 Qz482 Qz481 Qz63 Qz7e Qz17 Qz466 Qzf0b Qz18be Qz1599 Qz67b Qz18b7 Qz175c Qz18b4 Qz4b Qz162 Qzc2d Qzc30 Qz46 Qz1 Qz2b7 Qz2ff Qz22 Qz5 Qz3 Qz6cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4c9 Qz18d4 Qz464 Qz51 Qz50 Qz18c0 Qz31f Qz9ff Qz2a5 Qz2f5 ProtectedGlobal Qz18e4 Qz954 Qz31c Qz945 Qz17bd Qz1a2.
Import Qz9b7 Qz45f Qz972 Qz18c5.

Import Qz18e6 Qz18e5 Qz3393 Qz2c81 Qz3392 Qz338a Qz1d Qze5 Qzdb Qz46 Qzdf8 Qz12c7 Qz1a3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz3617 Qz1d91 Qz1e45 Qz1d8f Qz1da6 Qz1e44.
Definition loop_readers:=map strlit ["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check account_atom account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback (bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
fee_links tx log u /\untouched_storage u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz7e.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan (b:prog 64):=invariant_check (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) b.
Lemma getter_plan: reader_plan(function_body guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k (call z:S) body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1d.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial (Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm ((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Init0)))) Region E Dm Bm Fee St). }
split;[|exact(loop_rows_same s t tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,account_atom q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->launch_flow o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;destruct(Witness u o t At Run Out Time (proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
destruct(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(proj1(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior) I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->calls_here q g xs ->
Qz7e.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time (proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation t msg).
{ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-.
exact(tx_rows_ready_low sub t tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub t written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(empty_account_high input ctxt s0 k sub t a v D Reach High Run).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:preserves_phrase body call Live body).
{ refine(mapped_invariant_check body call Live (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia) Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(checked_phrase_tree body call Live lower account_atom account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry (path_mapped body call _ _ M V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I)) Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
calls_here site f args ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1d.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial (conj Witness Calls)).
rewrite(Qz1247.entry_body _ _ _ _ _ _ (proj1 M) Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Qz3619.

Module Qz361a.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition recover_site(p:prog 64):=match p with
| panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")
| _=>false end.
Local Example observe_recovery:digit_observer_checked recover_site=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recovery_ws:keeps_key(strlit "ws")outside_state_init recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_cache_band input ctxt s0 k (x t:S) site args b ls rt o hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz7e.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->heap_ptr_at entry hp ->w2n hp<=w2n heap_limit ->
(forall a,w2n sponge_frontier<=w2n a ->digit_workspace_before start a ->w2n a+8<=w2n hp ->memory t a=memory entry a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory entry a) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws").
Proof.
intros D start G Here Enter entry Run Fin H Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Mark:recover_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(reached_digit_workspace start x recover_site site M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) observe_recovery Mark G)as(digits & Hp & W & _).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
split;[|split].
- intros a Sp Dig Hi.
assert(Al8:allocated_through(w2n a+8)(globals entry))by(exists hp;auto).
refine(recovery_cell_frame start entry a digits M(declaration_base _ _ _ D)Re Al8 Sp (Dig _ Hp) _ o t Run ltac:(destruct o;[exact Fin|exact I])).
intros q u Path;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1(path_mapped _ _ _ _ M Re))
(eq_refl:keeps_key workspace_key post_workspace_function recovery_body=true)Path));exact W.
- intros a High;exact(run_memory_cell recovery_body entry a Cx(initialized_recovery_writes input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Cx Enter)o t Run).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,entry) Cx recovery_ws _ _ Run).
Qed.
End Qz361a.

Module Qz361b.
Import Qz3619 Qz3606 Qz2a5 Qz260 Qzd57 Qz353f Qz35fa Qz9ec.
Import Qz3618 Qz2ca3 Qz2ca8.
Import Qz3614 Qz1915.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_rollback input ctxt s0 k (x t:S) site args b ls rt o bs pl tx log msg fence first written second (owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz7e.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
owns(n2w 88)(w2n bs+80-88) ->owns (block_key_address bs) 64 ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
runtime_tables_owning entry bs tx msg fence first owns ->authorization_tables entry written second ->
loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb (BSKey & KeyLog & LogTx & Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BSKey KeyLog KeyOwn Pre RT H Ht Sp1 (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(full_globals_sound _ _ (preserves_key_sound _ 8) _ recovery_count entry t _ (proj1 Me)Run) Fee St).
Qed.
End Qz361b.

Module Qz361c.
Import Qz14e7 Qz1e4a.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz66d Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz67e Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
(* The insertion during authorization still has a zero free head. Keep
   the directory reads without requiring a rollback traversal witness. *)
Theorem fresh_warm_directory_reads {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
catalog_directory s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns warm ->List.NoDup(map table_address warm) ->
catalog_warm_rows s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
gas_cell s msg 152=Word dst ->
(forall row,List.In row warm ->table_address row=dst ->instance_ready s hp row) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=external_regions parts hp top in
w2n hp<=w2n top /\directory_growth hp parts records zones more records zones /\catalog_directory t top dir more records zones /\
catalog_warm_rows t top more records zones msg /\List.Forall2(represents_block_row t msg)message_access_rows later /\
reusable_instance_group t top owns later /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong (Fit & Query) M T K V Run.
pose proof(catalog_bound_warm_rows s hp parts records zones msg Heat warm Bind (fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell s msg 152=Word(table_address item))in S;
change(table_bytes item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->table_address item<>table_address r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments owns rest b len /\contained_word b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_insert_preserves_directory s t hp owns item rest key value dir parts records zones ret M ltac:(congruence) K V Q ltac:(congruence)
Ne Bounds Dir A Max (Strong item(or_introl eq_refl)(eq_sym Addr)) Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(represents_block_row t msg)message_access_rows(replace_arrays item arrays::rest)).
{ apply(updated_row_bindings t msg _ [] item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
exists top,(replace_arrays item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame ReadCells)))]]]].
split;[exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ (proj1 Heat) (proj2(proj2(Bounds _ _ Msg))) Growth)|].
exists(replace_arrays item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.

Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz154e.
Import Qz15ce Qz18ac.
Import Qz66d Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz67e Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import words alignment.
Import Qz15be Qzd65 Qz9fd Qz9f7 Qz67b Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz162 Qz4b Qz2ff Qz1a3.
Import Qz15c0 Qz15c3 Qzd6c.
Import Qz15c1 Qz66d Qz1427.
Import Qz1921 Qz189d Qze1d.
Import Parameters.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Open Scope N_scope.



(* registered_warm_insertion threading the directory read cover X. *)
Theorem fresh_warm_cover {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\index_message_separation t msg) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong Query M T K V Run.
destruct(runtime_warm_insertion s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final & Frame).
split;[|exact Frame].
set(extra:=fun (top:word 64) parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg) /\
(forall b len,directory_read_piece t top dir parts records zones b len ->X b len)).
assert(After:packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\index_message_separation t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto))as Global.
refine(transport_packet_catalog_fields s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep ((Packet & Heat) & Cov).
destruct(warm_insertion_regions_ready s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=warm_insertion_regions owns msg old fresh index)in *.
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Q:owned_query 20 ext key).
{ split;[exact(proj1 Query)|intros a W;destruct(proj2 Query a W)as(b & len & O & C);exists b,len;split;[left;exact O|exact C]]. }
destruct(fresh_warm_directory_reads s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))
Q M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells).
exists top,(external_regions parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(registered_packet_after_growth s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(directory_read_piece_origin s t hp top dir parts(external_regions parts hp top)records zones Dir
(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(index_message_separation_from_rows t msg top index later _ _ BoundRows (fun r I=>proj1(proj1 NewGroup r I)) _).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qz361c.

Module Qz361d.
Import Qz2ca7.
Import Qz1853 Qz1d90 Qze51.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Import Qz2c83 Qz2c82 Qz1e5d Qz1eda Qz1e25 Qzefd Qz1e61 Qz1bf9 Qz18bb Qzd66 Qz1553 Qz18ac Qz1441 Qzd60 Qz1444 Qzdea Qzefa Qz19b6 Qz1a0c.
Open Scope N_scope.


Import Qz15d3 Qz3398 Qz9fa Qz361c Qzefa Qz1d91 Qz1d8f Qz14e7 Qz19b6.
Theorem fresh_warm_layout_scan {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (dst key value:word 64) ret:
mapped s ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->
index_message_separation s msg ->
runtime_tables_owning s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
gas_cell s msg 152=Word dst ->gas_cell s dst 72=Word(n2w 0) ->
w2n key+20<=dimword 64 ->
(forall x,query_words key(20)x ->exists b len,Kx b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex /\
(registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns /\index_message_separation t msg) /\
runtime_tables_owning t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\
(forall b len a,owns b len \/Kx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell) /\
gas_cell t dst 72=Word(n2w 0).
Proof.
intros M Lay Ix KR Sub Slot Free Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp & a0 & b0 & X & H & Al & Cap & Group & Bound & Pre & Cov & RC & IxCov).
assert(GroupB:instance_group s hp(below_owns prefix_base written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R & Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(layout_owns_authorization_pair s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>other_segments owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:runtime_tables_owning s bs tx msg fence first K)by exact(combine_runtime_regions s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)
by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,query_words key(20)x ->exists b len,K b len /\contained_word b len x).
{ intros x W;destruct(QK x W)as(b & len & Kb & C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).

assert(Strong:forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target).
{ intros h target P R E;apply(instance_ready_without_free_nodes s h target R);now rewrite E. }
destruct(fresh_warm_cover s t X bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first dst key value ret K RCK Ix
(OwnsK _ _ Bo)(OwnsK _ _ To)(OwnsK _ _ Fo) Slot Strong(conj Fit QKK) M T Kk V Run)as((RCt & Ixt) & FrK).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof KK as(h1 & os & fs & wl & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & Bl & Tl & Wl & GK & ND & Bnd).
pose proof(warm_heap_unique s h1 hp Ptr H)as E1;subst h1.
assert(G:reusable_instance_group s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R & A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }

inversion Wl as[|spec item tail rest Fields Rest];subst wl.
destruct Fields as((_ & SlotI) & Dw & _).
change(gas_cell s msg 152=Word(table_address item))in SlotI;change(table_bytes item=20)in Dw.
assert(Ai:table_address item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(It:List.In item((os++fs)++item::rest))by(apply in_or_app;right;now left).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:has_word s(strlit "t")(table_address item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)item ->
contained_word base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(reusable_set_segment s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(apart_single_outside item bq nq Ap)Cc). }

assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments K((os++fs)++rest)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(QKK x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_ordered_insertion s t hp K (os++fs) item rest key value ret M Ti Kk V ND Bnd Q ltac:(congruence) H Al Cap (Strong hp item H Ri Ai) GK Run)
as(top & arrays & Ht & At & (Sp1 & Sp2) & Origin & Rm & G2 & _).
set(mv:=replace_arrays item arrays)in *.
assert(Am:table_address mv=dst)by exact Ai.
pose proof(fresh_instance_is_reusable t top mv Rm)as Rmv.
assert(Fown:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(lookup_cover_after_warm s t bs tx msg fence first owns X hp os fs (item::rest) item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv
(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0 & parts & records & zones & old & fresh & index & HPcat & _ & Block & Txw & Group2 & _ & _ & Name & _ & _ & Ready & IxAp & _).
pose proof(warm_heap_unique s h0 hp HPcat H)as E3;subst h0.
assert(Gz:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by exact(block_set_names s t ret M Run(builder_index_name false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(fresh_instance_is_reusable s hp index Ready)as(Bi & Wi & Si & Rix).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rix Bi Si(table_address index)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
assert(Apx:apart_from(fun c k=>c=table_address index /\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.

exact(proj2(Ix hp index H Name Ready(table_address index)88(or_introl(conj eq_refl eq_refl)))(item::rest)item c k Wl(or_introl eq_refl)Ri Sg). }
assert(Hd:unchanged_index_header s t(table_address index)).
{ intros c Cc;exact(Keep(table_address index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(builder_cover_after_warm s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:instance_group t top(below_owns prefix_base written)[auth_row written a0;auth_row second b0]).
{ apply(group_data_frame s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(fresh_instance_is_reusable s hp r(proj1(proj1 GroupB r Ir)))as(Br & Wr & Sr & Rr).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88 & L24 & Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(I2:List.In mv((os++fs)++mv::rest))by(apply in_or_app;right;now left).
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->apart_from(instance_segments row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(pair_group_after_warm_ex s t t hp top X[auth_row written a0;auth_row second b0]mv prefix_base written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:runtime_tables_owning t bs tx msg fence first owns)by exact(runtime_table_restriction t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(read_covered_scan_swap t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/instance_segments mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(read_covered_scan_mono t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+ destruct(Bound base len Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]].
+ destruct Rmv as(Bm2 & Wm2 & Sm2 & Rpm);exact(reusable_table_contents_segments t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(runtime_table_restriction t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+ exact(reusable_set_high s t hp item key value ret Ri H Cap M Ti Kk V Run).
+ rewrite<-Ai;exact(table_contents_free_head t top _ _ _ _ (proj2(proj2(proj2 Rm)))).
Qed.
End Qz361d.

Module Qz361e.
Import Qz3618 Qz2ca3 Qz2ca4 Qz2ca8 Qz2cce.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz361d.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark (s t:S) key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query 20 Kx key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).

assert(Slot:gas_cell s msg 152=Word tab).
{ unfold gas_cell;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:gas_cell s tab 72=Word(n2w 0)).
{ unfold gas_cell;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
gas_cell t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key 20 x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct(fresh_warm_layout_scan s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns None (Build_record_table 152 20 24 4) tab key value ret (proj1 Sc) ltac:(now left) I Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ exact(eq_trans Warm(eq_sym Free)).
+ apply Mw;lia.
+ apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None (Build_record_table 152 20 24 4) tab key value ret M Fr Sub ltac:(now left) I Slot T K V Run _ Data).
intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qz361e.

Module Qz361f.
Import Qz3618 Qz2ca3 Qz2ca4 Qz2ca8 Qz2cce.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark (s t:S) (block:bool) row dst key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row(mark_schedule(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->
gas_cell s (mark_holder(Some block) bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query (record_key_size row) Kx key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct block.
- destruct(block_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(tx_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns (Some block) row dst key value ret (proj1 Sc) Member Off Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ apply Mw;lia.
+ apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some block) row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+ destruct block;[exact I|];split;[|intros ->;change(List.In 16 [8;24;40;56])in Off];simpl in Off;lia.
+ intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qz361f.

Module Qz3620.
Import Qz3618 Qz2ca3 Qz2ca4 Qz2ca8 Qz2cce.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz361e.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.

Import Qz1e28 Qz973 Qz972 Qz18c5 Qz2f5 Qz361f.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached Qz1d.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->live call /\tx_rows_ready call tx ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->live z /\tx_rows_ready z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true account_index_table dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left) I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 8 20 24 32) dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(now left) ltac:(now left) Slot R Q Dst Key Val Eval Seed).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 40 52 56 8) dst key (n2w 1) v owns Mx Rec Sub Pl Bo Link
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key (n2w 1) v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End Qz3620.

Module Qz3621.
Import Qz3620 Qz3602 Qz353f Qz35fa Qz1a59 Qz35fd Qz3395.
Import Qz3618 Qz2ca3 Qz2ca4 Qz2ca8 Qz2cce.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz361e.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.

Import Qz1e28 Qz973 Qz972 Qz18c5 Qz2f5 Qz361f.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem journal_loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached Qz1d.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->(live call /\tx_rows_ready call tx) ->fee_links tx log call ->untouched_storage call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->(live z /\tx_rows_ready z tx) /\fee_links tx log z /\untouched_storage z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell call (mark_holder side bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=account_index_table) /\owned_query (record_key_size row) Kx actual|None=>True end) ->
has_word call(strlit "t")dst ->has_word call(strlit "key")actual ->has_word call(strlit "value")(n2w 1) ->
fee_links tx log z /\untouched_storage z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual (n2w 1) v
(join_reservations call bs tx msg fence first owns Kx RT Extra) Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only & Size & Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b & len & O & C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some true) account_index_table Kx ltac:(apply in_or_app;right;now left) I Slot R
(conj(fun _=>eq_refl)Q) Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some false) (Build_record_table 8 20 24 32) Kx ltac:(now left) ltac:(now left) Slot R
ltac:(split;[discriminate|exact Q]) Dst Key Val).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply (Some false) (Build_record_table 40 52 56 8) owns
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None (Build_record_table 152 20 24 4) Kx ltac:(now left) I _ R I Dst Key Val).
change(gas_cell call msg 152=Word tab);unfold gas_cell.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Qz3621.

Module Qz3622.
Import Qz1e8d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz1a6f Qz48c Qz44f Qz13c6 Qzdf8 Qz1c8.
Import Qz2bf Qz489 Qz2b8 ProtectedGlobal Qz2a5 Qz7f.
Import Qz162 Qz1a6d Qz82e Qz684 Qz8c Qz46 Qz4b Qzefc Qz114d Qz14f Qza4 Qzf4b Qz183 Qz7e Qz4d.
Import lemmas.
Import Qz1e89.
Import extra.
Import Qz7 Qz3fc Qz3fa Qz6a3 Qz400 Qz6a2 Qz3fe Qz39b Qz17ab Qz9fd Qz9f7 Qzdea Qze1d Qze55 Qz843.
Import Qz96.
Import Qz1e86 Qz50 Qz13e7.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "journal_n"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Theorem receipt_hash_count {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "journal_n"] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qz50.state_frame t=Qz50.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.

Import Qz1e89.
Import extra.
Import Qz1099 Qz180.

Import Qz1e88 Qz117e Qzde9 Qz1e85 Qz50 Qz324.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem receipt_account_count {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(ProofBatch0088.Qz1e85.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz3622.

Module Qz3623.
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
Import Qz2a0 Qzdb Qz3 Qz1 Qz172b Qz46 Qzd57 Qz354a Qzdd9 Qz1637 Qz260 Qzdde Qz183 Qz17 Qz7e Qz50 Qz3295 Qz354b Qzddf Qz5 Qz9b4 Qz162 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Theorem mutable_jset_writer {F}(s t:state 64 F)hp tx log tab key val ret field:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
aligned 3 hp ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n hp ->List.In field [16;48;64] ->leaf_table_slot s tx field tab ->owner_journal s tx log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log /\ owner_journal en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Field Slot (Hist & num & Count & CapN & Targets) Run.
set(root:=function_body guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(jset_records_all_key_frames root start s t hp log n tab ret M H Fit ltac:(lia) J Cap Count T Al0 At Run)
as(top & other & _ & Reach & _ & _ & _ & _ & _ & Ph & Retained & Older & _).
pose proof(publication_unique s z other (proj1 M) Site Reach)as <-.
unfold heap_ptr_at in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(jset_publishes_catalog root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\leaf_table_slot s tx off tb)
M H Fit ltac:(lia) J Cap Count T (ex_intro _ field(conj Field Slot)) Targets At Run)
as(_ & zz & _ & Reach2 & _ & _ & _ & _ & _ & _ & NewTargets).
pose proof(publication_unique s z zz (proj1 M) Site Reach2)as <-.
pose proof Count as N.
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(owner_hist_at_entry s z en tx log hp next n Hist Count H Older D B
ltac:(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size) Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+ change(FLOOKUP(globals z |+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite frame_slot_offset by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb & ky & val0 & Cell & K0 & V0 & off & I & Dom & Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
* assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
* change(gas_cell z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell;rewrite Older;[exact Sl| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3623.

Module Qz3624.
Import Qzd6c Qzf0b Qz3542 Qz1a79 Qz1a5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz66d Qz6b5 Qzd62 Qz154e Qzdb Qz3 Qz1 Qz172a Qz46 Qzd64 Qz1935 Qzd57 Qzdd7 Qz260 Qz189e Qz17 Qzc30 Qz1736 Qz26da Qzd63 ProtectedGlobal Qzefa Qz3295 Qzd6c Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz1934 Qz1444 Qz189c Qzd75.
Import Qze58 Qz9f7 Qz1617 Qz1618 Qze55.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section RuntimeMarks.
Context {F:Type}(bs tx log msg fence first:word 64).
Variable extra:word 64->N->Prop.
Lemma runtime_set_history (s t:state 64 F) (in_block:bool) row tab key value ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->extra log journal_bytes ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Log Links BlockOnly Member Slot M T K V Fit Query Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map table_address(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:truncate_row s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(reusable_address_unique s hp hp item br Ready (proj1 Rb));
pose proof(proj2 Sb);change(gas_cell s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r Ready (proj1 Tr));congruence).
now subst item. }
destruct(linked_ordered_insertion s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).

intros (Hist & num & Count & Room & Targets).
assert(Check:globals_check journal_key (routine_keeps_global journal_key 16) (function_body guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Check s t _ (proj1 M) Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off FitO;unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

destruct(Range _ _ Log)as(_ & _ & LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt FitO.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(W _ _ _ Log);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold heap_ptr_at in H0,P;rewrite P in H0;injection H0 as <-.
rewrite Ct in C0;injection C0 as <-.
destruct(Hist hp num H Count off I)as(r & S & Tr & Away & Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
gas_cell t(journal_slot log i)o=gas_cell s(journal_slot log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(table_address item=table_address r))eqn:Match.
+ apply bool_decide_spec in Match.
assert(E:r=item)by(exact(reusable_address_unique s hp hp r item (proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(replace_arrays item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
* intros b len b' len' [-> ->] Seg;apply(proj2(proj1 Kept (replace_arrays item a) ltac:(apply in_elt))
_ _ _ _ Log Seg).
* refine(retained_keys_transport s t log(w2n num)(w2n num)hp stop item(replace_arrays item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(journal_key_region_grow hp item ky stop Region (proj1 Span)).
-- exact(key_region_after_insertion t hp item ky stop a Fresh Region New (proj1 Span)).
+ assert(Ne:table_address item<>table_address r)by(intro E;assert(Bb:bool_decide(table_address item=table_address r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(retained_keys_transport s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame (fun k R=>journal_key_region_grow hp r k stop R (proj1 Span)) Saved))].
apply(widen_truncate_row t hp stop r (proj1 Span));apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec & Mem & Eq).
destruct(row_binding_member s tx _ fresh spec Tx Mem)as(xs & q & ys & E & ((_ & Gq) & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb & ky & val & Cell & K0 & V0 & off & I & D & Sl).
exists tb,ky,val;rewrite !Record by (clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End RuntimeMarks.
End Qz3624.

Module Qz3625.
Import Qz3624 Qz67e Qz889.
Import Qzdea.
Import Qz3.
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
Import Qzd6a Qzdb Qz1edc Qz172a Qz46 Qzd57 Qzdd7 Qz260 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.

Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3395 Qz3600 Qzf76 Qz1f18 Qz17 Qz19d Qz1a3 Qz1 Qz39b Qz6af.

Import Qz1a7a Qz3601 Qz1a78 Qz66d Qzefd Qz1a52 Qz11fa Qz30dc Qz170c Qz9f7 Qz18ac Qz6b5.

Theorem mutable_set_rollback (s t:S)bs tx msg fence first owns log row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns log journal_bytes ->
List.In row tx_rows ->record_offset row<>32 ->
gas_cell s tx(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_query (record_key_size row) owns key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Group Bs Tx Log Member Diff Slot M T K V Q Run (Links & J) St.
split.
- split.
+ exact(payment_runtime_set_by s t bs tx msg fence first owns false row dst key value ret
Group Bs Tx Links ltac:(discriminate) Member Slot M T K V (or_intror Q) Run).
+ exact(runtime_set_history bs tx log msg fence first owns s t false row dst key value ret
Group Bs Tx Log Links ltac:(discriminate) Member Slot M T K V (proj1 Q) (proj2 Q) Run J).
- refine(mark_keeps_untouched s t bs tx msg fence first owns (Some false) row dst key value ret
Group Member Diff Slot M T K V Run St _).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns (Some false) row dst key value ret
Group Member Slot M T K V Run))as Keep.
pose proof Group as(hp & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold gas_cell;apply(Keep tx 72 _ Tx).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz3625.

Module Qz3626.
Import Qz18a1.
Import Qz3623 Qz3625 Qz353f Qz35fa Qz35fb Qz3543 Qzd66 Qz183 Qz18ad Qzf0b Qz3295.
Import HostMemory.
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
Import Qzd6b Qz18a0 Qz1a64 Qz13e7 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qzd68 Qz46 Qzd57 Qz17 Qz2ff Qz67e Qz7e Qz50 Qzefa Qz1a73 Qz1a7a Qz18a4 Qz18f0 Qz18a9 Qz1a65 Qzddf Qz67b Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem mutable_jset_rollback (s t:state 64 HostMemory.HostMemory)bs tx log msg fence first (owns:word 64->N->Prop) spec dst key val rv:
mapped s ->owns bs 80 ->owns tx 72 ->owns log journal_bytes ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->runtime_tables_owning s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Ms OwnB OwnT Jown (J & Cap) Before After Member Off Slot Mut Query Tab K0 Value R Run (Links & J0) St.
pose proof R as(h & os & fs & ws0 & Ptr & Ah & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & Tr & _ & _ & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & _ & (Dd & _) & _).
destruct(mutable_jset_writer s t h tx log dst key val rv (record_offset spec) Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia) ltac:(lia) Mut (conj Dd Slot) J0 Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write & Je).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(reserved_tables_across_journal s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _ (or_introl eq_refl)) (Nm _ (or_intror(or_introl eq_refl))) Dom Byte Write)as Ren.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Se:untouched_storage en tx fence).
{ refine(untouched_by_frame s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold gas_cell;apply Write;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia) Field (path_mapped _ _ _ _ Ms Visit) T K V Query Exec (conj L Je) Se)
as((Lf & Jf) & Sf).
split;[exact(conj(caller_table_links_frame fin t End Lf)(admission_journal_frame fin t tx log End Jf))|].
change(untouched_storage (state_frame t) tx fence);rewrite End.
exact Sf.
Qed.
End Qz3626.

Module Qz3627.
Import Qz13e7.
Import Qz3615 Qz2ca6 Qz2ca3 Qz2ca8.
Import Qz3614 Qz1915.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.

Theorem reserved_sponge_frame (start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:
mapped entry ->heap_ptr_at entry hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp<=w2n top ->w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->
memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n heap_limit<=w2n a ->memory t a=memory entry a) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry ->live t /\(tx_rows_ready entry tx ->tx_rows_ready t tx).
Proof.

intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
pose proof Tb as(hq & a0 & b0 & Hq & Al & Cap & Grp).
pose proof(warm_heap_unique entry hq hp Hq H)as ->.
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia) Dm Bm (fun a Bound Hi=>Band a ltac:(lia) Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qz3627.

Module Qz3628.
Import Qz3619 Qz3606 Qz35fc Qz3622 Qz9ec Qzdf9 Qz360e Qz260 Qz3626 Qz889.
Import Qz1.
Import Qz13e7.
Import Qz3615 Qz2ca6 Qz2ca3 Qz2ca8.
Import Qz3614 Qz1915.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.


Import Qz3627 Qz1e8d Qz1e86 Qz2501 Qz67e Qz66d Qz9ae Qz2f5 Qz2f4 Qz1853 Qz1e8e Qz1d Qz50.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")outside_state_init root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
live larger en /\owned_query 32 larger hp /\(tx_rows_ready s tx ->tx_rows_ready en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(warm_heap_unique _ hq hp Hq H)as ->.
destruct(receipt_hash_count s t hp clen _ _ _ ret Ms H Cap Clen (reached_set_code_workspace start s M Base Root) Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In] in I|-*;tauto).
pose proof(aligned_heap_next hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm (fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n sponge_frontier)with 2701132496;change(w2n heap_limit)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:runtime_tables_owning en bs tx msg fence first larger).
{ refine(runtime_tables_with_block s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate (proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns (block_key_address bs) (w2n pl)
ltac:(lia) A B KeyOwn Pre (proj1 Sc) H Top ltac:(lia) (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold contained_word].
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Qz3628.

Module Qz3629.
Import Qz3622.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz17 Qz46 Qze5 Qzf4e Qz1e85 Qz1e86 Qz93e Qz324 Qz60 Qz1 Qz8c Qz82e Qz65a.
Import asm.
Import Qz1a71.
Import extra.
Import Qz1e87 Qz1e89 Qz1e8a Qzde9 Qz50 Qzdb Qz324 Qz1 Qz2ff Qz4b Qz162 Qz46 Qz1e88.
Import Parameters.
Import Qz1e8b.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz9ae Qz2f5 Qz2f4.
(* Both allocation paths preserve the world-state pointer. *)
Local Example updates_ws:keeps_key(strlit "ws")outside_state_init code_account_updates=true.
Proof. vm_compute;reflexivity. Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem receipt_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice_high s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(mapped_preserved _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(apply G;discriminate) ltac:(intros k [<-|[<-|[<-|[]]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia)) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(receipt_account_count c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(mapped_preserved _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1(path_mapped _ _ _ _ M Body)) updates_ws Visit)) Keys Hi Pc) Exec).
Qed.
End UpdatesHigh.
End Qz3629.

Module Qz362a.
Import Qz3619 Qz3606 Qz35fc Qz3622 Qz9ec Qzdf9 Qz360e Qz260 Qz3626 Qz889.
Import Qz1.
Import Qz13e7.
Import Qz3615 Qz2ca6 Qz2ca3 Qz2ca8.
Import Qz3614 Qz1915.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.


Import Qz3627 Qz1e8d Qz1e86 Qz2501 Qz67e Qz66d Qz9ae Qz2f5 Qz2f4 Qz1853 Qz1e8e Qz1d Qz50.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qz3628 Qz3629 Qz18bb Qzde9.
Theorem reserved_set_code (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

has_word s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\tx_rows_ready x tx in
(forall en x y v dst desc,reached root s set_code_updates en ->reached set_code_updates en(function_body guestFn_jset)x ->
owned_query 32 larger hp ->has_word x(strlit "t")dst ->has_word x(strlit "key")hp ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word dst ->Q x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->state_frame y=state_frame x ->Q x ->Q y).
{ intros x y My E ((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y (proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
split;[|change(tx_rows_ready(state_frame y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own) Ord Fr x y Mx (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:has_word en(strlit "code")ptr).
{ unfold has_word in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key K;unfold has_word in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y (_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(receipt_code_updates en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx (proj1 Qx) E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx) E))fin ret Ts Hh CodeEn Hc Eu (conj (conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a) High Fr (or_introl Pre) BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound) L
(Nm _ (or_intror(or_intror(or_introl eq_refl)))) Fee St). }
destruct(Same fin t(mapped_preserved _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(runtime_table_restriction t bs tx msg fence first larger owns (fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Qz362a.

Module Qz362b.
Import Qz2ca3 Qz2cce Qz18f0 Qz361a Qz2d9d Qz18ee.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz3393 Qz338f Qz3391 Qz175c Qz18b4 Qze5.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).


Theorem loop_journal_data (s t:S) hp top cnt:
mapped s ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->
frame_record ev ->owns log journal_bytes ->creation_journal_bounds bs tx log bo arr floor ->
P s ->Scan t ->P t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned (BL & LB & BA & AT & AF)
((Sc & _) & Cache & (Storage & cap & Hcap & Account) & Link & (src & From & Src) & dst & To & Dst) St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Fp & _).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:heap_ptr_at t top)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:journal_older_frame s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(tx_rows_ready_hole_below s t bs tx msg fence first owns log journal_bytes hp top Tables Owned ltac:(lia) ltac:(lia) R Ptr After (proj1 Span) Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(journal_keeps_creation_rows s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _) Storage Account Ts Dom Byte Old)as(Empty & Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(raise_account_row t tx hp top Ready(proj1 Span)))))|].
split.
- unfold gas_cell;rewrite Write;[exact Link| |];destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;
change(w2n hp<=w2n top<=scratchStart)in Span;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell s msg j).
{ intros j Hj;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).

pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:runtime_tables_owning t bs tx msg fence first R).
{ refine(reserved_tables_across_journal s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned) _ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a (_ & b & len & O & (Low & High) & Away);apply Old;[|exact Away].
destruct Full as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s hp item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.
End Qz362b.

Module Qz362c.
Import Qz2ca3 Qz2cd6.
Import Qz1d91.
Import Qz2cd5 Qz18ae.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).

Definition commit_layout (s:S):=Lay s /\Scan s owns /\authorization_tables s written second /\
forall a,(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a ->
memory s a=memory head a.

Theorem loop_account_layout (s t:S) row dst key value ret:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row tx_rows ->~List.In(record_offset row)[8;24;40;56] ->record_offset row<=64 ->
strong_transaction_target s row dst ->gas_cell s tx(record_offset row)=Word dst ->
owned_query (record_key_size row) owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
commit_layout s ->commit_layout t /\
((record_offset row=16 \/record_offset row=48) ->tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Fr Sub Pl Bo Link Member Off Size Linked Slot (Fit & Cover) T K V Run (L & (Sc & Ix) & Tb & Wt).
pose proof(join_reservations s bs tx msg fence first owns owns (proj1 Sc) (proj1 Sc))as Full.
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns owns row dst key value ret M L Ix Full Sub Member Off Size Linked Slot Fit Cover T K V Run)as(Lt & St & New & Stable & High & Warm0 & _ & Exp).
split.
2:{ intros Offs Rows.
refine(tx_rows_after_strong_set s t bs tx msg fence first owns row dst key value ret (proj1 Sc) Member Offs Slot M T K V Run Rows _ Exp).
intros i OffI;unfold gas_cell;apply(Stable tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto))).
destruct(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & Fp & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O;exact(Stable b len a(or_introl O))).
assert(Warm:forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)
by(intros h r H Rr;exact(Warm0 h r 152 H Rr(or_introl eq_refl))).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
- destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
- apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
- apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mw;lia.
- inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply Mw;lia.
- apply Mw;lia.
Qed.
End Storage.
End Qz362c.

Module Qz362d.
Import Qz11fa.
Import Qz362c Qz2cd9 Qz2cd8 Qz2cad Qz19b6 Qz2c92 Qzdd9.
Import Qz1d91.
Import Qz1a64.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Theorem loop_journal_layout (s t:S) (next cnt:word 64):
mapped s ->frame_record ev ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->
owns log journal_bytes ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n next /\w2n next<=w2n heap_limit /\journal_write_frame s t hp next log) ->
L s ->L t.
Proof.
intros Ms Fr Pre Ord OwnLog JLo JB BA AT ArrF PB MT TW G Dm Bm Al Grow (Lay & (Sc & Ix) & Tb & Wt).
assert(JHi:w2n log+journal_bytes<=w2n tx)by lia.
pose proof Tb as(hp & a0 & b0 & H & Alh & Cap & Grp).
destruct(Grow hp H)as(Lo1 & Hi1 & Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique_rd _ h1 hp H1 H)as E1;subst h1.
assert(Ht:heap_ptr_at t next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n heap_limit)by lia.
destruct(authorization_layout_hole_frame_sz_rd s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp next log journal_bytes
Lay Ix Ms H Ht Al Span
(fun old fresh warm _ _ _ G0 a C=>lookup_cells_avoid_hole_sz_rd s bs tx msg fence first hp log journal_bytes owns old fresh warm RT OwnLog JLo JHi H G0 a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).

split;[exact Lt|split;[exact(conj(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns _ RCt)Ixt)|split]].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n log+journal_bytes<=w2n a)by(intros ax Wax;lia).
exact(authorization_tables_frame s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Hit;rewrite<-(Wt a Hit).
pose proof(authorization_tables_floor s written second hp Tb H).
destruct(auth_band_cases start bs pl bo ev msg tab a Hit)as[W|(EndA & _)];[|apply Band;lia].
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Inside;apply Band;lia.
+ subst a;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n next<=scratchStart)in Hi1.
apply Write;[right|];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Storage.
End Qz362d.

Module Qz362e.
Import Qz362b Qz3396 Qz2ca3 Qz2cd6 Qz18bb.
Import Qz18b7 Qz1d8f.
Import Qz362d Qz18f8 Qz1e76.
Import Qz11fa.
Import Qz362c Qz2cd9 Qz2cd8 Qz2cad Qz19b6 Qz2c92 Qzdd9.
Import Qz1d91.
Import Qz2cd5 Qz18ae.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x /\tx_rows_ready x tx).
Lemma code_48_set (s t:S) dst key val ret:
mapped s ->(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
owned_query 32 owns key ->gas_cell s tx 48=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run ((Ls & Data) & Rs).
pose proof Ls as(LayS & (Sc & Ix) & _).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(strong_target_of_rows s tx row48 dst Rs (or_intror eq_refl) Slot)as Strong.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia) Strong Slot Q T K V Run Ls)as(Lt & NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->runtime_tables_owning s bs tx msg fence first R ->
runtime_tables_owning t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(join_reservations s bs tx msg fence first owns R (proj1 Sc) RT)as Full.
assert(QR:owned_query 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & O & Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia) Strong Slot (proj1 Q) (proj2 QR) T K V Run)as(_ & _ & New & _).
exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror O) New). }
split;[split;[exact Lt|]|exact(NextRows (or_intror eq_refl) Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some false) row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc ((RT & _) & _);destruct Lt as(_ & ((_ & Cat) & Sep) & _).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.

Theorem loop_code_publish (root:prog 64)(entry s t:S) dst key val rv:
mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
owned_query 32 owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
gas_cell s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link (J & Cap) Q Tab K0 Value Slot Run ((Init & Data) & Rows).
pose proof Geo as(Before & JB & BA & AT & FloorLo).
pose proof Init as(_ & (R & _) & _).
pose proof(proj1 R)as(h & os & fs & ws0 & H & _ & Max & BL & TL & MF & Ff & Fh & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:gas_cell en tx 48=Word dst).
{ unfold gas_cell;rewrite Write;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) ltac:(lia) Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data (proj1(proj2 Mid)))as(MidData & Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia) Link Q Field T K V Exec (conj(conj Mid MidData)(Rnext Rows)))as(Last & Rd).
split;[|change(tx_rows_ready(state_frame t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto) Ord Fr fin t(mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.
End Qz362e.

Module Qz362f.
Import Qz6b0.
Import Qz3619 Qz3606 Qz35fc Qz3622 Qz9ec Qzdf9 Qz360e Qz260 Qz3626 Qz889.
Import Qz1de5 Qz100d Qz45b Qzd68 Qz1599.
Import Qz362a Qz362e Qz1c85 Qz6c4 Qz2c99 Qz2c93 Qz195d Qz945 Qz9ff Qz18f8 Qzd6b Qzd62 Qz18bb Qz7e.
Import Qz1.
Import Qz13e7.
Import Qz3615 Qz2ca6 Qz2ca3 Qz2ca8.
Import Qz3614 Qz1915.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.


Import Qz3627 Qz1e8d Qz1e86 Qz2501 Qz67e Qz66d Qz9ae Qz2f5 Qz2f4 Qz1853 Qz1e8e Qz1d Qz50.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qz3628 Qz3629 Qz18bb Qzde9.

Theorem authorization_code_site (start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body call ->
reached deleg_body call valid_authority_body hs ->has_word hs(strlit "authority")key ->owned_query 20 owns key ->
lreach valid_authority_body hs q u ->calls_here q(strlit "set_code")xs ->Qz7e.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->finish_or_error o ->lower<=clock t ->
frame_record child ->(forall a len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet endp a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->gas_cell head msg 152=Word tab ->
(forall x,reached deleg_body call(function_body guestFn_jset)x ->creation_journal_names x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
(forall (R:word 64->N->Prop) p x y v,(forall a len,owns a len ->R a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->tx_rows_ready x tx ->(live R y /\tx_rows_ready y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(lreach_reached _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(delegation_set_code_entry call u q xs b ls rt (proj1 Mc) Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(valid_body_mutation_addr hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(quiet_call_finishes_as_return u t (strlit "set_code") xs _ ls rt o (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[ret ->].
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base (reached_trans _ _ _ _ _ _ Root At) H Hlen Run Fr ltac:(apply Sub;left;apply message_prefix_region) ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia) AF BsW Ord Sp Pl ltac:(lia) ltac:(lia) Mt Tw Hcode ltac:(apply Sub;left;right;auto) _ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first (fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))
_ _ _ (Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V (proj1(proj1(proj1(proj2(proj1 OldX))))) EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
set_code_updates en x y dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) Visit) Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj))) Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh (X & RX) EvalX.
pose proof(reached_return_time _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step (fun a len=>owns a len \/(a=hp /\len=32)) p x y v (fun _ _ O=>or_introl O) Kind
(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr) _ EvalX ltac:(lia) X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Qz362f.

Module Qz3630.
Import Qz2ca3 Qz2cce.
Import Qz18b7 Qz1d8f.
Import Qz362d Qz18f8 Qz1e76.
Import Qz11fa.
Import Qz362c Qz2cd9 Qz2cd8 Qz2cad Qz19b6 Qz2c92 Qzdd9.
Import Qz1d91.
Import Qz1a64.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).
Lemma commit_layout_same s t:owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros owned Ord M E D B A.
- destruct A as(Layout & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s t h h Ex Layout (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.

Qed.

Theorem loop_jset_layout (entry s t:S) key rv:
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
L s ->L t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M At Addr Q Base Fr (Before & JB & BA & AT & FloorLo) PB MT TW Ord Link (J & Cap) (Storage & hp & H & Account) Run Init.
pose proof Init as(_ & (R & _) & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(dst & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame commit entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
destruct(journal_keeps_creation_rows s en bs tx msg fence first owns h log h (proj1 R) H Jown After
(N.le_refl _) Storage Account (Nm _ (or_intror(or_introl eq_refl)))Dom Byte (fun a Hi=>Write a(or_introl Hi)))as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word dst)by(now rewrite TxWord by lia).
assert(Strong:strong_transaction_target en modified_account_spec dst).
{ apply(creation_account_destination en tx h dst Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.

assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) Ord Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en fin modified_account_spec dst key val v Me Fr Base PB ltac:(lia) Link Member ltac:(vm_compute;intuition discriminate) ltac:(unfold modified_account_spec;cbn;lia) Strong Field Q T K V Exec Mid)as(Last & NextRows).
split.
2:{ intros Rs;change(tx_rows_ready(state_frame t)tx);rewrite End.
apply(NextRows (or_introl eq_refl)).
refine(tx_rows_ready_hole_below s en bs tx msg fence first owns log journal_bytes h top (proj1 R) Jown After ltac:(lia) Rs H Top (proj1 Span) Dom Byte _).
intros a Hi Hole;apply Write;lia. }
exact(commit_layout_same fin t ltac:(apply Base;left;right;auto) Ord (mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.
End Qz3630.

Module Qz3631.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz3393 Qz338f Qz3391 Qz175c Qz18b4 Qze5.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).

Theorem loop_commit_data input ctxt s0 k lower (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start commit s ->lower<=clock t ->
creation_journal_names s log ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run
((Sc & Ix) & Cache & Rows & Link & (src & From & Src) & dst & To & Dst) End.
assert(Reg:registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time (or_introl(conj eq_refl Names))
M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next & _ & CT).
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct Names as(J & Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a).
{ intros a [->|Cases].
- left;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold contained_word;destruct Cases as[->| ->];rewrite frame_slot_offset by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap Reg Rows Run)as(_ & _ & Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold gas_cell;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold gas_cell;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.
End Qz3631.

Module Qz3632.
Import Qz3619 Qz3626 Qz360e Qz18f2 Qz18f1 Qz889.
Import Qz2ca3.
Import Qz3630 Qz3631 Qz1e72 Qz1d8f Qz18b7 Qz18af Qz18f3 Qz18f4 Qzd70.
Import Qz362d Qz18f8 Qz1e76.
Import Qz11fa.
Import Qz362c Qz2cd9 Qz2cd8 Qz2cad Qz19b6 Qz2c92 Qzdd9.
Import Qz1d91.
Import Qz1a64.
Import Qz2cb9 Qz2cba Qz2cbb.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz3395 Qz18ee Qz889 Qz6b5.
Import Qz2c84 Qz2c86 Qz3617 Qz1e45 Qz1e44 Qz18be Qz1e35 Qze5 Qz46 Qz1a51 Qz66d Qz67e Qz3396 Qz1599 Qz1a59 Qz175c Qz18b4.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower (en t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start commit en ->lower<=clock t ->
creation_journal_names en log ->
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(tx_rows_ready en tx ->tx_rows_ready t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run (Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(tx_rows_ready en tx ->tx_rows_ready x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z (proj1(proj1(proj1(proj2 Ls)))) Owned Eq Dom Byte Fee St0). }
2:{ exact(commit_layout_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold heap_ptr_at;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold gas_cell;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(observed_commit_return en t IH ret Map Run _ Same _ (fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-Eq;exact My).
exact(Same x y Mx (f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) (proj1 Map) Visit)as Bind.
assert(Ju:creation_journal_names u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(loop_jset_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands en u tx (proj1 Map) Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(modify_state_commit_journal_key en u key (proj1 Map) Key Visit)as K0.
change(has_word u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec dst key val value
Mu _ _ _ Ju (proj1 Bounds) L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia) ltac:(lia) ltac:(lia)(proj1 Ju)(proj2 Ju) C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(mapped_preserved _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data (proj1(proj2 Lt))).
Qed.
End Storage.
End Qz3632.

Module Qz3633.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2a0 Qz3 Qz1 Qz46 Qz191 Qzc43 Qz17 Qz63 Qz2ff Qz58 Qz50 Qz19d Qz7e Qz684 Qz1a3 Qz162 Qzde9 Qz1a2 Qz8c Qz2b7 Qz4b.
Import Qz5.
Import Qz117e.
Import Parameters.
Open Scope N_scope.


Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example nonce_shape:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Ne].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.

Import Qz2a5 Qz2f9 Qz3e.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key (preserves_key key 5) nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_increment_nonce_entry {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->state_frame en=state_frame s ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite nonce_shape in Run.
destruct(returning_binding_state _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-nonce_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,has_word s(strlit "addr")key ->has_word(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(Qz2f9.unary_entry_value _ _ _ _ _ _ _ _ (proj1 nonce_callee_bindings) Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt eq_refl Arg (Same s (set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp & Heap & Align & Cap).
destruct(returning_sequence nonce_copy (Seq nonce_store nonce_finish) before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied (strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & _ & Frame & HighCopy).
destruct(returning_sequence nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Store))as AtFinish.
destruct(returning_sequence nonce_commit (panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply return_zero_state in End;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,has_word s(strlit "addr")key ->
has_word(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:has_word updated(strlit "addr")key).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I),
(framed_sound (strlit "addr") nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:has_word updated(strlit "a")hp).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn [nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_ & Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_ & Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).
assert(Updated:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold heap_ptr_at;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 5) nonce_copy (Check key In)
before copied None (path_code _ _ (proj1 Map) _ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(state_frame saved=state_frame last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated (set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.

Theorem receipt_increment_nonce_high {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(receipt_increment_nonce_entry s t ret R Post Map Initial Same ReturnFrame
(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End Qz3633.

Module Qz3634.
Import Qz3619 Qz35fc Qz360e Qz260.
Import Qz3618 Qz2ca3 Qz2ca4 Qz1eda.
Import Qzde9 Qz3633.
Import Qz3615.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz45b Qz5f Qz2ac Qz4ff Qz6cf Qz484 Qz482 Qz481 Qz63 Qz7e Qz17 Qz466 Qzf0b Qz18be Qz1599 Qz67b Qz18b7 Qz175c Qz18b4 Qz4b Qz162 Qzc2d Qzc30 Qz46 Qz1 Qz2b7 Qz2ff Qz22 Qz5 Qz3 Qz6cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4c9 Qz18d4 Qz464 Qz51 Qz50 Qz18c0 Qz31f Qz9ff Qz2a5 Qz2f5 ProtectedGlobal Qz18e4 Qz954 Qz31c Qz945 Qz17bd Qz1a2.
Import Qz9b7 Qz45f Qz972 Qz18c5.

Import Qz18e6 Qz18e5 Qz3393 Qz2c81 Qz3392 Qz338a Qz1d Qze5 Qzdb Qz46 Qzdf8 Qz12c7 Qz1a3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3617 Qz1d91 Qz1e45 Qz1d8f Qz1da6 Qz1e44.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).


Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce (s t:S) ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
frame_record ev ->owns fence(w2n first-w2n fence) ->
evaluate(function_body guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f, f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(function_body guestFn_increment_nonce)s(function_body f)en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->P en ->
evaluate(function_body f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm (Init0 & Rows0);split;[|exact(loop_rows_same ss tt tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,state_frame v=state_frame u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v (proj1(proj1(proj1(proj2(proj1 Pu))))) Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(receipt_increment_nonce_high s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(mapped_preserved _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_introl eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_ & _ & (h & a0 & b0 & H & Al & Cap & _) & _) & _) & _).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0) & J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns (proj1 Gr) Region
Ptr Top (proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B (fun a Bound _=>Keep a Bound) L0 (Nm _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation y msg).
{ exact(registered_scan_handler_field sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(warm_heap_unique sub h0 h H0 Ptr)as Eq0;subst h0.
exact(tx_rows_ready_low sub y tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub y written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub y bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_intror eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Qz3634.

Module Qz3635.
Import Qz30dc Qz3443 Qz170c Qz11fa Qz67b Qz889 Qzefa.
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
Import Qzd6a Qzdb Qz1edc Qz172a Qz46 Qzd57 Qzdd7 Qz260 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.

Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_lookup (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
lookup_kept e site bs tx msg owns ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Group H Last Grow Bs Ts D B Low Read Below Key (Links & OldJournal) St.
pose proof Group as(h & old & fresh & warm & Layout).
pose proof Layout as(Ptr & _ & _ & BT & TF & FM & MF & FH & B0 & T0 & Block & Tr & Warm & Gr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
pose proof(Read hp old fresh warm H Block Tr Warm Gr)as Rows.
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_cold_growth e site bs tx msg fence first hp top old fresh warm owns
Layout _ Last Grow (eq_trans Bs B0) (eq_trans Ts T0) D B Links).
intros a A;apply Rows.
destruct A as[X|[X|[X|(r & b & len & I & Seg & Cell)]]];[now left|now right;left|now right;right;left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|now split].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & Eq & (Dom & Field) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique e hp hp q r Rq (proj1 T)).
rewrite(proj2 Slot)in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg In)).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz3635.

Module Qz3636.
Import Qz3635 Qz3619 Qz2a5 Qz260 Qzd57 Qz2f5.
Import Qz3618 Qz2ca3 Qz2ca4 Qz1eda.
Import Qz1.
Import Qz3616.
Import Qzdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.


Import Qz6c4 Qz1dc8.

Import SourceSemantics Parameters.
Import Qz1d91 Qz1dc9 Qz1dca Qz1dc7 Qz175c Qz18b7 Qz18b4 Qz1853 Qz1d90 Qz6af Qz46 Qz162 Qz4b Qzdf8.

Import Qz195d Qz100d Qz1e44 Qz1d8f.

Import Qz1e45 Qz3393 Qz3392 Qz338a Qze5 Qz4ab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3615 Qz1de5 Qz2c93 Qz2c78 Qz1de6 Qz101c.

Import Qz3612 Qz3443 Qz2ca2 Qzf76 Qz974 Qz2f5 Qz1cb6 Qz1247 Qzf0b Qz175c Qzc30 Qz18bb.
Theorem cache_authorization_setter (start head u t:S) ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0 (watch:word 64->Prop) child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start authorizations_loop head ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->written<>second ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->
Qz7e.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(body,entry)=(o,t) ->finish_or_error o ->
heap_ptr_at head initial ->w2n initial<=w2n heap_limit ->
has_word u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n heap_limit<=w2n c) ->
frame_record child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses (fun b len=>b=key0 /\len=24) in
live entry /\tx_rows_ready entry tx ->cache_below entry written ->
(live t /\tx_rows_ready t tx) /\cache_below t written /\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0) Below.
pose proof(auth_setter_keeps_rows head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(authorization_setter_read_frame_x head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qz1247.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=function_body guestFn_htab_set)in Id;subst body.
destruct(setter_completed_return _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(setter_layout_globals _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(authorization_tables_floor entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia) ltac:(lia) (fun a K=>Kept a(or_introl K)) Read Below (proj1 Sc) Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns (proj1 Sc) H Ht (proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia) Read L _ Fee St).
exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_set)
ltac:(vm_compute;reflexivity) entry t _ (proj1 Me) E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(transfer_fields_lookup entry t bs tx msg fence first addresses hp stop child owns (proj1 Sc) H Ht (proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia) Read _ Fields).
unfold gas_cell;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz3636.

Module Qz3637.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18e7 Qz18a4 Qzf0b Qz18ea Qz18ec Qz18ac Qz67e Qzd6b Qzd68 Qzd62 Qz2ff Qz17 Qz972 Qz973 Qzd0f Qzc30 Qz6b0 Qz6b5 Qz889 Qz7e Qz19d Qz1a3 Qz31f Qz46 Qz1 Qz5 Qz3 Qz162 Qz67b Qz183 Qz51 Qz945 Qz1a2 Qz482 Qz12c7.
Import Qz18c8 Qz18c5 Qz654 Qz320 Qz2f4 Qz6b8.
Import Qz18ed Qz2c89 Qz18d4.
Import Qz466.
Import Qz4b3.
Open Scope N_scope.

Import Qz2c8a Qz145f Qz4c1 Qz1250 Qz1247 Qz3619 Qz2c78 Qz4c6.
Local Opaque evaluate guest_table guestAst.
Local Definition check_tail:=match function_body guestFn_validate_authorization_checks with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition code_family:=Eval vm_compute in grow_preparation 14 [strlit "get_code";strlit "is_valid_delegation"].
Local Definition code_member f:=existsb(fun k=>bool_decide(k=f))code_family.
Local Example tail_only_code:
forallb(excluded_entry foreign_code_set code_member)(functions guestAst)=true /\
excludes_site foreign_code_set code_member check_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma getter_mark_key {F} root(s u:state 64 F) field key:
extended_read_root root ->code s=guest_table ->has_word s(strlit "addr")key ->
reached root s(dispatch_set_call field)u ->has_word u(strlit "addr")key.
Proof.
intros Source C Addr Visit.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) root s _ _ C
ltac:(destruct Source as[->|[->|[->| ->]]];first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
refine(read_key_at_site root s key C ltac:(destruct Source as[->|[->|[->| ->]]];first [exact deploy_read_path|vm_compute;reflexivity]) Addr _ u Visit _).
destruct field;first [reflexivity|discriminate Allowed].
Qed.

Local Lemma reached_first_step {F} root(start:state 64 F) q u:reached root start q u ->
(q=root /\u=start) \/exists p1 s1,child_run root start p1 s1 /\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|eapply reached_child;eassumption].
Qed.
Lemma validation_mark_key {F}(s u:state 64 F) field key:
code s=guest_table ->has_word s(strlit "authority")key ->field<>transaction_code ->
reached(function_body guestFn_validate_authorization_checks)s(dispatch_set_call field)u ->
has_word u(strlit "addr")key.
Proof.
intros C Auth Ne Visit.
change(reached(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]check_tail)s(dispatch_set_call field)u)in Visit.
destruct(reached_first_step _ _ _ _ Visit)as[[Bad _]|(p & x & Step & Rest)];[discriminate Bad|].
pose proof(path_code _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))as Cx.
inversion Step;subst;clear Step.
- assert(Lk:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
match goal with H:Qz7e.entry_call s _ _ _ _ _|-_=>
destruct(checked_scalar_call_argument s _ _ _ _ _ _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C H Lk eq_refl eq_refl)
as(a & -> & V & K)end.
cbn[eval lookup_kvar]in V;unfold has_word in Auth;rewrite Auth in V;injection V as <-.
exact(getter_mark_key _ _ _ field key (or_intror(or_introl eq_refl)) Cx K Rest).
- pose proof(excluded_reach _ _ (proj1 tail_only_code) _ _ _ _ Cx (proj2 tail_only_code) Rest)as E.
destruct field;first [discriminate E|contradiction].
Qed.

Definition loop_key_name f:=if decide(f=strlit "validate_authorization_checks")then strlit "authority" else strlit "addr".

Theorem authorization_mark_key {F}(s u:state 64 F)f field:
writer_nowarm f=true ->List.In f loop_readers ->code s=guest_table ->
reached(bodyof f)s(dispatch_set_call field)u ->field<>transaction_code ->
f<>strlit "get_code" /\forall key,has_word s(loop_key_name f)key ->has_word u(strlit "addr")key.
Proof.
intros W Read C Visit Ne.
unfold loop_readers in Read;cbn[map List.In]in Read.
destruct Read as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- discriminate W.
- split;[discriminate|intros key A;exact(validation_mark_key s u field key C A Ne Visit)].
- split;[discriminate|intros key A;exact(getter_mark_key (function_body guestFn_account_exists)s u field key
(or_intror(or_intror(or_intror eq_refl))) C A Visit)].
- split;[discriminate|intros key A;exact(getter_mark_key (function_body guestFn_get_pre_state_account)s u field key
(or_intror(or_intror(or_introl eq_refl))) C A Visit)].
- pose proof(excluded_reach _ _ (proj1 code_set_sites_checked) _ _ _ _ C (proj2 code_set_sites_checked) Visit)as E.
destruct field;first [discriminate E|contradiction].
Qed.


Import Qz1a59.
End Qz3637.

Module Qz3638.
Import Qz1dc8 Qz1758 Qz100d Qzdf8 Qz195d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18e7 Qz18a4 Qzf0b Qz18ea Qz18ec Qz18ac Qz67e Qzd6b Qzd68 Qzd62 Qz2ff Qz17 Qz972 Qz973 Qzd0f Qzc30 Qz6b0 Qz6b5 Qz889 Qz7e Qz19d Qz1a3 Qz31f Qz46 Qz1 Qz5 Qz3 Qz162 Qz67b Qz183 Qz51 Qz945 Qz1a2 Qz482 Qz12c7.
Import Qz18c8 Qz18c5 Qz654 Qz320 Qz2f4 Qz6b8.
Import Qz18ed Qz2c89 Qz18d4.
Import Qz466.
Import Qz4b3.
Open Scope N_scope.

Import Qz2c8a Qz145f Qz4c1 Qz1250 Qz1247 Qz3619 Qz2c78 Qz4c6.
Local Opaque evaluate guest_table guestAst.

Import Qz3637 Qz1250 Qz101c Qz1e41 Qz2c98 Qz18bb Qz461.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")authorizations_loop=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")authorizations_loop=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
End Qz3638.

Module Qz3639.
Import Qz3618 Qz2ca3 Qz2ca8.
Import Qz3614 Qz1915.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.
Theorem cache_recovery_step input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz7e.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->live t /\tx_rows_ready t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(authorization_layout_band_frame entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(warm_heap_unique _ digits d Hp Hd)as ->;lia. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qz3639.

Module Qz363a.
Import Qz3618 Qz2ca3 Qz2ca8.
Import Qz3615 Qz2ca6.
Import Qz3614 Qz1915.
Import Qz3639 Qz2500 Qz1dce Qz1c92 Qz1c93 Qz67e Qzf0b.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.
Theorem cache_authority_seed input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt rv
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz7e.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->exists key,heap_ptr_at entry key /\rv=ValWord key /\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\
tx_rows_ready t tx /\runtime_tables_owning t bs tx msg fence first(with_authority owns key) /\
owned_query 20 (with_authority owns key) key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as (Final & RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & oldb & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp (Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run (finish_resumes (Some(panSem.Return rv)) I))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t _ (proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }

destruct(successful_authority_at_entry_heap entry t hp rv Me H Al Cap Run Nz)as(Erv & Hz & B1 & B2).
pose proof(warm_heap_unique _ top(heap_next hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(successful_authority_region start entry t rv M(declaration_base _ _ _ D)Re Run Nz)as(gate & key2 & _ & Ek & _ & _ & _ & _ & _ & Words).
rewrite Erv in Ek;injection Ek as <-.
assert(Ex:authorization_regions_at written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(authorization_layout_with_query written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(warm_heap_unique entry h hp Ph H)in Ready.
destruct(instance_span entry hp row b0 len Ready Seg)as(_ & Le);unfold segment_apart;right;exact Le. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & _).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(runtime_tables_with_key entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.
End Qz363a.

Module Qz363b.
Import Qz3619 Qz361b Qz3602 Qz360e Qzdf9 Qz9ec Qz889 Qz6b0.
Import Qz3618 Qz2ca3 Qz2ca8.
Import Qz3614 Qz1915.
Import Qz3615 Qz18bb.
Import Qzd68 Qz1 Qz31f.
Import Qz3639 Qz2500 Qz1dce Qz1c92 Qz1c93 Qz67e Qzf0b.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.

Import Qz1de6 Qz363a Qz1758 Qz1edf Qz2a0 Qz17c7 Qz1250 Qz361e Qzd6b Qzd62 Qz18c5 Qz973 Qz972.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start capture_authority x ->
Qz7e.entry_call x(strlit "recover_authority")[auth_arg]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in

(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->gas_cell head tab 72=Word(n2w 0) ->
gas_cell head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
Qz7e.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->finish_or_error o ->
live x /\tx_rows_ready x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first (with_authority owns key) written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\tx_rows_ready t tx /\owned_query 20 (with_authority owns key) key /\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin (Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->memory_globals y=memory_globals s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z capture_authority child [auth_arg] b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw (conj (Same x entry Mx eq_refl eq_refl eq_refl Old) Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a)).
set(Ex:=fun (p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call (mapped_preserved _ _ _ _ Run Mx) eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(mapped_preserved _ _ _ _ Run Mx).
destruct(checked_scalar_call_argument u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc) En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(warm_finish_returns call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>returning_sequence _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(dispatch_set_exit warm_addresses call mid None (proj1 Mc) SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(account_setter_entry call warm_addresses pb ll rr (proj1 Mc) Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(has_word call(strlit "addr")actual)in Actual;fold call in K;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call child 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Seed)))) by(right;left;left;reflexivity);exact TabHead. }
change(gas_cell call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:runtime_tables_owning sub bs tx msg fence first(with_authority owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(runtime_group_snapshot z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=with_authority owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed) Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key (n2w 1) v R Mc Fr (fun b0 len H=>Inc b0 len(Sub b0 len H)) Pl Bt Link Free Full Q Dst Key Val Body (conj Init RowsZ))as (Final & RowsF).
pose proof(mapped_preserved _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own) Order Fr fin t Mf (read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun) Dm Bm Final). }
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(loop_rows_same fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry (proj1(proj1(proj1(proj2 Old)))) Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z capture_authority [auth_arg] b ls rt (Some(panSem.Return rv)) bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region) Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE)))) InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT (Inc _ _ Own) eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:gas_cell sub msg 152=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Init)))) by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None (Build_record_table 152 20 24 4) tab key (n2w 1) v
Full ltac:(now left) I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own) I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t (proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own) Read Dm Bm Ff Sf).
Qed.
End Qz363b.

Module Qz363c.
Import Qz3606 Qz35fc Qz353f Qz35fa Qzd57 Qz260 Qzd0d.
Import Qz3618 Qz2ca3 Qz2ca4 Qz2ca8 Qz2cce.
Import Qz2ca6.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz1e41 Qz1e35.
Import Qz2a5 Qz437 Qz22 Qz1ee4.
Import Qz4b9 Qz51 Qz6d1 Qz4ac.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d7b Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18f7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qzd63 Qz18b1 Qz18ef Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz18d4 Qz18c0 Qz466 Qz461.
Import Qz18ee Qz18f3 Qz18af Qz9fd Qz9f7.
Local Opaque evaluate guest_table guestAst.

Import Qz2d7d Qz18f3 Qz1e76 Qz2d7e.

Import Qz3393 Qz3391 Qz3386 Qz1aae Qz18cf Qzdfe Qz4c6 Qz1da2 Qz6d8 Qz9e0 Qz38f Qze5 Qz4b Qz2d9d Qz18ee Qz1830.
Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.

Import Qz3617 Qz13bb Qz18ca Qz1dc8 Qz1d91 Qz1e44 Qz3619.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower (head after depth entry t:S) (child:word 64) r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->opened_child_layout after child ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->launch_flow r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry /\tx_rows_ready entry tx ->(live t /\tx_rows_ready t tx) /\
(owns (block_key_address bs) 64 ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log entry ->untouched_storage entry tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros D start U Pa Origin Root (Fr & _ & rec0 & Cur & Ahead) At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(witness_flow_return entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry pl D Origin
(reached_trans _ _ _ _ _ _ At Rel) Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(account_witness_registered_owned input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(returning_marked_heap_floor after_block_read entry t (w2n hp) v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 14)after_block_read Check entry t _ Code Run). }
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,entry) Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(witness_word_kept entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qz2f5.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(run_keeps_key _ _ (proj1 Check)(after_block_read,entry) Code (proj2 Check) _ _ Run) Fee St);
apply Names;cbn;tauto. }
destruct(reached_depth_record_order _ depth (proj1 M) To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth entry _ (path_code _ _ (proj1 M) _ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(reached_witness_high_cell input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia) H Cap Spp ltac:(lia) U Pa Cut Bound ltac:(lia) Run). }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) ltac:(lia) BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry a D Origin
(reached_trans _ _ _ _ _ _ At Rel) NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Qz363c.

Module Qz363d.
Import Qz353f Qz35fa Qz35fc Qz360e Qzd57 Qz260 Qz9ec.
Import Qz3606.
Import Qz3618 Qz2ca3 Qz2ca4 Qz2ca8 Qz2cce.
Import Qz2cc1.
Import Qz3614 Qz1915.
Import Qz3615.
Import Qz2f5.
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3389 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz889 Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qzefa Qzd66 Qz1444 Qzc2d.

Import Qz3393 Qz3391 Qz3392 Qz175d Qz18cd Qzdfe Qz2d9d Qz18af Qz9f7 Qze5 Qz4b.
Import Qz1e2a Qz3394 Qz18e6 Qz18c5 Qz31f Qz45f Qz9b7 Qz18e5.
Import Qz339d Qz3617 Qz3619 Qz2c85 Qz1d91 Qz1e44 Qz1eda Qz19b6 Qz1da6 Qz1e35 Qz1d8f Qz6c4 Qz1e41.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex u /\tx_rows_ready u tx).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Theorem authorization_key_write (s t:S):
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around (((Lay & (Sc & Ix) & Tb & Wt) & Seed) & Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
assert(Hi:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(authorization_layout_hole_frame_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(block_key_address bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>lookup_cells_avoid_hole s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt & Ixt).
split;[|exact(tx_rows_ready_hole_below s t bs tx msg fence first owns (block_key_address bs) 64 hp hp RT OwnKb Hi ltac:(lia) Rows0 H Ht (N.le_refl _) Dm Bm (fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(authorization_tables_frame s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(authorization_tables_floor s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a;right;destruct Fr as(Low & High & _);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz7e.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Theorem loop_key_sites lower (origin:S) body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(block_key_address bs)) ->
reached deleg_body origin body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & dst & ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 M0) (eq_refl:keeps_key sk_key after_init_name deleg_body=true)
(reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BsKey KeyLog
_ _ (proj1(proj1(proj1(proj2(proj1 Seed))))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.
End Qz363d.

Module Qz363e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45b Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz31f Qz12c7 Qz352 Qz2b7 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qz18b7 Qz175c Qz18b4 Qze01 Qzd6c Qz1757 Qz18a4 Qz18a9 Qzf0b Qz1e17 Qz1e19 Qz18be Qzd6b Qzd62 Qz1822 Qz1599 Qz67b Qz9e0 Qz9df Qze89 Qzde9 Qz162 Qzdb Qz46 Qz4b Qze7d Qzebc Qz390 Qze7c Qzd8e Qz322 Qz191 Qz38f Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz4b9 Qz1 Qz22 Qz60f Qzdf8 Qz1c8 Qz1e18 ProtectedGlobal Qz2a5.
Import Qz18c6 Qz18c7 Qz1e27 Qzdd2.
Import Qz1e20.
Import Qz1e26 Qz1e29 Qz972 Qz18c5 Qz18d3 Qz1830 Qz436 Qz1502 Qz9b7 Qz1e2a Qz9ec Qz18e6 Qzd8a Qz1e2b Qze9f Qz1e2c Qz18ca Qz6de Qz1a2 Qz4c6 Qz4c9 Qz4c8 Qz5e7 Qz5e8.
Import Qz1e2d Qz1e35 Qz1e40 Qz1da2 Qz1e36 Qz1e38 Qz1e33 Qzeb0 Qz6cc Qz461 Qz1e30 Qz1e2f Qz1e2e Qz1e32 Qz1e39 Qz5e6 Qz18c8 Qzd68.
Import Qze5 Qz1dc8 Qz1d90 Qz1da9 Qz1da6 Qz6c4 Qz6af Qz1853 Qze7a Qz45f Qz152.
Import Qz1e41 Qz1e45 Qz1d91 Qz1dc9.
Import Qz6c6 Qz2b8 Qz2f5.
Import Qz1e44.
Import Qz2ca6 Qz2ca7.
Import Qz18ad.
Import Qz2ca3 Qz2ca4 Qz2ca8 Qz2cac Qz2cb6 Qz2cb7.
Open Scope N_scope.

(* AuthorizationFeeInvocation with the authorization layout extra region generalized to Ex. *)
Lemma authorization_fee_apart_rd frame msg tab pl bo a i:
frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->
wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->
List.In i [64;72;184;192] ->a<>(frame+n2w i)%w.
Proof.
intros (Lo & Hi & Al) Pl Bo Msg Tab At I EQ;apply(f_equal w2n)in EQ.
change(w2n frame+280<=2965299200)in Hi.
assert(Small:i<=192 /\i<>168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];split;lia).
rewrite(frame_slot_offset frame i)in EQ by(change(dimword 64)with 18446744073709551616;lia).
destruct At as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
1:destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
1:destruct Inside;lia.
all:subst a;rewrite frame_slot_offset in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem authorization_fee_invocation_rd {F}{Ex:word 64->N->Prop}(x head t:state 64 F) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab:
let bytes:=w2n packet_end-w2n packet in
let layout:=fun s=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex in
let call:=set_locals ls(dec_clock x)in
let live:=fun u=> (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg) /\
authorization_tables u written second /\forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory u a=memory head a in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->Qz7e.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->layout call /\live call ->layout t /\live t.
Proof.
intros bytes layout call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (Layout & Gr & Pair & Words).
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns call t hp hp _ Layout (proj2 Gr) M Ptr Top A (conj(N.le_refl _)Cap) _ D B Low).
intros k InK;exact(G k(or_intror InK)).
- exact(registered_scan_message_field call t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own Ptr Top A (conj(N.le_refl _)Cap)
(fun k InK=>G k(or_intror InK)) D B (fun a Bound _=>Low a Bound)).
- split;[exact(authorization_tables_frame call t written second hp hp Pair Ptr Top A (conj(N.le_refl _)Cap)D B (fun a _ H=>Low a H)Order)|].
intros a At;rewrite <- (Words a At);apply Word;intros i;exact(authorization_fee_apart_rd _ _ _ _ _ _ _ Fr Pl Bo Msg Tab At).
Qed.
End Qz363e.

Module Qz363f.
Import Qz3606 Qz35fc Qz353f Qz35fa Qzd57 Qz260 Qzd0d.
Import Qz3618 Qz2ca3 Qz2ca4 Qz1eda.
Import Qz363e.
Import Qz3614 Qz1915.
Import Qz3615.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45b Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz31f Qz12c7 Qz352 Qz2b7 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qz18b7 Qz175c Qz18b4 Qze01 Qzd6c Qz1757 Qz18a4 Qz18a9 Qzf0b Qz1e17 Qz1e19 Qz18be Qzd6b Qzd68 Qzd62 Qz1822 Qz1599 Qz67b Qz9e0 Qz9df Qze89 Qzde9 Qz162 Qzdb Qz46 Qz4b Qze7d Qzebc Qz390 Qze7a Qze7c Qzd8e Qzd8a Qz322 Qz191 Qz38f Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz4b9 Qz1 Qz22 Qz60f Qzdf8 Qz1c8 Qz1e18 ProtectedGlobal Qz2f5 Qz2a5.
Import Qz18c6 Qz18c7 Qz1e27 Qzdd2.
Import Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e26 Qz1e29 Qz972 Qz18c5 Qz18d3 Qz1830 Qz436 Qz1502 Qz9b7 Qz1e2a Qz9ec Qz18e6 Qzd8a Qz1e2b Qze9f Qz1e2c Qz18ca Qz6de Qz1a2 Qz4c6 Qz4c9 Qz4c8 Qz5e7 Qz5e8.
Import Qz1e2d Qz1e35 Qz1e40 Qz1da2 Qz1e36 Qz1e38 Qz1e33 Qzeb0 Qz6cc Qz461 Qz1e30 Qz1e2f Qz1e2e Qz1e32 Qz1e39 Qz5e6 Qz18c8 Qzd68.
Import Qze5 Qz1dc8 Qz1d90 Qz1da9 Qz1da6 Qz6c4 Qz6af Qz1853 Qze7a Qz45f Qz152.

Import Qz1e41 Qz1e45 Qz1d91 Qz1dc9.

Import Qz6c6 Qz2b8 Qz2f5.

Import Qz3617 Qz3393 Qz338a Qz3392 Qz2029 Qz464 Qz93.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz93.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.



Lemma cache_loop_fee (x head t:S) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses (Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a) frame addresses Ex in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->Qz7e.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call /\tx_rows_ready call tx ->(live t /\tx_rows_ready t tx) /\
(w2n log+journal_bytes<=w2n tx ->fee_links tx log call ->untouched_storage call tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run ((Inv & Gr & (Cold & Cache) & Fields) & Rows0).
destruct Inv as(Lay & Scan & Tabs & Watch).
assert(Old:forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory call a=memory head a).
{ intros a [L|R];apply Watch;[left;now left|now right]. }
pose proof(authorization_fee_invocation_rd x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r (proj1 M) Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _ & Tx & Fm & Mf & End & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns (proj1(proj1 Gr)) Own Ptr Top
(N.le_refl _) _ _ D B (fun a Fit _=>Low a Fit) LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(tx_rows_ready_low call t tx hp hp Rows0 Ptr Top (N.le_refl _) D B ltac:(lia) Low)].
split.
{ destruct After as(A0 & S0 & T0 & K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA & _)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0 & _ & _ & _ & H0 & _ & _ & B0 & B1 & B2 & B3 & B4 & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A (conj(N.le_refl _)Cap) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B _ Cold Cache).
+ now rewrite Globals.
+ intros;now rewrite Globals.
+ intros;now apply Low.
- refine(transfer_fields_message_write call t bs tx msg fence first addresses hp hp 48 frame owns (proj1(proj1 Gr)) Own
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ _ _ Fields).
+ now rewrite Globals.
+ intros;now apply Low.
+ apply Word;exact(message_outside_fee_words frame Fr).
Qed.
End Qz363f.

Module Qz3640.
Import Qz360a Qz360c Qz1e41 Qz1dc8 Qz1d90 Qz1da9 Qz1da6 Qz6c4 Qz6af Qz1853 Qz45f Qz152 Qz50.
Import Qz1830 Qz436.
Import Qz360b Qz1822 Qzf0b Qz31c Qz60f Qz18be Qz1e2c.
Import Qz1e30 Qz5e6.
Import Qz1e35 Qze89 Qz1e2d Qz33ab Qzdf8.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.
Import Qz339c Qz18c5.
Import Qz339d Qzd6b Qzd62 Qz9ec.
Import Qz3394.
Import Qz339e Qzebb Qz9e0 Qz6de Qz437 Qz1e18 Qz46.
Import Qz12c7.
Import Qz339a Qz4c9 Qz6c3 Qzdcc Qz352 Qz1a2 Qz2f5.
Import Qz31f.
Import Qz3393 Qz18b7 Qz175c Qz18b4 Qz4b5 Qz7e Qz461 Qz4ab Qze7a.
Import Qze8e Qz4c6.
Import Qz339f Qz1915.
Import Qz3391.
Import Qz3388.
Import Qz3390 Qz18f8.

Import Qz322 Qz3238 Qz33a2 Qz13e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qz3 Qz4ab Qz2a5 Qze89 Qz1 Qzebd Qz437 Qzd68 Qzdf8 Qz1757 Qzd8a Qz22 Qz18b4 Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz2ff Qz60f Qz2e4 Qze7a Qze01 Qz390 Qz155e Qz155c Qzd8e Qz7e Qz9ff Qz50 Qz51 Qz33a3 Qz33a7 Qz1a73 Qz1e1e Qz18a4 Qz18a9 Qz1e17 Qz18b7 Qz175c Qz18be Qz1e18 Qz4b9 Qz1a3 Qzf0b Qz1e1c Qz5 Qz1d Qz9df Qz162 Qzde9 Qz1c8 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz338e Qz33a8 Qz3385 Qz329b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition cache_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1d.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_from_cache_loop (after:S) frame:
mapped start ->reached Qz1d.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
cache_authorization_loop after frame ->
initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_loop_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)).
{ unfold gas_cell in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final & Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as <-.
destruct Fg as(_ & _ & _ & _ & Before).
destruct(proj1(proj1(proj1 Live)))as(hp & os & fs & wm & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal (@memory _ _) End:memory y=memory last),(Words a Hit).
apply Before;exact(authorization_words_outside frame msg tab written pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_intror Hit)).
Qed.
End Tail.
End Qz3640.

Module Qz3641.
Import Qz320.
Import Qzd68 Qz1 Qz31f.
Import Qz3639 Qz2500 Qz1dce Qz1c92 Qz1c93 Qz67e Qzf0b.
Import Qz9fd.
Import Qz22 Qz17 Qz461 Qzdf8.
Import Qz4b Qz12c7 Qze5.
Import Qz5 Qz51 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz2f5 Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3 Qz2ff Qz162 Qz45b Qz1ee2 Qz40a Qz436 Qz2b8 Qz1e03 Qz1c93 Qz6c4 Qz45f Qz38f Qz1247.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz5ea Qz5eb Qz12f8 Qz9ae Qz2f4 Qzd2f Qz3617 Qz3393 Qz3386 Qz3385 Qz3391 Qz2d9d Qz12f9 Qz1cba Qz1f40 Qz1e41.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz361a Qz1ee4 Qz1ee5 Qz1ede Qz1dcd Qz1b65 Qzf0b Qz175c Qz19b8 Qz1d91 Qz1e44 Qz18ca Qz46 Qz18be Qz1599 Qz1e35 Qz67b Qzdb Qz1eda Qz19b6 Qzc2d Qz9f7 Qz329b Qz12ff Qzd63.

Import Qz1de6 Qz363a Qz1758 Qz1edf Qz2a0 Qz17c7 Qz1250 Qz361e Qzd6b Qzd62 Qz18c5 Qz973 Qz972.

Import Qz2c7a Qz1deb Qz100d Qz46b Qzfb8 Qz1dec.
Local Definition check_site(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "validate_authorization_checks")
|panLang.Call _ f _=>bool_decide(f=strlit "validate_authorization_checks")
|_=>false end.
Local Example check_parent:collect_sites(immediate_mark check_site)capture_authority=[Seq recovery_warm check_after_warm].
Proof. vm_compute;reflexivity. Qed.

Theorem validate_from_capture {F}(sc u:state 64 F) q args:
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")args ->
args=[auth_arg;Var Local(strlit "rec")] /\
exists p ls rt rv z b loc sh v t,
Qz7e.entry_call sc(strlit "recover_authority")[auth_arg]p ls rt /\
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) /\rv<>ValWord(n2w 0) /\
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach capture_authority sc recovery_warm w /\
Qz7e.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh /\
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) /\u=set_locals(locals w)t.
Proof.
intros Path Here.
assert(Mark:check_site q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(ProofBatch0086.Qz1deb.singleton_parent check_site capture_authority sc q u _ eq_refl check_parent Path Mark)as(w & Prefix & Edge).
inversion Edge;subst;clear Edge;[discriminate Mark|].
destruct Here as[_ <-];split;[reflexivity|].
assert(At:lreach capture_authority sc recovery_warm w)by(eapply lrs;[exact Prefix|apply l_seql]).
destruct(capture_warm_origin sc w recovery_warm [Var Local(strlit "rec")] At (conj eq_refl eq_refl))
as(ls & p & rt & rv & z & E & Run & W & _ & Nz).
match goal with H:evaluate(recovery_warm,_)=(None,_)|-_=>
destruct(call_none _ _ _ _ H)as(b & loc & sh & v & t & En & Eval & EndRun)end.
subst w.
exists p,ls,rt,rv,z,b,loc,sh,v,t;exact(conj E(conj Run(conj Nz(conj At(conj En(conj Eval EndRun)))))).
Qed.
End Qz3641.

Module Qz3642.
Import panProps.
Import Qz464 Qz52.
Import Qz1dc8 Qz1758 Qz100d Qzdf8 Qz195d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18e7 Qz18a4 Qzf0b Qz18ea Qz18ec Qz18ac Qz67e Qzd6b Qzd68 Qzd62 Qz2ff Qz17 Qz972 Qz973 Qzd0f Qzc30 Qz6b0 Qz6b5 Qz889 Qz7e Qz19d Qz1a3 Qz31f Qz46 Qz1 Qz5 Qz3 Qz162 Qz67b Qz183 Qz51 Qz945 Qz1a2 Qz482 Qz12c7.
Import Qz18c8 Qz18c5 Qz654 Qz320 Qz2f4 Qz6b8.
Import Qz18ed Qz2c89 Qz18d4.
Import Qz466.
Import Qz4b3.
Open Scope N_scope.

Import Qz2c8a Qz145f Qz4c1 Qz1250 Qz1247 Qz3619 Qz2c78 Qz4c6.
Local Opaque evaluate guest_table guestAst.

Import Qz3637 Qz1250 Qz101c Qz1e41 Qz2c98 Qz18bb Qz461.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")authorizations_loop=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")authorizations_loop=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.

Lemma body_query_argument {F}(head u:state 64 F)q f xs b ls rt key:
(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->
mapped u ->lreach authorizations_loop head q u ->calls_here q f xs ->
Qz7e.entry_call u f xs b ls rt ->has_word u(strlit "authority")key ->
has_word(set_locals ls(dec_clock u))(loop_key_name f)key.
Proof.
intros Which Mu Path Here Enter Auth.
pose proof(allcalls_reach f _ _ _ _ xs Path Here)as InA.
destruct loop_authority_arguments as(A1 & A2);destruct getter_lookups as(L1 & L2).
unfold has_word in Auth.
destruct Which as[->| ->].
+ rewrite A1 in InA;destruct InA as[<-|[]].
destruct(checked_scalar_call_argument u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
+ rewrite A2 in InA;destruct InA as[<-|[]].
destruct(checked_scalar_call_argument u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
Qed.

Import Qz2c7b Qz2c7a Qz1e6b Qz1de6 Qz3641 Qz1dce Qz51 Qz2c78 Qz45f Qz45b Qz1de5 Qz9ff Qz195d Qz3c Qz1250.
Theorem capture_leaf_calls {F}(head s t:state 64 F) o lower(P:state 64 F->Prop):
mapped s ->lreach authorizations_loop head capture_authority s ->
evaluate(capture_authority,s)=(o,t) ->launch_flow o ->lower<=clock t ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q f xs u b ls rt o t,(f=strlit "recover_authority" \/f=strlit "validate_authorization_checks") ->lreach authorizations_loop head q u ->lreach capture_authority s q u ->
calls_here q f xs ->Qz7e.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->P call ->P t) ->
(forall ls1 body1 rt1 rv z b ls rt o' t',
Qz7e.entry_call s(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals s)z) in
(exists q,lreach capture_authority s q u) ->Qz7e.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->P s ->P(set_locals ls(dec_clock u)) ->P t') ->
P s ->P t.
Proof.
intros M Lc Run Flow Time Same Writer WarmStep Ps.
refine(mapped_lexical_check capture_authority s P pure_statement selector_writer M Same _ _ capture_selector_quote o t Ps Run Flow).
- intros q Pure x o0 z Path Live E Good;pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z Mx(arithmetic_read_only_sound no_reads no_reads_sound q Pure x z o0(proj1 Mx)E)D B Live).
- intros q f xs Write Here x body ls rt o0 z Path Live En E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
assert(Pc:P(set_locals ls(dec_clock x)))by exact(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Live).
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Path)Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite Run,E in Later;cbn[snd]in Later.
pose proof(join_lexical_paths _ _ _ _ _ _ Lc Path)as Lq.
destruct(selector_writer_cases f Write)as[-> |[-> | ->]].
+ exact(Writer q(strlit "recover_authority") xs x body ls rt o0 z (or_introl eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
+ destruct(capture_warm_origin s x q xs Path Here)as(ls1 & body1 & rt1 & rv & z1 & Enr & Er & -> & -> & Nz).
exact(WarmStep ls1 body1 rt1 rv z1 body ls rt o0 z Enr Er Nz(ex_intro _ q Path)En E Good Ps Pc).
+ exact(Writer q(strlit "validate_authorization_checks") xs x body ls rt o0 z (or_intror eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
Qed.

Theorem validation_entry {F}(sc u:state 64 F) q args fn ll shape (owns:word 64->N->Prop) (P:word 64->state 64 F->Prop):
mapped u ->lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")args ->
Qz7e.entry_call u(strlit "validate_authorization_checks")args fn ll shape ->
(forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P key x ->P key y) ->
(forall p ls rt rv z b loc sh v t,
Qz7e.entry_call sc(strlit "recover_authority")[auth_arg]p ls rt ->
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach capture_authority sc recovery_warm w ->
Qz7e.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh ->
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) ->
exists key,rv=ValWord key /\P key t /\
owned_query 20(with_authority owns key)key) ->
let entry:=set_locals ll(dec_clock u) in
exists key,has_word u(strlit "rec")key /\has_word entry (strlit "authority")key /\
P key entry /\owned_query 20(with_authority owns key)key.
Proof.
intros Mu Path Here Enter Same Warm entry.
destruct(validate_from_capture sc u q args Path Here)as(-> & p & ls & rt & rv & z & b & loc & sh & v & t & Enr & Er & Nz & At & En & Run & EndRun).
destruct(Warm p ls rt rv z b loc sh v t Enr Er Nz At En Run)as(key & Erv & Pt & Q).
assert(Fv:FLOOKUP guest_table(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(function_body guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument u _ _ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mu)Enter Fv eq_refl eq_refl)as(arg & _ & A & K).
assert(Rec:has_word u(strlit "rec")key).
{ unfold has_word;rewrite EndRun;cbn[set_locals set_var locals];now rewrite FLOOKUP_UPDATE,Erv. }
cbn[eval lookup_kvar]in A;unfold has_word in Rec;rewrite Rec in A;injection A as <-.
subst u;exists key;exact(conj Rec(conj K(conj(Same key t entry Mu eq_refl eq_refl eq_refl Pt)Q))).
Qed.
End Qz3642.

Module Qz3643.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1017 Qz126e Qz1247 Qz93e Qz100e Qz100d Qz101c Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dc8 Qz191 Qz10c6 Qz1de4 Qz1a2 Qz31f Qz195d.

Import Qz1de5 Qz3c Qz1b Qz1853 Qz486 Qz30c Qz16db Qz3 Qz17 Qz2ff Qz5 Qz46 Qz50 Qz1c92 Qz1c93 Qz66d Qz67b.
Import SourceSemantics Parameters.

Import Qz1de6 Qz51 Qz461 Qz9ff Qz1250 Qzdb Qz31f.
Open Scope N_scope.

(* The assignment and local scope exits after an accepted check do not
   touch any data used by the caller's table reservation. *)
Theorem selected_validation {F}(s t:state 64 F)key0:
mapped s ->has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,t) ->
has_word t(strlit "authority")key0 ->key0<>n2w 0 ->
lreach selection_test s capture_authority s /\
exists check fn ll shape ok y,
lreach capture_authority s check_after_warm check /\
Qz7e.entry_call check(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]fn ll shape /\
has_word check(strlit "rec")key0 /\
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) /\
memory_globals t=memory_globals y /\memaddrs t=memaddrs y /\be t=be y /\clock t<=clock y.
Proof.
intros Ms Zero Run Chosen Nz.
destruct selection_ast as(A & B & C & Dd & E & G).
assert(Diff:s<>t)by(intros <-;unfold has_word in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(changed_guard _ _ _ _ Run Diff)as(Edge1 & Next).
rewrite B in Next;destruct(changed_guard _ _ _ _ Next Diff)as(Edge2 & Capture).
assert(Path:lreach selection_test s capture_authority s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(normal_bind_clock _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(normal_bind _ _ _ _ _ _ _ Capture)as(vs & body & ls & rt & val & z & endst & Args & Look & Recover & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(recovery_body,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:Qz7e.entry_call s(strlit "recover_authority")[auth_arg]recovery_body ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in *.
pose proof Tail as Tail0.
unfold has_word in Chosen;rewrite leave_local_other in Chosen by discriminate.
assert(MidZero:has_word mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros <-;unfold has_word in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(changed_guard _ _ _ _ Tail Diff2)as(Edge3 & Sequence).
destruct(sequence_normal_parts _ _ _ _ Sequence)as(check & Warm & Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(keeps_local_sound kk (recovery_warm,mid) eq_refl _ _ Warm (or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(normal_bind_clock _ _ _ _ _ check _ Checked)as Tick2.
destruct(normal_bind _ _ _ _ _ _ _ Checked)as(vv & fn & ll & shape & ok & y & fin & Args2 & Look2 & RunV & Accept & ->).
rewrite leave_local_other in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in *.
assert(ZeroLast:has_word last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros <-;unfold has_word in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(changed_guard _ _ _ _ Accept Diff3)as(_ & Assign).
pose proof Assign as Assign0.
destruct(local_assignment _ _ _ _ Assign)as(w & Read & Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as <-;injection Chosen as ->.
split;[exact Path|].
exists check,fn,ll,shape,ok,y.
assert(At:lreach capture_authority s recovered_test mid).
{ eapply lrs;[apply lr0|rewrite C;exact(l_cont _ _ _ _ _ s _ _ _ _ _ Enr Recover eq_refl eq_refl)]. }
split.
- rewrite Dd in At;eapply lrs;[eapply lrs;[exact At|exact Edge3]|apply l_seqr;exact Warm].
- split;[exists vv;auto|].
split;[unfold has_word;rewrite Keep;exact Rec|].
split;[exact RunV|].
pose proof(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ At))as Mm.
pose proof(mapped_preserved _ _ _ _ Warm Mm)as Mc.
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ RunV Mc).
assert(Ml:mapped last)by exact My.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm & _ & Bfm & _).
pose proof(evaluate_clock _ _ _ _ Assign0)as Time.
exact(conj Df(conj Dfm(conj Bfm Time))).
Qed.
End Qz3643.

Module Qz3644.
Import Qz3643 Qz1dce.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1017 Qz126e Qz1247 Qz93e Qz100e Qz100d Qz101c Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dc8 Qz191 Qz10c6 Qz1de4 Qz1a2 Qz31f Qz195d.

Import Qz1de5 Qz3c Qz1b Qz1853 Qz486 Qz30c Qz16db Qz3 Qz17 Qz2ff Qz5 Qz46 Qz50 Qz1c92 Qz1c93 Qz66d Qz67b.
Import SourceSemantics Parameters.

Import Qz1de6 Qz51 Qz461 Qz9ff Qz1250 Qzdb Qz31f.
Open Scope N_scope.


Import Qz2c91 Qz2c8f Qz2c90 Qz45f Qz16b0 Qzf0b Qz18bb Qz67e.
Lemma guard_or_same {F} g body(s t:state 64 F)o:
evaluate(If g body Skip,s)=(o,t) ->
s=t \/lchild(If g body Skip)s body s /\evaluate(body,s)=(o,t).
Proof.
intros Run;destruct(if_cases _ _ _ _ _ _ Run)as[(w & V & E)|(_ & ->)];[|now left].
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- right;exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as _ Eq;exact(or_introl Eq).
Qed.

(* Restrict the larger reservation to the selected body. Failed checks,
   skipped guards and exceptional exits need only the ordinary invariant. *)
Theorem run_reserved_selection {F}(head last:state 64 F)r(P:state 64 F->Prop)lower
(owns:word 64->N->Prop)(Ext:word 64->state 64 F->Prop):
mapped head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall s o t,lreach authorizations_loop head capture_authority s ->
evaluate(capture_authority,s)=(o,t) ->launch_flow o ->lower<=clock t ->P s ->P t) ->
(forall s check fn ll shape ok y key,
lreach authorizations_loop head capture_authority s ->P s ->
lreach capture_authority s check_after_warm check ->
Qz7e.entry_call check(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]fn ll shape ->
has_word check(strlit "rec")key ->key<>n2w 0 ->
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) ->lower<=clock y ->
Ext key y /\owned_query 20(with_authority owns key)key) ->
(forall key s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->mapped s ->Ext key s ->Ext key t) ->
(forall m key o y,lreach authorizations_loop head valid_authority_body m ->
has_word m(strlit "authority")key ->key<>n2w 0 ->
Ext key m ->owned_query 20(with_authority owns key)key ->
evaluate(valid_authority_body,m)=(o,y) ->launch_flow o ->lower<=clock y ->P m ->P y) ->
P head ->P last.
Proof.
intros Mh Run Flow Cut Same Capture Post Carry Body Init.
refine(run_authorization_site head last r P lower Mh Run Flow Cut Same _ Init).
intros s o t Lex Site Out Time Ps.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex))as Ms.
destruct selection_shapes as(_ & _ & _ & _ & Shape & _).
pose proof Lex as L;rewrite Shape in L.
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Test.
assert(Keep:forall m z,evaluate(selection_test,s)=(z,m) ->launch_flow z ->lower<=clock m ->P m).
{ intros m z E Fin T;destruct selection_ast as(A & B & _).
rewrite A in E,Test;destruct(guard_or_same _ _ _ _ _ E)as[<-|(Edge & E1)];[exact Ps|].
pose proof(lrs _ _ _ _ _ _ Test Edge)as Next.
rewrite B in E1,Next;destruct(guard_or_same _ _ _ _ _ E1)as[<-|(Edge2 & E2)];[exact Ps|].
exact(Capture s z m (lrs _ _ _ _ _ _ Next Edge2)E2 Fin T Ps). }
refine(selection_site_step s t o P lower Ms Same _ _ _ Site Out Time Ps).
- intros z m E Fin T _;exact(Keep m _ E Fin T).
- intros m E T _;exact(Keep m None E Logic.I T).
- intros m key z y Sel K Nz Pm Ev Fin Lo.
pose proof(evaluate_clock _ _ _ _ Ev)as Cm;change(clock y<=clock m)in Cm.
pose proof(selection_site_zero head s(proj1 Mh)Lex)as Zero.
destruct(selected_validation s m key Ms Zero Sel K Nz)
as(At & check & fn & ll & shape & ok & v & Path & En & Rec & Eval & Eq & Dom & Byte & TimeV).
destruct(Post s check fn ll shape ok v key(join_lexical_paths _ _ _ _ _ _ Test At)Ps Path En Rec Nz Eval ltac:(lia))as(Hv & Q).
pose proof(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ At Path)))as Mc.
pose proof(Carry key v m Eq Dom Byte(mapped_preserved _ _ _ _ Eval Mc)Hv)as Hm.
assert(Guard:eval m valid_authority_guard=Some(ValWord(n2w 1))).
{ rewrite(authority_guard_value m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
exact(Body m key z y (lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard))K Nz Hm Q Ev Fin Lo Pm).
Qed.
End Qz3644.

Module Qz3645.
Import Qz3619 Qz35fc Qz360e Qz260.
Import Qz3618 Qz2ca3 Qz2ca4 Qz1eda.
Import Qz3616.
Import Qzdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.


Import Qz6c4 Qz1dc8.

Import SourceSemantics Parameters.
Import Qz1d91 Qz1dc9 Qz1dca Qz1dc7 Qz175c Qz18b7 Qz18b4 Qz1853 Qz1d90 Qz6af Qz46 Qz162 Qz4b Qzdf8.

Import Qz195d Qz100d Qz1e44 Qz1d8f.

Import Qz1e45 Qz3393 Qz3392 Qz338a Qze5 Qz4ab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3615 Qz1de5 Qz2c93 Qz2c78 Qz1de6 Qz101c Qz18bb.
Local Example accepted_calls:
allcalls(strlit "recover_authority")valid_authority_body=[] /\
allcalls(strlit "validate_authorization_checks")valid_authority_body=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run (m last:S) r:
mapped start ->reached Qz1d.entry_call start authorizations_loop head ->
lreach authorizations_loop head valid_authority_body m ->
evaluate(valid_authority_body,m)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall q f xs u b ls rt o t,writer_nowarm f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach valid_authority_body m q u ->
calls_here q f xs ->Qz7e.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->live call ->live t /\(Track call ->Track t)) ->
live m ->live last /\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x /\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B ((Ls & Rs) & J0);split.
2:{ intros First;destruct(J0 First)as(A & C & L & Fee & St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Ls)))) owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(loop_rows_same s t tx Rs (f_equal fst Eq)(f_equal snd Eq) D B)). }
assert(Step:forall q f xs u b ls rt o t,writer_nowarm f=true ->
lreach valid_authority_body m q u ->
calls_here q f xs ->Qz7e.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut (Old & J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post & J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,alloc_code_mark q=true ->lreach valid_authority_body m q s ->evaluate(q,s)=(o,t) ->
launch_flow o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut ((((Layout & Tables & Pair & Words) & _ & (Cold & Cache) & Fields) & Rows0) & J0);pose proof(lreach_reached _ _ _ _ Lex)as Visit.
pose proof(publisher_identified start s q (proj1 M)(reached_trans _ _ _ _ _ _ Global (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(registered_publisher_prefix s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp & mid & fin & H & Site & Dst & Pub & End & Live & Top & Size & Cells & Names).
pose proof(lreach_reached _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(authorization_tables_floor s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout (proj2 Tables) Ms H Top (aligned_heap_next _ _) ltac:(lia) _ D (reached_byte_order _ _ _ _ PubReached) _).
+ intros k [<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+ intros c Fit;apply Cells;now left.
- apply(authorization_tables_frame s mid written second hp _ Pair H Top (aligned_heap_next _ _) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite <- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables)) owned H Top ltac:(lia) (Names (strlit "bs") ltac:(discriminate)) (Names (strlit "ts") ltac:(discriminate))
D (reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a (or_introl Bound)) L0
(Names journal_key ltac:(discriminate)) Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Lim & _).
pose proof(warm_heap_unique s h0 hp H0 H)as Eq0;subst h0.
refine(tx_rows_ready_low s mid tx hp _ Rows0 H Top ltac:(lia) D (reached_byte_order _ _ _ _ PubReached) ltac:(lia) _).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top (aligned_heap_next _ _) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Names (strlit "ws") ltac:(discriminate)) _
D (reached_byte_order _ _ _ _ PubReached) _ Cold Cache).
+ intros k [->| ->];apply Names;discriminate.
+ intros a Low _;apply Cells;now left.
- refine(transfer_fields_message_write s mid bs tx msg fence first addresses hp _ 48 ev owns (proj1(proj1 Tables)) owned
H Top ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached)
(Names (strlit "ts") ltac:(discriminate)) _ _ Fields).
+ intros a Low _;apply Cells;now left.
+ unfold gas_cell;apply Cells;right.
destruct rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz & Cap);change(w2n(heap_next hp(n2w 24))<=scratchStart)in Cap.
rewrite frame_slot_offset by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach valid_authority_body m publish_code mid)by(exact(join_lexical_paths _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(mapped_lexical_check publish_code mid Joint (fun _=>false) outside_capture Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(join_lexical_paths _ _ _ _ _ _ At V)as Caller.
pose proof(lreach_reached _ _ _ _ Caller)as VC.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(outside_capture_cases f Write)as(W & Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x (set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC) eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t (mapped_preserved _ _ _ _ Pub Mm) (f_equal (@memory_globals _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End)Fin). }
exact(run_valid_body_writers m last r Joint lower Mbody E Flow Time Same Buffer Step (conj Init(fun J=>J))).
Qed.
End Accepted.
End Qz3645.

Module Qz3646.
Import Qzd57.
Import Qz360d Qz361b Qz360e Qz35fd.
Import Qzdf9.
Import Qz3621 Qz3395.
Import Qz3611 Qz3618 Qz362f Qz2ca3.
Import Qz3632 Qz18f8.
Import Qz945.
Import Qz3634 Qz2c99 Qz2c8a.
Import Qz3614 Qz1915.
Import Qz3612 Qz3636 Qz437.
Import Qz3638 Qz2c9e.
Import Qz3615 Qz3637 Qz1247 Qz18bb.
Import Qz2c78 Qz1de6 Qz363b.
Import Qz3620 Qz2f5 Qz99a.
Import Qz363c Qz18c5.
Import Qz3619 Qz363d Qz6b7 Qz1e2a Qzd6b Qzd62.
Import Qzd2f.
Import Qz3639.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45b Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz31f Qz12c7 Qz352 Qz2b7 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qz18b7 Qz175c Qz18b4 Qze01 Qzd6c Qz1757 Qz18a4 Qz18a9 Qzf0b Qz1e17 Qz1e19 Qz18be Qzd6b Qzd68 Qzd62 Qz1822 Qz1599 Qz67b Qz9e0 Qz9df Qze89 Qzde9 Qz162 Qzdb Qz46 Qz4b Qze7d Qzebc Qz390 Qze7a Qze7c Qzd8e Qzd8a Qz322 Qz191 Qz38f Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz4b9 Qz1 Qz22 Qz60f Qzdf8 Qz1c8 Qz1e18 ProtectedGlobal Qz2f5 Qz2a5.
Import Qz18c6 Qz18c7 Qz1e27 Qzdd2.
Import Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e26 Qz1e29 Qz18d3 Qz1502 Qz9b7 Qz18e6 Qzd8a Qz1e2b Qze9f Qz18ca Qz4c8 Qz5e7 Qz5e8.
Import Qz1e40 Qz1da2 Qz1e36 Qz1e38 Qz1e33 Qzeb0 Qz6cc Qz1e2f Qz1e2e Qz1e32 Qz18c8 Qzd68.
Import Qze5.

Import Qz1e45 Qz1d91 Qz1dc9.
Import Qz6c6.
Import Qz1e6c Qz1dd0 Qz1dd1 Qz9fd Qz67b Qz1c93 Qz1e42 Qz100d Qz1e44 Qz1e43 Qz19b8 Qz1967.
Import Qz363f Qz3617 Qz3640.
Import Qz360a Qz360c Qz1e41 Qz1dc8 Qz1d90 Qz1da9 Qz1da6 Qz6c4 Qz6af Qz1853 Qz45f Qz152 Qz50.
Import Qz1830 Qz436.
Import Qz360b Qz1822 Qzf0b Qz31c Qz60f Qz18be Qz1e2c.
Import Qz1e30 Qz5e6.
Import Qz1e35 Qze89 Qz1e2d Qz33ab Qzdf8.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.
Import Qz339c Qz18c5.
Import Qz339d Qzd6b Qzd62 Qz9ec.
Import Qz3394.
Import Qz339e Qzebb Qz9e0 Qz6de Qz437 Qz1e18 Qz46.
Import Qz12c7.
Import Qz339a Qz4c9 Qz6c3 Qzdcc Qz352 Qz1a2 Qz2f5.
Import Qz31f.
Import Qz3393 Qz18b7 Qz175c Qz18b4 Qz4b5 Qz7e Qz461 Qz4ab Qze7a.
Import Qze8e Qz4c6.
Import Qz339f Qz1915.
Import Qz3391.
Import Qz3388.
Import Qz3390 Qz18f8.

Import Qz322 Qz3238 Qz33a2 Qz13e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qz3 Qz4ab Qz2a5 Qze89 Qz1 Qzebd Qz437 Qzd68 Qzdf8 Qz1757 Qzd8a Qz22 Qz18b4 Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz2ff Qz60f Qz2e4 Qze7a Qze01 Qz390 Qz155e Qz155c Qzd8e Qz7e Qz9ff Qz50 Qz51 Qz33a3 Qz33a7 Qz1a73 Qz1e1e Qz18a4 Qz18a9 Qz1e17 Qz18b7 Qz175c Qz18be Qz1e18 Qz4b9 Qz1a3 Qzf0b Qz1e1c Qz5 Qz1d Qz9df Qz162 Qzde9 Qz1c8 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz338e Qz33a8 Qz3385 Qz329b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Import Qz3641 Qz1758 Qz1dce Qz67e Qz1250 Qz2c7a Qz1dec Qz175c.
Import Qz3642 Qz3644 Qz3645 Qz1de5 Qz2c98 Qz101c Qz100d Qz1d91 Qz1dc8 Qz195d.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1d.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k (after:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped start ->reached Qz1d.entry_call start process_child_tail after ->
opened_child_layout after frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached process_child_tail after p x ->creation_journal_names x log) ->
tx_rows_ready after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same (depth & ToDepth & EqDepth & ToCall) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite (proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite (Qzdf8.reached_byte_order _ _ _ _ Global),(Qzdf8.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(registered_scan_same_data after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same) Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(authorization_catalog_at_loop_head call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg (proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(authorization_layout_initial written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(authorization_tables_initial head written second upper Base Order St New)(proj1 New) Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n heap_limit<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(authorization_words_outside frame msg tab hp pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet process_child_tail after D Origin (reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:gas_cell head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:gas_cell head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:gas_cell head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\tx_rows_ready x tx).
set(Extra:=fun (key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) x /\tx_rows_ready x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first (with_authority owns key) L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own) Eq Dm Bm Fee Store0). }
split;[|exact(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) (or_introl Own) Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach authorizations_loop head capture_authority sc ->
Qz7e.entry_call sc(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z) in
(exists q,lreach capture_authority sc q u) ->Qz7e.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\owned_query 20(with_authority owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u (q & Path) En Run Fin live (Old & J0).
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Path))as Ru.
assert(Cur:active_child u frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep (reached_trans _ _ _ _ _ _ Global Rc) Enr Er Nz Rec Prefix ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old)))) Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(loop_head_tx_rows after call head tx hp Rows0 Same Dom Byte ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) ltac:(lia) Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj (proj1 DataHead)(conj(authorization_tables_initial head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y ((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:runtime_tables_owning y bs tx msg fence first owns).
{ exact(runtime_table_restriction y bs tx msg fence first (with_authority owns key) owns (fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns (Extra key) y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) y owns Result Small)). }
assert(Sites:forall selected b entry (R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached deleg_body call b entry ->mapped entry ->
(forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected) b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns (Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia) ltac:(lia) PlBs BoTx KeyBo BeforeTab ltac:(lia) _).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 Mcall)
(eq_refl:keeps_key sk_key after_init_name deleg_body=true) Inside));exact Key. }
assert(Child:active_child x frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning sub bs tx msg fence first Kx /\owned_query 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _ (dispatch_set_call ?field) _ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns (Extra selected) D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW)) RunW FlowW TimeW (Inc _ _ Prefix)
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia) Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT (NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=with_authority owns selected in writer_nowarm f=true ->List.In f loop_readers ->
lreach authorizations_loop head q u ->calls_here q f xs ->Qz7e.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(b,entry)=(o,y) ->finish_or_error o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,has_word entry(loop_key_name f)key /\owned_query 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key).
{ intros field x Vis Ne.
rewrite(Qz1247.entry_body _ _ _ _ _ _ (proj1 Mu) Enter)in Vis.
destruct(authorization_mark_key entry x f field Write Read (proj1 Mu) Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(reached_trans _ _ _ _ _ _ Global At) Rec (Inc _ _ Own) Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach authorizations_loop head capture_authority sc ->P sc ->
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")xs ->
Qz7e.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->finish_or_error o ->lower<=clock y ->
exists key,has_word u(strlit "rec")key /\Ext key y /\owned_query 20(with_authority owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lq))as Mu.
destruct(validation_entry sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh (Some(panSem.Return v)) t Lex Enr Er Nz
(ex_intro _ recovery_warm Path0) En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q (strlit "validate_authorization_checks") xs u b ls rt o y key
ltac:(vm_compute;reflexivity) ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time (or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(run_reserved_selection head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(capture_leaf_calls head sc y o lower P (path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex)) Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Rec Prefix
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region) Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc check_after_warm check [auth_arg;Var Local(strlit "rec")] fn ll shape (Some(panSem.Return ok)) y
Lex Old Path (conj eq_refl eq_refl) En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold has_word in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=with_authority owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns (Extra key)
(Inc _ _ Own) Order Rec Outside m y o M (reached_trans _ _ _ _ _ _ Global Site) Lex Eval Flow Cut _ (proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Local))as G.
assert(CurEv:active_child u frame)by(unfold active_child;rewrite G;exact Active).
destruct(fee_entry f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns (Extra key)
Mu CurEv Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Inc _ _ Own) Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity) Lq Here Enter Run Fin Time (or_introl eq_refl) Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(body_query_argument head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time (or_intror(ex_intro _ key(conj Arg Q))) Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(writer_nowarm_cases f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall (R0:word 64->N->Prop) p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns (Extra key) in
live x ->tx_rows_ready x tx ->(live y0 /\tx_rows_ready y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns (Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(reached_trans _ _ _ _ _ _ Global VisX) Rec (Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(getter_mark_key _ x x0 field key (or_intror(or_introl eq_refl)) (proj1 Mx) Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab (Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa (reached_trans _ _ _ _ _ _ Global VisX) ClockX
(JournalAt _ x (reached_trans _ _ _ _ _ _ ToDepth (reached_trans _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0 (fun a len O=>Inc0 _ _ (Sub a len O)) Room Rec Geo PlBs BeforeTab ltac:(lia) ltac:(lia) Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qz437.declaration_base _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns (Extra key) tab key q xs b ls rt out
M Base0 Global (reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex)) Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _ (Sub a len O)) Geo ltac:(lia) Order Sp PlBs BeforeTab ltac:(lia) Link
(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX))) RunStep (proj1 Prior)(proj2 Prior)). }
pose proof(valid_body_mutation_addr m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qz1247.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=function_body guestFn_increment_nonce)in Id;subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(quiet_call_finishes_as_return u z (strlit "increment_nonce") xs _ ls rt out (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra key) entry z v Mu Order Outside Rec (Inc _ _ Own) Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(reached_return_time _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv (fun _ _ H0=>H0) _ VisX (Bind key Addr) Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) Fg
ltac:(lia) Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qz437.declaration_base _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0 (reached_trans _ _ _ _ _ _ Global Site) Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia) Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New (DataH & Rest) Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Qz3646.

Module Qz3647.
Import Qz18a0 Qz337e.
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
Import Qz66d Qzdb Qzd8a Qz2c4 Qz67e Qz3032 Qz3031 Qz3033 Qz2d9a Qz463 Qz5 Qz67b Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz337f.
Lemma ordinary_target_seed {F}(s:state 64 F) bs msg (owns:word 64->N->Prop):
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(exists key,gas_cell s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\owned_query 20 owns key)) ->
w2n msg+40<=scratchStart ->
owns (n2w 88:word 64)(w2n bs+80-88) ->
receipt_root_query s msg owns /\
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) /\
balance_target_owned owns s.
Proof.
intros Ptr [(key & Low & High & Name)|(key & Name & A & Beyond & Query)] Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intro Root;exact(target_stack_seed (initial_frames s) bs msg Root Ptr (ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:owned_query 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a (j & J & ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold contained_word;rewrite(query_cell_address key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intros(e & r & E & R & Tag) ev rec tail (X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root (initial_frames s) e r Tag))as Eq.
injection Eq as ->.
apply target_frames_cons;split.
+ left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+ intros [|i pre] p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import Qz33ab.
Import Qzd68 Qzd6b.
Import Qz33ac Qz3313 Qz2f8b.
Import Qz3274.
Import Qz3273.
Import Qz326a.
Import Qz3277.
Import Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1f46 Qz2094 Qz2095 Qz1f55 Qzd62 Qzf0a Qz454 Qz455 Qz1 Qz18f8 Qz44c Qz436 Qz1bf Qz1c5 Qz1c6 Qzd8a Qz190c Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz1911 Qz1fed Qz1ecd Qz1b2a Qz7e Qz51 Qz3041 Qz30e6 Qz30e4 Qz3024 Qz2e8f Qz30e0 Qz30e8 Qz2e8e Qz2e97 Qz3021 Qz30c3 Qz316a Qz3170 Qz316f Qz3031 Qz3033 Qz2d9a Qz18a4 Qz1e18 Qz463 Qzf0b Qz5 Qzd2f Qz1d Qz2cd Qz9ec Qz189c.
Import Qz3218 Qz3001 Qz31ef.
Import Qz206f Qz3237.
Import Qz3238 Qz30f2 Qz30e7.
Import Qz3278 Qz325e Qz3275 Qz4b Qz22 Qz209c Qz2097 Qz20fe Qzf43 Qz2ff.
Import Qz3 Qzd6c Qz32e7 Qz32e8 Qz32e9 Qz32eb Qz32ec Qz32ee Qz32f3 Qz3310 Qzd57.
Import Qz3311 Qz3312 Qz13c1.
Import Qz2e8d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3484 Qz3427 Qz3388 Qz3313.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3485 Qz3424 Qz3420 Qz3421 Qz30d3 Qz1830.
Import Qz342e Qz30fc Qz19a2 Qz14e7 Qz9fd Qz3385 Qz2b72 Qz342b Qz3482 Qz199e Qz199a Qz30fd.
Import Qz350a Qz3263 Qz32a6 Qz2b8a Qz3477.
Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Definition ordinary_reservation_inputs (start s:S) :=
history_read_limit s dir (w2n tx) /\message_warm_order s msg /\
caller_table_links (initial_frames s) /\cache_read_layout s dir /\
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg /\child_message_links s ev msg /\cell_nat s ev 16=0) /\
driver_target s bs tx msg fence first /\
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s) /\
ordinary_range_roots start (lower+1) /\ordinary_range_debits start (lower+1).

Theorem reserved_active_heads input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_reservation_inputs start s ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) /\
GW start wide s /\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit & Warm & Links & Cache & Fields & Dest & Entry & Roots & Due).
destruct(history_reservation_seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(proj1 Live) Limit Warm (proj2(proj2(proj2(proj2 Bounds)))))as(hp & parts & records & zones & index & Hptr & Max & Frozen & Group & Span).
set(base:=fun b len=>owns b len \/ (directory_read_piece s hp dir parts records zones b len \/instance_segments index b len)).
destruct(reserve_driver_target s bs tx msg fence first base Group Dest)as(wide & Wide & Incl & TargetSeed).
assert(Cover:covered_reads dir (w2n arr+128) (w2n tx) wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len (or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h & _ & _ & _ & _ & _ & Hi & BT & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bds).
change(w2n heap_limit)with scratchStart in Hi.
assert(Area:wide (n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide (fun e E=>proj1(Fields e E)) TargetSeed ltac:(lia) Area)
as(QueryW & Initial & Target).
assert(Stack:driver_stack_placed (initial_frames s)).
{ destruct(proj1(proj1 Entry))as(ev & rec & tail & root & stack & (Start & _ & e & r & Act & C & Fr & Lo & Hi0 & _) & _).
pose proof Start as(A' & C' & _).
unfold active_child in Act,A';rewrite Act in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=selected_cache_reads s (w2n tx) wide).
pose proof(select_cache_reads s dir (w2n arr+128) (w2n tx) wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len (proj1 Z))as(Lp & Sz & _).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj (fun b len Own=>Incl b len (or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL & LB & BA & AT & AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:unpaired_releases_from Qz1d.entry_call start cut)
by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:saved_pair_words Qz1d.entry_call start cut)
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(ordinary_live_entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp (fun high Le0=>Seeds high ltac:(lia)) (proj1 M) At Digit Sponge Low ltac:(lia) ltac:(lia)
(fun b len R=>Base b len(or_introl R)) Bound Bounds Journal Wide QueryW Initial
(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E))) Map
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room Target Entry (Fuel _) Nib Out Base
(conj(conj(proj1 W)(caller_table_links_frame (initial_frames s) s eq_refl Links))
(registered_stack_frame (initial_frames s) s eq_refl Stack)) Selected
(selected_cache_clear s (w2n tx) wide) (fun b len R=>proj1 R) Sizes
x (history_linked _ _ _ H) O ltac:(unfold cut;lia) _).
Qed.

Theorem ordinary_reserved_return input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~settled_root_entry s ->~matched_empty_root s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~settled_root_entry s /\~matched_empty_root s))as[(A & B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _ (Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut (Init A B))
as(wide & _ & Base & W & Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.
End Qz3647.

Module Qz3648.
Import Qz2d73.
Import Qzd2f Qz1bd5 Qz1915.
Import Qz2d71 Qzdc9.
Import Qzf0b Qz67e.
Import Qz2d7e Qz2d89 Qz2d80 Qz50 Qz18f8 Qz1e72 Qzd57 Qz2d7a Qz2d7d Qz2d79.
Import Qz2d8a Qz18f3 Qz18ee Qz18af Qz2026 Qz51.
Import panLang.
Import Qz2d8b Qz2daa.
Import Qz2d72 Qz46 Qzdb.
Import string.
Import mlstring.
Import Qz1.
Import Qz18ad Qz2d7c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d7b Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18f7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18b1 Qz18d0 Qz22 Qz18bb.
Import Qz1fe9 Qz2d70 Qz2dab.
Import Qz2dac.
(* Isolate the deployment half of creation_updates_sound. The cache proof
   consumes this seed before any process_create_message updates. *)
Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
forall en mid val packet stop,let owns:=add_interval base packet stop in
creation_deploy_operand en bs tx msg fence first owns ->creation_cold_rows en tx fence ->
creation_journal_names en log ->empty_creation en msg fence ->gas_cell en msg 24=Word(n2w 0) ->
creation_placement en msg ->message_sender_region en bs tx msg fence first ->
wrapper_packet_origin start lower (function_body guestFn_account_deployable) en msg packet ->
reached Qz1d.entry_call start (function_body guestFn_account_deployable) en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
creation_journal_seed mid bs tx log msg fence first owns /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns (KeyRegion & Target) InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:creation_cold_rows mid tx fence /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _ (ex_intro _ key(conj Addr Operand)) _ (conj Gr (proj2 Init)) InitialStorage).
{ intros b len [B|B];left;[left;now apply Included|now right]. }
split.
{ apply(deployable_read_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen (path_mapped _ _ _ _ M Root)).
- intros b len [B|B];left;[left;now apply Included|now right].
- intros a [W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(empty_creation_frame en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(creation_placement_keep en mid msg (Keep _ (or_intror(or_introl eq_refl))) Loc)|];exists sender,wide;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(creation_journal_run (function_body guestFn_account_deployable) en mid _ log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End Qz3648.

Module Qz3649.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cba Qz1eef Qz1cc4 Qz32a3 Qzd6c Qzf0b.

Import Qz20dc Qz2f5 Qz2a5 Qz1 Qz3a4 ProtectedGlobal Qz155a Qz17 Qzdb Qz11fa Qz436.
Import pan_commonProps.


Import Qz3380 Qz155e Qz155f.
Import list.


Import Qz3381 Qz3384 Qzdea Qz7e Qz50 Qz2ff.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3385 Qz329b Qz32c3 Qz32c5 Qzd6b Qzd62 Qzd77 Qzd68 Qzde9 Qz2e71 Qzd57.


Import Qz1aab.
Import Qz338e Qz31f Qz51 Qz4b.
Section Cache.
Variables (start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap (s:S):P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & H & A & L & _).
exists h;auto.
Qed.

Lemma exit_transfer (s t:S) hp: mapped s ->table_heap_frame s t hp hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W (w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia) W L Placed)as(NewQ & PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(owning_heap_frame s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.

Lemma exit_move (s t:S):mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h & H & A & L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold heap_ptr_at;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.

Lemma exit_ev (s:S) val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h & H & A & L).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold heap_ptr_at;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.
End Qz3649.

Module Qz364a.
Import Qzdb Qz1853.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d75 Qz18ad Qz2026 Qz2d74 Qz1741 Qz191 Qzd95 Qz4d0 Qz4d1 Qz6d7 Qz4b9 Qzc43 Qz630 Qz18c0 Qz466 Qz461 Qz51 Qz50 Qz464 Qz17 Qz1d Qz2ff Qz1a3 Qz7e Qz19d Qz31f Qz45f Qz460 Qz45b Qze5 Qz2f0 Qz162 Qz4b Qzde9 Qz5 Qz3 Qz1 Qz1a2 Qz9ff Qz196 Qza1 Qz3a3 Qz3a5 Qz63 Qz2a3.
Open Scope N_scope.

Import HostMemory.
Import Qz3649 Qz3385 Qzd8a Qz2029 Qz2028 Qz2f5 Qz1cb6 Qz16f4 Qz1a6d Qz46.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_create_finish).
Local Opaque evaluate guest_table guestAst.
Section Deposit.
Variables (start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).

(* During fee charging the table frames expose only the block and
   transaction pointers. Remember the state with the original witness
   pointer and recover that pointer at the two control-flow boundaries. *)
















End Deposit.
End Qz364a.

Module Qz364b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1589 Qzd8a Qze5 Qz46 Qz18ca Qz18a4 Qzf0b Qzde9 Qz162 Qz7e Qz19d Qz2ff Qz1a3 Qz17 Qz1d Qz3 Qz5 Qz2f9 Qz482 Qz945 Qz1a2 Qz45b Qz2da Qz2a5 Qz2f5 ProtectedGlobal Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qz2024 Qz329b Qz3385 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma cleanup_keeps_workspace {F}(s t:state 64 F) f args p ls rt r:
mapped s ->creation_cleanup f ->Qz7e.entry_call s f args p ls rt ->
let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Names Enter en Run.
refine(full_globals_sound _ _ (preserves_key_sound _ 4) p _ en t _ (proj1 M) Run).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "refill_frame_state_gas") vs [] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "frame_halt") vs [(strlit "err",One)] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
Qed.
End Qz364b.

Module Qz364c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz2024 Qz4d0 Qz7e Qz19d Qz3 Qz5 Qz12c7 Qz2a5 Qz390 Qzdce Qzd8a Qz7f Qz4c Qz17 Qz1d Qz1a3 Qz2ff Qzde9 Qz162 Qze5 Qz4b Qz1589 Qz45f Qz45b Qz46 Qz2f0 Qz16db Qz38f ProtectedGlobal Qz1.
Open Scope N_scope.

Import Qz18c0 Qz461 Qz17b8 Qz466 Qz51 Qz50 Qz31f Qz460.
Import Qz2026 Qz364b.
Import Qz2025.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s /\active_child s child.
Hypotheses (M:mapped start)(Fr:frame_record child)(Empty:global_word start(strlit "evm_empty")).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->
calls_here q f args ->forall s p ls rt r z,reached root start q s ->P s ->active_child s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
finish_or_error r ->P z.

Lemma workspace_deposit_invocation q f args:List.In f deposit_calls ->calls_here q f args ->
forall s p ls rt r z,reached root start q s ->live s ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->live z.
Proof.
intros Member Here s p ls rt r z At (Ps & Act) Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(active_after_deposit_call s z f args p ls rt child r (proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:creation_cleanup f).
{ unfold creation_cleanup;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h & Hp & Al & Max).
destruct(creation_cleanup_frame s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H & A & I).
exact(transfer (set_locals ls(dec_clock s)) z h Ms H (cleanup_keeps_workspace s z f args p ls rt r Ms Helper Enter Run) (same s (set_locals ls(dec_clock s)) eq_refl Ps)).
Qed.
Lemma workspace_deposit_plain f args:f<>strlit "create_finish" ->List.In f deposit_calls ->preserves_phrase root start live(discard_call f args).
Proof.
intros NotFinish Member;refine(mapped_invariant_check root start live (fun _=>false)(fun g=>bool_decide(g=f)) _ M _ _ _ _).
- intros s t Ms E D B (Ps & A);split;[exact(move s t Ms E D B Ps)|unfold active_child;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(workspace_deposit_invocation q f es Member Here s p ls rt r z At Live ltac:(contradiction) Enter E Flow).
- cbn [discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma workspace_deposit_store q:(q=empty_result_store \/q=zero_result_store) ->preserves_phrase root start live q.
Proof.
intros Kind s r t At (Ps & Ev) E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h & H & A & Max).
destruct(placed_result_store s t q child h r Ms Ev Fr (reached_global_word _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm & G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|exact Ps]|unfold active_child;now rewrite G].
Qed.
Theorem workspace_placed_deposit_catch:forall s r t,reached root start deposit_catch_call s ->live s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->live t.
Proof.
assert(SameLive:forall s t,state_frame t=state_frame s ->live s ->live t).
{ intros s t E (Ps & A);split;[exact(same s t E Ps)|].
change(active_child(state_frame t)child);rewrite E;exact A. }
unfold deposit_catch_call;apply(scoped_handled_call root start live SameLive (fun s=>has_word s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(workspace_deposit_invocation deposit_catch_call (strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl) s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply preserves_seq.
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_store;now left.
+ apply workspace_deposit_store;now right.
Qed.
End Catch.
End Qz364c.

Module Qz364d.
Import Qzdb Qz1853.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d75 Qz18ad Qz2026 Qz2d74 Qz1741 Qz191 Qzd95 Qz4d0 Qz4d1 Qz6d7 Qz4b9 Qzc43 Qz630 Qz18c0 Qz466 Qz461 Qz51 Qz50 Qz464 Qz17 Qz1d Qz2ff Qz1a3 Qz7e Qz19d Qz31f Qz45f Qz460 Qz45b Qze5 Qz2f0 Qz162 Qz4b Qzde9 Qz5 Qz3 Qz1 Qz1a2 Qz9ff Qz196 Qza1 Qz3a3 Qz3a5 Qz63 Qz2a3.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(child_binding(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.

Import HostMemory.
Import SourceSemantics.
Import Qz3649 Qz3385 Qz364c Qz2d77 Qz60f Qzd8a Qz12c7 Qz22.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guestAst evaluate guest_table creation_child_tail deposit_catch_call.
Section Return.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.

(* The handler and the deposit run after this particular child returned.
   Calls from descendants inside process_message need their own journal. *)
Definition returned_creation_site (q:prog 64)(x:S):=
exists s ls rt fr mid,
caller_path(child_binding(strlit "process_message"))create_route s root entry /\
reached root entry create_route s /\
Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt /\
let call:=set_locals ls(dec_clock s)in
has_word call(strlit "msg")msg /\
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) /\
lower<=clock mid /\P mid /\
reached creation_child_tail (set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid)) q x.

Definition creation_exit_steps:=
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s) in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->P mid) /\
(forall q args s p ls rt r z,calls_here q(strlit "state_restore")args ->
reached root entry q s ->returned_creation_site q s ->P s ->Qz7e.entry_call s(strlit "state_restore")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->lower<=clock z ->P z) /\
(forall q args s p ls rt r z child,has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->
calls_here q(strlit "create_finish")args ->reached root entry q s ->returned_creation_site q s ->P s ->
active_child s child ->frame_record child ->
Qz7e.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->lower<=clock z ->P z).

End Return.
Local Abbreviation root:=creation_body.
Import Parameters.
Theorem creation_packet_exit (start:S) lower entry last v bs arr tx msg fence first packet:
mapped start ->base_addr start=n2w sourceBase ->global_word entry(strlit "evm_empty") ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start root entry ->
evaluate(root,entry)=(Some(panSem.Return v),last) ->lower<=clock last ->
has_word entry(strlit "msg")msg ->creation_exit_steps start entry lower bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros Map Base Empty U Saved Root Run Cut Msg (Process & Restore & Finish).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t;exact(process_exit_frame start s t bs arr tx msg fence first packet). }
pose proof(exit_move start bs arr tx msg fence first packet)as Move.
assert(Timed:forall p a r z,reached root entry p a ->evaluate(p,a)=(r,z) ->lower<=clock z).
{ intros p a r z V E;pose proof(reached_return_time _ _ _ _ V)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
destruct(checked_prefix_path _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Eval)as(u & FinalEval & Close);rewrite Run in FinalEval;injection FinalEval as <-.
destruct(returning_binding_state _ _ _ _ _ root entry s end_ v At Eval)as(vs & p & ls & rt & val & mid & last_ & Args & Look & Inside & Child & InTail & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)process_decl Look)as ->.
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr & ->).
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:has_word(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:has_word s(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Process s ls rt fr mid Path At Enter MsgCall Child Time)as B.
assert(Fr:frame_record fr).
{ refine(Qz9d6.wrapper_frame_record start _ mid _ fr lower Map _
_ _ (or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Inside) Child Time).
- exact Base.
- intros a x f args b lm sh Ok Hit Here Ent High Arena;exact(U a x f args b lm sh Ok Hit Here Ent ltac:(lia) Arena).
- intros tag x scratch frame Hit High Sx A;exact(Saved tag x scratch frame Hit ltac:(lia) Sx A). }
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots (strlit "msg") (or_introl eq_refl));exact Msg. }
assert(TailSite:forall q x,reached creation_child_tail en q x ->
returned_creation_site start entry lower bs arr tx msg fence first packet q x).
{ intros q x Hit;exists s,ls,rt,fr,mid.
exact(conj Path(conj At(conj Enter(conj MsgCall(conj Child(conj Time(conj B Hit))))))). }
pose proof(path_mapped _ _ _ _ M InTail)as Me.
assert(RestoreAt:forall q args,calls_here q(strlit "state_restore")args ->
preserves_invocation creation_child_tail en P q(strlit "state_restore")args).
{ intros q args Here x p0 ls0 rt0 r z Hit Ps Ent E Flow.
pose proof(reached_trans _ _ _ _ _ _ InTail Hit)as V.
exact(Restore q args x p0 ls0 rt0 r z Here V (TailSite q x Hit) Ps Ent E Flow
(Timed _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ V Here Ent) E)). }
assert(Discard:preserves_phrase creation_child_tail en P restore_snapshot).
{ unfold restore_snapshot.
refine(mapped_invariant_check creation_child_tail en P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore")) _ Me Move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(RestoreAt q es Here).
- cbn[discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity. }
assert(Catch:forall x r out,reached creation_child_tail en deposit_catch_call x ->
P x /\Qzd8a.active_child x fr ->has_word x(strlit "msg")msg ->
evaluate(deposit_catch_call,x)=(r,out) ->launch_flow r ->P out /\Qzd8a.active_child out fr).
{ apply workspace_placed_deposit_catch;[exact Me|exact Fr|exact(reached_global_word _ _ _ _ _ InTail Empty)|exact same|exact Move|
exact(exit_heap start bs arr tx msg fence first packet)|exact(exit_transfer start bs arr tx msg fence first packet)|].
intros q f es [->| ->] Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- pose proof(reached_trans _ _ _ _ _ _ InTail Visit)as V.
destruct(Origin eq_refl)as(-> & Bound).
exact(Finish q _ u p ls0 rt0 r outstate fr (finish_message_entry u p ls0 rt0 msg (path_code _ _ (proj1 M)_ _ V) Bound Enter0)
Here V (TailSite q u Visit) Previous Active Fr Enter0 Exec Flow (Timed _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ V Here Enter0) Exec)).
- exact(RestoreAt q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(placed_creation_tail creation_child_tail en P fr msg Me same (exit_ev start bs arr tx msg fence first packet) Catch
Discard
en _ last_ (reached_root _ _) (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Qz364d.

Module Qz364e.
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
Import Qzd6b Qz18a0 Qz1a64 Qzd62 Qzdb Qz3 Qz1 Qzd68 Qz17 Qz5f7 Qz2ff Qz67e Qz7e Qz9ff Qz50 Qzefa Qz1a6c Qz1a74 Qz1a7a Qz18a4 Qz18a9 Qz2d83 Qz1a65 Qz18bb Qz1645 Qze03 Qz65a Qzf0b Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Abbreviation insert:=(function_body guestFn_htab_set).
Local Abbreviation del:=(function_body guestFn_htab_del).
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).






End Replay.
End Qz364e.

Module Qz364f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qzd68 Qz17bb Qz45b Qz17 Qz4d0 Qz2ff Qz945 Qz31f Qz7e Qz364e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3428 Qz3385 Qz191e Qz18f8 Qz50 Qz1a3 Qz461.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.

Definition creation_undo_rows (s:S) bs arr tx msg fence first:=
caller_table_links s /\exists log0,cache_journal_clear s bs arr tx log0 /\
exists pl rows n bo buf address floor,creation_journal_bounds bs tx log0 bo arr floor /\
floored_live s bs pl rows n bo arr tx first log0(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).

Theorem creation_undo_cache (start s z:S) bs arr tx msg fence first packet args body ls rt r:
mapped s ->Qz7e.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
process_cache_exit start s bs arr tx msg fence first packet ->
(forall rv,body=undo ->evaluate(undo,call)=(Some(panSem.Return rv),z) ->
FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
creation_undo_rows call bs arr tx msg fence first) ->
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Ms Enter call Ev Flow Cache Rows.
pose proof(process_exit_frame start s call bs arr tx msg fence first packet eq_refl Cache)as Live.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(process_exit_frame start call (empty_locals call) bs arr tx msg fence first packet eq_refl Live).
- destruct(Rows rv eq_refl Ev Ne)as(Links & log0 & Clear & pl & rows & n & bo & buf & address & floor & Bounds & prior & Roll & Low).
exact(restore_process_cache start call z bs pl rows n bo arr tx log0 buf address msg fence first floor packet rv prior
Ms Links Bounds Roll Low Clear Ev Live).
Qed.
End Qz364f.

Module Qz3650.
Import Qzdb Qz1853.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d75 Qz18ad Qz2026 Qz2d74 Qz1741 Qz191 Qzd95 Qz4d0 Qz4d1 Qz6d7 Qz4b9 Qzc43 Qz630 Qz18c0 Qz466 Qz461 Qz51 Qz50 Qz464 Qz17 Qz1d Qz2ff Qz1a3 Qz7e Qz19d Qz31f Qz45f Qz460 Qz45b Qze5 Qz2f0 Qz162 Qz4b Qzde9 Qz5 Qz3 Qz1 Qz1a2 Qz9ff Qz196 Qza1 Qz3a3 Qz3a5 Qz63 Qz2a3.
Open Scope N_scope.

Import HostMemory.
Import Qz3649 Qz3385 Qz364a Qz364d Qz364f Qzd8a Qz12c7 Qz1a72 Qz1a6d Qz2f5 Qz1cb6 Qz338e Qzf0b Qz1aab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.

Section Writers.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.









End Writers.
End Qz3650.

Module Qz3651.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qzd68 Qz17bb Qz45b Qz17 Qz4d0 Qz2ff Qz945 Qz31f Qz7e Qz364e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3428 Qz3385 Qz191e Qz18f8 Qz50 Qz1a3 Qz461.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz329a Qz364f Qz2ec4 Qz21b1 Qz1cba Qz3115 Qz2192 Qz1a85.

(* Use the same inner tables for the restore log and cache separation. *)
Lemma creation_undo_bag (s:S) bs pl rows n bo arr tx log buf msg fence first floor:
creation_journal_bounds bs tx log bo arr floor ->
caller_table_links s ->payment_bag s bs pl rows n bo arr tx log buf msg fence first ->
creation_undo_rows s bs arr tx msg fence first.
Proof.
intros Bounds Links (ws & kb & X & _ & item & address & inner & Placed & _ & _ & _ & Rows & Sep).
split;[exact Links|exists log;split].
- intros w q Live _ b len Seg _ _.
destruct(live_cache_unique s ws item w q (proj1(proj2 Placed)) Live)as(-> & ->).
refine(rows_protect_journal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r I c k R;exact(Sep r I b len c k (or_intror(or_intror Seg)) R).
- exists pl,rows,n,bo,buf,address,floor;split;[exact Bounds|].
destruct Rows as(prior & (rn & State) & Floor).
exists prior;split;[exists rn,inner;exact State|exact Floor].
Qed.
End Qz3651.

Module Qz3652.
Import Qzdb Qz1853.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d75 Qz18ad Qz2026 Qz2d74 Qz1741 Qz191 Qzd95 Qz4d0 Qz4d1 Qz6d7 Qz4b9 Qzc43 Qz630 Qz18c0 Qz466 Qz461 Qz51 Qz50 Qz464 Qz17 Qz1d Qz2ff Qz1a3 Qz7e Qz19d Qz31f Qz45f Qz460 Qz45b Qze5 Qz2f0 Qz162 Qz4b Qzde9 Qz5 Qz3 Qz1 Qz1a2 Qz9ff Qz196 Qza1 Qz3a3 Qz3a5 Qz63 Qz2a3.
Open Scope N_scope.

Import HostMemory.
Import Qz3649 Qz3385 Qz364a Qz364d Qz364f Qzd8a Qz12c7 Qz1a72 Qz1a6d Qz2f5 Qz1cb6 Qz338e Qzf0b Qz1aab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qzd68 Qz3650 Qz3471 Qz2e8a Qz329b Qz18a4 Qzd6b Qzd62 Qz189c Qz18f8 Qz1830 Qz30d3 Qz18be Qz9ec Qz436 Qz60f Qz22.
Import Qz3651 Qz329a Qz18a0.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first (s:S):=
caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Section Inputs.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.



End Inputs.

(* Only the table and cache inputs at publication remain. *)
End Qz3652.

Module Qz3653.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qzd68 Qz17bb Qz45b Qz17 Qz4d0 Qz2ff Qz945 Qz31f Qz7e Qz364e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3428 Qz3385 Qz191e Qz18f8 Qz50 Qz1a3 Qz461.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz329a Qz364f Qz2ec4 Qz21b1 Qz1cba Qz3115 Qz2192 Qz1a85.


Import Qz3168 Qz1a74 Qz3652 Qz3435 Qz2461 Qzd8a Qze5 Qzde9 Qz162 Qz260 Qz3140.
Section Transfer.
Variables (bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).

Lemma restore_input_frame (s t:S):state_frame t=state_frame s ->Pre s ->Pre t.
Proof.
intros Eq (L & w & kb & X & B).
split;[exact(caller_table_links_frame s t Eq L)|exists w,kb,X].
destruct Bounds as(BL & LB & BA & AT & _).
exact(store_bundle_frame s t bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia) Eq B).
Qed.

Lemma restore_input_heap (s t:S) h top:
table_heap_frame s t h top ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Pre s ->Pre t.
Proof.
intros Step Names (Links & w & kb & X & B).
split;[exact(payment_runtime_frame s t bs tx msg fence first X h top (proj1 B) Step Links)|exists w,kb,X].
destruct Bounds as(BL & LB & BA & AT & _).
destruct Step as[H T A Cap Bs Ts Dom Byte Keep].
refine(ordinary_world_bundle s t h top bs pl rows n bo arr tx log buf msg fence first w kb X
H T A Cap Dom Byte _ BL ltac:(lia) (fun a _=>Keep a) B).
intros k [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try assumption;apply Names;cbn;tauto.
Qed.

Lemma restore_input_ev (s:S) v:Pre s ->Pre(set_global(strlit "ev")v s).
Proof.
intros Live;pose proof Live as(_ & w & kb & X & (h & old & fresh & warm & Ptr & A & Cap & _) & _).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(restore_input_heap s _ h h);[|intros k [<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate|exact Live].
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Cap)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.

Lemma restore_input_caught (s t:S) child err:
mapped s ->active_child s child ->frame_record child ->
evaluate(function_body guestFn_create_finish,s)=(Some(Exception(strlit "EvmErr")err),t) ->
Pre s ->Pre t.
Proof.
intros M A Fr Run Live.
pose proof Live as(_ & w & kb & X & (h & old & fresh & warm & Ptr & Al & Cap & _) & _).
destruct(caught_deposit_heap s t child h err M A Fr Ptr Al Cap Run)as(Frame & _).
destruct(caught_fee_frame s child t err M A Run)as(G & _).
apply(restore_input_heap s t h h Frame);[intros;now rewrite G|exact Live].
Qed.
End Transfer.
End Qz3653.

Module Qz3654.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qzd68 Qz17bb Qz45b Qz17 Qz4d0 Qz2ff Qz945 Qz31f Qz7e Qz364e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3428 Qz3385 Qz191e Qz18f8 Qz50 Qz1a3 Qz461.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz329a Qz364f Qz2ec4 Qz21b1 Qz1cba Qz3115 Qz2192 Qz1a85.


Import Qz3168 Qz1a74 Qz3652 Qz3435 Qz2461 Qzd8a Qze5 Qzde9 Qz162 Qz260 Qz3140.

Import Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz2026 Qz2d74 Qz13a9 Qz3653 Qz12c7.
Definition restore_mark (p:prog 64):=match p with
|Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")|_=>false end.
Definition restore_free f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"])).
Lemma restore_free_ok:forallb(excluded_entry restore_mark restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Section Locate.
Variable P:S->Prop.
Definition guarded_restores (p:prog 64)(s:S):=forall q x,reached p s q x ->restore_mark q=true ->P x.
Local Abbreviation G:=guarded_restores.
Lemma no_restores p (s:S):mapped s ->excludes_site restore_mark restore_free p=true ->G p s.
Proof.
intros M E q x At Mk.
pose proof(excluded_reach _ _ restore_free_ok p s q x(proj1 M)E At);congruence.
Qed.
Lemma no_inner_restores s f args p ls rt:
mapped s ->Qz7e.entry_call s f args p ls rt ->restore_free f=true ->G p(set_locals ls(dec_clock s)).
Proof.
intros M E Ok;apply no_restores;[exact M|exact(excluded_body _ _ restore_free_ok _ _ _ _ _ _ (proj1 M) E Ok)].
Qed.
Lemma restores_seq a b (s:S):G a s ->(forall t,evaluate(a,s)=(None,t) ->G b t) ->G(Seq a b)s.
Proof.
intros L R q x At Mk;destruct(reach_first _ _ _ _ At)as[(<- & _)|(u & z & Step & Tail)];[discriminate Mk|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma restores_decl k sh e p (s:S):
(forall v,eval s e=Some v ->G p(set_var k v s)) ->G(Dec k sh e p)s.
Proof.
intros IH q x At Mk;destruct(reach_first _ _ _ _ At)as[(<- & _)|(u & z & Step & Tail)];[discriminate Mk|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma restores_if g a b (s:S):G a s ->G b s ->G(If g a b)s.
Proof.
intros L R q x At Mk;destruct(reach_first _ _ _ _ At)as[(<- & _)|(u & z & Step & Tail)];[discriminate Mk|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma restores_call (s:S):mapped s ->P s ->G restore_snapshot s.
Proof.
intros M Init q x At Mk;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(u & z & Step & Tail)];[exact Init|].
unfold restore_snapshot,discard_call in Step;inversion Step;subst.
eapply no_inner_restores;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
Qed.
End Locate.
End Qz3654.

Module Qz3655.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qzd68 Qz17bb Qz45b Qz17 Qz4d0 Qz2ff Qz945 Qz31f Qz7e Qz364e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3428 Qz3385 Qz191e Qz18f8 Qz50 Qz1a3 Qz461.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz329a Qz364f Qz2ec4 Qz21b1 Qz1cba Qz3115 Qz2192 Qz1a85.


Import Qz3168 Qz1a74 Qz3652 Qz3435 Qz2461 Qzd8a Qze5 Qzde9 Qz162 Qz260 Qz3140.

Import Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz2026 Qz2d74 Qz13a9 Qz3653 Qz12c7.

Import Qz3654 Qz364d Qz2f0 Qz51 Qz1.
Local Example finish_fn:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.

Section Locate.
Variables (bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation G:=(guarded_restores Pre).

Lemma handler_restores (s:S):mapped s ->Pre s ->G deposit_handler s.
Proof.
intros M Live;rewrite deposit_handler_shape;apply restores_seq.
- exact(restores_call _ s M Live).
- intros t E;apply no_restores;[exact(mapped_preserved _ _ _ _ E M)|reflexivity].
Qed.

Lemma deposit_restores (s:S) child:mapped s ->active_child s child ->frame_record child ->
Pre s ->G deposit_catch_call s.
Proof.
intros M A Fr Live q x At Mk.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(u & z & Step & Tail)];[discriminate Mk|].
unfold deposit_catch_call in Step;inversion Step;subst.
- eapply no_inner_restores;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
- lazymatch goal with
|Ent:Qz7e.entry_call s _ _ ?p ?ls ?rt,
E:evaluate(?p,_)=(Some(Exception _ ?err),?t)|-_=>
assert(Fn:p=function_body guestFn_create_finish)by
(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 M)Ent);exact finish_fn);
subst p;
pose proof(restore_input_caught bs pl rows n bo arr tx log buf msg fence first floor Bounds
(set_locals ls(dec_clock s)) t child err M A Fr E
(restore_input_frame bs pl rows n bo arr tx log buf msg fence first floor Bounds s (set_locals ls(dec_clock s)) eq_refl Live))as Rest;
pose proof(mapped_preserved _ _ _ _ E M)as Mt;
refine(handler_restores _ _ _ q x Tail Mk);[exact Mt|eapply(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds t);[reflexivity|exact Rest]]
end.
Qed.

Lemma tail_restores (s:S) child:mapped s ->has_word s(strlit "child")child ->frame_record child ->
Pre s ->G creation_child_tail s.
Proof.
intros M Name Fr Live;rewrite deposit_tail_shape;apply restores_seq.
- apply restores_if;[|apply no_restores;[exact M|reflexivity]].
apply restores_decl;intros v _.
set(a:=set_var(strlit "parent")v s).
apply restores_seq;[apply no_restores;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a child_value=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(mapped_preserved _ _ _ _ E M)as Mt.
change(evaluate(set_ev child_value,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
apply restores_decl;intros err _;apply restores_seq.
+ apply(deposit_restores _ child);[exact Mt| |exact Fr|].
* unfold active_child;cbn[set_var set_locals set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
* eapply(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds (set_global(strlit "ev")(ValWord child)a));[reflexivity|].
apply(restore_input_ev _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds).
exact(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds s a eq_refl Live).
+ intros u Ex;apply no_restores;[exact(mapped_preserved _ _ _ _ Ex Mt)|reflexivity].
- intros t E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)as[[[w]| |]|]eqn:C in E;try discriminate E.
destruct(negb _)in E.
+ exfalso;refine(never_normal_sound _ _ _ _ E);reflexivity.
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-.
apply restores_seq;[exact(restores_call _ s M Live)|].
intros u Ex;apply no_restores;[exact(mapped_preserved _ _ _ _ Ex M)|reflexivity].
Qed.
End Locate.
End Qz3655.

Module Qz3656.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qzd68 Qz17bb Qz45b Qz17 Qz4d0 Qz2ff Qz945 Qz31f Qz7e Qz364e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3428 Qz3385 Qz191e Qz18f8 Qz50 Qz1a3 Qz461.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz329a Qz364f Qz2ec4 Qz21b1 Qz1cba Qz3115 Qz2192 Qz1a85.


Import Qz3168 Qz1a74 Qz3652 Qz3435 Qz2461 Qzd8a Qze5 Qzde9 Qz162 Qz260 Qz3140.

Import Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz2026 Qz2d74 Qz13a9 Qz3653 Qz12c7.

Import Qz3654 Qz364d Qz2f0 Qz51 Qz1.
Local Example finish_fn:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.


Definition finish_mark (p:prog 64):=match p with
|Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "create_finish")|_=>false end.
Lemma no_nested_finish:forallb(excluded_entry finish_mark restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Section Locate.
Variable (s:S)(child:word 64).
Local Abbreviation args:=([Var Local(strlit "msg");Var Local(strlit "child")]:list(exp 64)).
Definition finish_location (p:prog 64)(u:S):=forall q x es,reached p u q x ->
calls_here q(strlit "create_finish")es ->
es=args /\has_word x(strlit "child")child /\
state_frame x=state_frame(set_global(strlit "ev")(ValWord child)s).
Local Abbreviation G:=finish_location.

Lemma excludes_finish p u:mapped u ->excludes_site finish_mark restore_free p=true ->G p u.
Proof.
intros M E q x es At Call.
pose proof(excluded_reach _ _ no_nested_finish p u q x(proj1 M)E At)as No.
destruct q;cbn[calls_here]in Call;try contradiction;destruct Call as(-> & _);discriminate No.
Qed.

Lemma finish_seq a b u:G a u ->(forall t,evaluate(a,u)=(None,t) ->G b t) ->G(Seq a b)u.
Proof.
intros L R q x es At Call;destruct(reach_first _ _ _ _ At)as[(<- & _)|(v & z & Step & Tail)];[contradiction|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_decl k sh e p u:
(forall v,eval u e=Some v ->G p(set_var k v u)) ->G(Dec k sh e p)u.
Proof.
intros IH q x es At Call;destruct(reach_first _ _ _ _ At)as[(<- & _)|(v & z & Step & Tail)];[contradiction|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma finish_if g a b u:G a u ->G b u ->G(If g a b)u.
Proof.
intros L R q x es At Call;destruct(reach_first _ _ _ _ At)as[(<- & _)|(v & z & Step & Tail)];[contradiction|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_catch u:mapped u ->has_word u(strlit "child")child ->
state_frame u=state_frame(set_global(strlit "ev")(ValWord child)s) ->G deposit_catch_call u.
Proof.
intros M Name Eq q x es At Call;destruct(reach_first _ _ _ _ At)as[(<- & <-)|(v & z & Step & Tail)].
- destruct Call as(_ & <-);exact(conj eq_refl(conj Name Eq)).
-
assert(Mz:mapped z)by exact(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
refine(excludes_finish v z Mz _ q x es Tail Call).
unfold deposit_catch_call in Step;inversion Step;subst.
+ eapply excluded_body;[exact no_nested_finish|exact(proj1 M)|eassumption|reflexivity].
+ reflexivity.
Qed.

Lemma finish_tail:mapped s ->has_word s(strlit "child")child ->G creation_child_tail s.
Proof.
intros M Name;rewrite deposit_tail_shape;apply finish_seq.
- apply finish_if;[|apply excludes_finish;[exact M|reflexivity]].
apply finish_decl;intros v _.
set(a:=set_var(strlit "parent")v s).
apply finish_seq;[apply excludes_finish;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a child_value=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(mapped_preserved _ _ _ _ E M)as Mt.
change(evaluate(set_ev child_value,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
apply finish_decl;intros err _;apply finish_seq.
+ apply finish_catch;[exact Mt| |reflexivity].
unfold has_word,a;cbn[set_var set_locals set_global globals set_globals locals];rewrite !FLOOKUP_UPDATE;exact Name.
+ intros u Ex;apply excludes_finish;[exact(mapped_preserved _ _ _ _ Ex Mt)|reflexivity].
- intros t E;apply excludes_finish;[exact(mapped_preserved _ _ _ _ E M)|reflexivity].
Qed.
End Locate.
End Qz3656.

Module Qz3657.
Import Qz1a74 Qz189c.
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
Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz3435 Qz2e8a Qz3436 Qz3388 Qz338e Qz2f5 Qz1cb6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3437 Qz3649 Qz3385 Qz3652 Qz329a Qz329b Qz1eef Qz50 Qzd62 Qz3115 Qz2192 Qz3653.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

(* The root message is in the heap below the frame, unlike a nested
   creation whose message is stored above that frame in scratch. *)
Definition install_key (s:S):=exists key wide,gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first wide /\owned_query 20 wide key.

Lemma install_cache (s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_ & w & kb & X & _ & item & addr & inner & (Place & Prefix) & Gap & Sep & _).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep
(cache_owns s w item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix))))).
Qed.

Theorem root_deposit (entry last:S) child r:
mapped entry ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
has_word entry(strlit "child")child ->has_word entry(strlit "msg")msg ->
install_key entry ->caller_table_links entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->
evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms (key & wide & Cell & Tables & Query) Links Publish Run Flow Time (Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(normal_install_prefix entry last child msg ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Gap & Fits & _).
unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
unfold gas_cell in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:payment_code_target bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1 Reg) Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
assert(Eq:memory_globals last=memory_globals y)by(rewrite <-Back;exact(f_equal (@memory_globals _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top & _ & _ & _ & Top & _).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M Hit)) Top _ _ _ _ Py).
+ rewrite D,<-(f_equal (@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qzdf8.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_deposit_heap entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(registered_table_heap_frame entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qz3657.

Module Qz3658.
Import Qz1a74 Qz189c.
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
Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz3435 Qz2e8a Qz3436 Qz3388 Qz338e Qz2f5 Qz1cb6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3437 Qz3649 Qz3385 Qz3652 Qz329a Qz329b Qz1eef Qz50 Qzd62 Qz3115 Qz2192 Qz3653.

Import Qz5 Qz3656 Qz3657 Qz364d Qz3654 Qz3655 Qz18f8 Qz364f Qz3651 Qz18a0 Qz4d0 Qz31f Qz12c7 Qz2d74 Qz45b Qz3471 Qz3299.
Import extra.

Lemma finish_bound_child (s:S) p ls rt child:
code s=guest_table ->has_word s(strlit "child")child ->
Qz7e.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch in V;destruct(FLOOKUP(locals s)(strlit "msg"))as[m|]in V;[injection V as <-|discriminate V].
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-;reflexivity|discriminate L].
Qed.

Section Transfer.
Variables (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
Definition root_return_data (s:S):=
Pre s /\Reg s /\install_key bs msg tx fence first s.

Lemma finish_return_data (s t:S) child:
mapped s ->creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
state_frame t=state_frame(set_global(strlit "ev")(ValWord child)s) ->
root_return_data s ->root_return_data t.
Proof.
intros M Geo Owned Room Eq (Pre0 & R & key & wide & Cell & Tables & Query).
pose proof Tables as(h & _ & _ & _ & H & A & Cap & _).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite(f_equal (@globals 64 HostMemory.HostMemory)Eq:globals t=globals(set_global(strlit "ev")(ValWord child)s)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
pose proof(f_equal (@memory 64 HostMemory.HostMemory)Eq:memory t=memory s)as Mem.
assert(Frame:table_heap_frame s t h h).
{ constructor;[exact H|unfold heap_ptr_at;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)Cap)|
apply Names;discriminate|apply Names;discriminate|exact(f_equal (@memaddrs 64 _)Eq)|exact(f_equal (@be 64 _)Eq)|intros;now rewrite Mem]. }
split.
- exact(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo _ t Eq
(restore_input_ev _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s (ValWord child) Pre0)).
- split.
+ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M R Owned Room Frame _ _);apply Names;discriminate.
+ exists key,wide;split;[unfold gas_cell;now rewrite Mem|split;[|exact Query]].
destruct Frame as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame s t bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older).
Qed.
End Transfer.
End Qz3658.

Module Qz3659.
Import Qzdb Qz1853.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d75 Qz18ad Qz2026 Qz2d74 Qz1741 Qz191 Qzd95 Qz4d0 Qz4d1 Qz6d7 Qz4b9 Qzc43 Qz630 Qz18c0 Qz466 Qz461 Qz51 Qz50 Qz464 Qz17 Qz1d Qz2ff Qz1a3 Qz7e Qz19d Qz31f Qz45f Qz460 Qz45b Qze5 Qz2f0 Qz162 Qz4b Qzde9 Qz5 Qz3 Qz1 Qz1a2 Qz9ff Qz196 Qza1 Qz3a3 Qz3a5 Qz63 Qz2a3.
Open Scope N_scope.

Import HostMemory.
Import Qz3649 Qz3385 Qz364a Qz364d Qz364f Qzd8a Qz12c7 Qz1a72 Qz1a6d Qz2f5 Qz1cb6 Qz338e Qzf0b Qz1aab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qzd68 Qz3650 Qz3471 Qz2e8a Qz329b Qz18a4 Qzd6b Qzd62 Qz189c Qz18f8 Qz1830 Qz30d3 Qz18be Qz9ec Qz436 Qz60f Qz22.
Import Qz3651 Qz329a Qz18a0.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first (s:S):=
caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Import Qz3652 Qz3654 Qz3655 Qz3653 Qz60f Qz22.

Import Qz3658 Qz3656 Qz3657 Qz3437 Qz3388 Qz437.
Local Example root_finish_fn:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables (pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result (process_input:S->word 64->S->Prop):=
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s) in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->process_input call fr mid /\Data mid).

Theorem root_exit_steps:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start root entry ->
creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall call,reached root entry (function_body guestFn_create_finish)call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
root_child_result (fun _ _ mid=>P mid) ->
creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->
exists mid en fr,mapped mid /\Data mid /\frame_record fr /\state_frame en=state_frame mid /\
has_word en(strlit "child")fr /\reached creation_child_tail en q x).
{ intros q x Origin.
destruct Origin as(s & ls & rt & fr & mid & Path & At & Enter & Name & Run & Cut & _ & Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(entry_reached root entry create_route s _ _ process_body ls rt At
ltac:(split;reflexivity) Enter)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:frame_record fr).
{ refine(Qz9d6.wrapper_frame_record start _ mid _ fr lower M Base
_ _ (or_introl eq_refl) Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia) Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia) Sy A). }
pose proof(mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Named:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) Enter E Flow Cache _).
intros rv -> Exec Diff.
destruct(Origin q x Site)as(mid & en & fr & Mm & (Live & _) & Fr & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact Mm).
assert(Mk:restore_mark q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as(-> & _);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr
(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live) q x Tail Mk)as Init.
destruct(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x (set_locals ls(dec_clock x)) eq_refl Init)as(L & Bag).
exact(creation_undo_bag _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid & en & fr & Mm & Data0 & Frame & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> & Ch & Ex).
assert(Act:active_child x fr).
{ change(active_child(state_frame x)fr);rewrite Ex;unfold active_child.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(Qzd8a.active_child x child)in Active;unfold Qzd8a.active_child in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in *.
assert(Fc:state_frame call=state_frame(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(state_frame x=state_frame(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(state_frame(set_global(strlit "ev")(ValWord fr)(state_frame en))=
state_frame(set_global(strlit "ev")(ValWord fr)(state_frame mid)));now rewrite Eq. }
destruct(finish_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
mid call fr Mm Geo Owned Room Fc Data0)as(Pre & Reg & Key).
pose proof(entry_reached root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z fr r Mx Owned Room Act Frame (finish_bound_child x _ ls rt fr (proj1 Mx) Ch Enter) Nm Key (proj1 Pre)
(Publish call Visit) E Flow Cut
(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre)
(process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.
End Qz3659.

Module Qz365a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cba Qz1eef Qz1cc4 Qz32a3 Qzd6c Qzf0b.

Import Qz20dc Qz2f5 Qz2a5 Qz1 Qz3a4 ProtectedGlobal Qz155a Qz17 Qzdb Qz11fa Qz436.
Import pan_commonProps.


Import Qz3380 Qz155e Qz155f.
Import list.


Import Qz3381 Qz3384 Qzdea Qz7e Qz50 Qz2ff.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3385 Qz18f5 Qz4cf Qz2b2 Qz18a3.

Local Example collision_ws:
call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)collision_stores=true.
Proof. vm_compute;reflexivity. Qed.

Theorem packet_cache_writes (start s t:S) bs arr tx msg fence first packet p rv:
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
(p=frame_results \/ (p=collision_stores /\empty_word s)) ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Out AfterMsg Kind Run
(world & item & owns & bytes & Guard & MsgGap & Owned & End & Work & Place & Live & Gap & Apart & Tables).
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;refine(full_globals_sound k _ (preserves_key_sound k 5) p _ s t _ (proj1 M) Run).
destruct Kind as[->|[-> _]];[pose proof result_catalog_keys as Check|pose proof collision_catalog_keys as Check];
rewrite forallb_forall in Check;exact(Check k K). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 5) p _ s t _ (proj1 M) Run).
destruct Kind as[->|[-> _]];[apply results_cache_keys;auto|exact collision_ws]. }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ destruct Kind as[->|[-> Empty]].
{ intros a Bound;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e I;cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes collision_rows s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Dist;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite frame_slot_offset in Dist by(pose proof(w2n_lt hp);lia);lia. }
assert(New:runtime_tables_owning t bs tx msg fence first owns).
{ refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align
(conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros;apply Keep;lia. }
exists world,item,owns,bytes.
refine(conj Guard(conj MsgGap(conj Owned(conj End(conj Work(conj _(conj _(conj Gap(conj Apart New))))))))).
all:destruct Live as(h & H & A & Cap & Low & Cache).
all:(pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready); destruct Place as(lo & hi & Min & Forest); pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _); unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->).
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists h;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t h h world item Cache (N.le_refl _) Ws Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold segment_apart in Sep;lia.
Qed.
End Qz365a.

Module Qz365b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2a0 Qz3 Qz1 Qz46 Qz191 Qzc43 Qz17 Qz63 Qz2ff Qz58 Qz50 Qz19d Qz7e Qz684 Qz1a3 Qz162 Qzde9 Qz1a2 Qz117e Qz8c Qz2b7 Qz4b.

Import Qz5.

Open Scope N_scope.

Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example nonce_shape:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.

Import Qz2a5 Qz2f9 Qz3e.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key (preserves_key key 5) nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_increment_nonce_keys {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite nonce_shape in Run.
destruct(returning_binding_state _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-nonce_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,has_word s(strlit "addr")key ->has_word(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(Qz2f9.unary_entry_value _ _ _ _ _ _ _ _ (proj1 nonce_callee_bindings) Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt Arg (Same s (set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp & Heap & Align & Cap).
destruct(returning_sequence nonce_copy (Seq nonce_store nonce_finish) before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_frame before copied (strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & Frame).
destruct(returning_sequence nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Store))as AtFinish.
destruct(returning_sequence nonce_commit (panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply return_zero_state in End;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,has_word s(strlit "addr")key ->
has_word(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:has_word updated(strlit "addr")key).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I),
(framed_sound (strlit "addr") nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:has_word updated(strlit "a")hp).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn [nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).
assert(Updated:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold heap_ptr_at;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 5) nonce_copy (Check key In)
before copied None (path_code _ _ (proj1 Map) _ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(state_frame saved=state_frame last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated (set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys))Body).
Qed.


Import Qz18b1 Qz18a9 Qz18a4 Qz35fc Qz353f Qz35fa Qzf0b Qzd57 Qz2d78 Qz2d77.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition nonce_fee (tx log fence:word 64)(u:S):=fee_links tx log u /\untouched_storage u tx fence.
Import Qz3543 Qz18a0.
Lemma nonce_fee_frame tx log fence (s t:S):
state_frame t=state_frame s ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof. intros E ((Links & J) & St);split.
- exact(conj(caller_table_links_frame s t E Links)(admission_journal_frame s t tx log E J)).
- change(untouched_storage (state_frame t) tx fence);now rewrite E. Qed.

Section Fee.
Variables (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation pre s:=(creation_cold_rows s tx fence /\reg s /\nonce_fee tx log fence s).
Theorem nonce_fee_run (entry last:S) ret:
mapped entry ->evaluate(nonce_body,entry)=(Some(panSem.Return ret),last) ->pre entry ->
owns packet bytes ->w2n msg+176<=w2n packet ->owns fence(w2n first-w2n fence) ->w2n log+journal_bytes<=w2n tx ->
(forall en z v,reached nonce_body entry getter en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->pre en ->
evaluate(getter,en)=(Some(panSem.Return v),z) ->pre z) ->
(forall en z v,reached nonce_body entry commit en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->pre en ->
evaluate(commit,en)=(Some(panSem.Return v),z) ->nonce_fee tx log fence z) ->
nonce_fee tx log fence last.
Proof.
intros M Run Init Owned Room Fence Below Read Commit.
refine(returning_increment_nonce_keys entry last ret (fun s=>pre s) (nonce_fee tx log fence) M Init _
(nonce_fee_frame tx log fence) Read _ _ Commit Run).
- intros s t E (C & R & W);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|].
exact(conj(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)(nonce_fee_frame _ _ _ s t E W)).
- intros u _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros u v h top At (C & R & Fee & St) Frame Names.
split;[exact(creation_cold_heap u v bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
destruct Frame as[H E A Span B U D By W].
exact(fee_links_outside_message u v bs tx log msg fence first h top owns (proj1 R) Fence H E (proj1 Span)
B U D By (fun a Bound _=>W a Bound) Below (Names _ (or_intror(or_intror(or_introl eq_refl)))) Fee St).
Qed.
End Fee.
End Qz365b.

Module Qz365c.
Import Qz1cba Qz51.
Import Qz3.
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
Import Qzd6b Qzd62 Qzdb Qz1 Qz18f8 Qzd68 Qz1853 Qz2d66 Qz22 Qz17 Qz4b8 Qz1fe9 Qzdc9 Qz2d68 Qz3a5 Qz1740 Qz1e1f Qz2dca Qz2dc9 Qz2ff Qz60f Qz7e Qz355d Qz355f Qz3578 Qz355e Qz2dd2 Qz1822 Qz18be Qzd77 Qz19b Qz5 Qz1d Qz9ec Qz162 Qz173e Qz1852 Qz18ad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz3579 Qz18bb Qz2f5 Qz99a Qzfd7 Qzd59 Qz19ac Qzf0b.

Import alignment.

Import HostMemory.
Import Qz357a Qz32a3 Qz3560 Qz356a Qz329b Qz329d Qz436.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1d Qz19d Qz1a3 Qz50 Qz1 Qz3a5 Qz249 Qz1740 Qz18b8 Qz18bb Qz18bc Qzd6b Qzf0b Qzd77 Qzd68 Qz4b8 Qz4d6 Qzd62 Qz156d Qz1551 Qz1757 Qz1552 Qz1599 Qzd5c Qzd63 Qzd54 Qzd64 Qz39b Qzde9 Qz162 Qz7e Qz9ec Qzd57 Qzdb Qz184e Qz173e Qzcef Qz2a3 Qz14f7.
Import Qz1822 Qz46 Qz6b7 Qz9ff Qz22 Qz19b.
Import Qz17 Qz2ff Qz1a2 Qz4b Qz630.
Import Qz18bd Qz18a9.
Import Qz67b Qz13e7.
Open Scope N_scope.


Import Qz357b Qz3385 Qz3384 Qz33a5 Qz260e Qz33a8.
Import Qz3 Qz18be Qz18f5 Qz18f6 Qz514 Qz4cf Qz18a3 Qz2f0 Qz2b2 Qz3a4 Qz3a3 Qz6d6 Qz4be Qz1559 Qzd88.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.


Import Qz35f6 Qz365a Qz3380 Qz3650 Qz3652 Qz329b Qz7e Qz50 Qz2ff.
Import Qz329a Qz3140 Qz18a0 Qz189c Qzd57.
Import Qz2dac.
Import Qz365b.
Definition creation_watch (msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=
contained_word msg 176 a \/
(w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n packet /\
exists b len,owns b len /\contained_word b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1d.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->
creation_cache route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
(let cold:=fun s=>creation_cache s bs pl rows n bo arr tx log buf msg fence first in
let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in
(forall ls rt mid val,let en:=set_locals ls(dec_clock route) in
Qz7e.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
reached create_branch route (function_body guestFn_account_deployable)en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->registered en ->cold en ->exit en ->
(nonce_fee tx log fence mid /\creation_journal_seed mid bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid /\caller_table_links mid /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first /\cold mid /\exit mid /\(forall w q,live_cache mid w q ->live_cache route w q)) /\
(forall en mid val,reached create_branch route (function_body guestFn_process_create_message)en ->
evaluate(function_body guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->has_word en(strlit "msg")msg ->
registered en ->cold en ->exit en ->(forall w q,live_cache en w q ->live_cache route w q) ->(nonce_fee tx log fence en /\creation_journal_seed en bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->caller_table_links en ->payment_bag en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->
entry_cache start last bs arr.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init (Deploy & Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s /\creation_cache s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v)
by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,state_frame v=state_frame u ->Q0 u ->Q0 v).
{ intros u v E (T & C);split.
- exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,live_cache s w q ->live_cache route w q) /\Q0 s /\(nonce_fee tx log fence s /\creation_journal_seed s bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,state_frame v=state_frame u ->Q u ->Q v).
{ intros u v E (Back & T & (Fees & J & Same) & Ln & w & kb & X & Pack).
split.
{ intros a q Z;exact(Back a q (live_cache_same v u a q Z (f_equal memory_globals (eq_sym E))
(f_equal memaddrs (eq_sym E))(f_equal be (eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal (@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj (F0 u v E T)(conj (conj (nonce_fee_frame _ _ _ u v E Fees)(conj (creation_journal_seed_frame u v bs tx log msg fence first owns E J) SameV))(conj (caller_table_links_frame u v E Ln) _))).
exists w,kb,X;exact(store_bundle_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached Qz1d.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
enough(Final:P last).
{ destruct Final as(world & item & kept & bytes & _ & _ & _ & _ & W & A & L & G & B & T).
exact(runtime_entry_cache start last bs arr tx msg fence first world item kept W A L G T
(fun b len Seg Late=>proj2(B b len Seg Late))). }
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+ intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia)
(proj1(F0 route en eq_refl (conj Reg Cold))) (proj2(F0 route en eq_refl (conj Reg Cold))) Live)as(J & R & Ln & Bag & C & L & Back).
refine(conj L(conj (conj Back(conj (conj R C)(conj J(conj Ln Bag)))) _)).
refine(global_word_after _ en z _ (strlit "evm_empty") _ Ex).
exact(installed_frame_words input ctxt s0 k _ _ en(strlit "evm_empty") D
(reached_trans _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+ intros en z v To Ex T Name (Back & (R & C) & J & Ln & Bag) Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg) R C Live Back J Ln Bag).
+ intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To) Output Room (or_intror(conj eq_refl E)) Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To) Output Room (or_introl eq_refl) Ex Live).
Qed.
End Qz365c.

Module Qz365d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import Qz441 Qz1cb6 Qzd62 Qz3 Qz2f5 Qz2d73 Qz18f8 Qz2d72 Qz437 Qz2f4 Qz436 Qz22 Qz99a Qzea5 Qz891 Qz43a Qz17 Qz9e3 Qz3a5 Qz60f Qz62f Qz43c Qz19d Qz7e Qz12f9 Qz3157 Qz3166 Qz3060 Qz3030 Qz10aa Qz3115 Qz18be Qz1a3 Qz890 Qz5 Qz1d Qz434 Qz189c Qzaea.
Import Qz3168.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition deploy_getter_obs(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account") |_=>false end.
Example deploy_getter_obs_tables:
forallb(excluded_entry deploy_getter_obs arena_family)(functions guestAst)=true /\
forallb(excluded_entry deploy_getter_obs init_only)(functions guestAst)=true /\
deploy_getter_obs Qz1d.entry_call=false /\deploy_getter_obs(Seq first_initializer after_mem_init)=false /\
excludes_site deploy_getter_obs init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem root_deploy_bundle input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_account_deployable)s msg packet ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->caller_table_links s ->creation_journal_names s log ->
creation_deploy_operand s bs tx msg fence first owns ->creation_placement s msg ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Sponge Links (J & _)
((key & extra & Name & Group & Query) & Cell) Placement Seed.
pose proof Seed as(_ & item & address & L & Place & Gaps & JGap & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(attempt_table_bounds input ctxt s0 k st _ s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Init Path RM J)as(High & Order & _ & Before & After & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key (Cell key Name))as(Al & Low).
pose proof(owned_created_key s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1 & T2 & T3 & T4 & T5).
assert(Ob:deploy_getter_obs(function_body guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(paired_source_arena deploy_getter_obs start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M (Qz437.declaration_base _ _ _ D) U P Ob (reached_trans _ _ _ _ _ _ Wrapper Later) ltac:(lia))
as(top & fp & sp & (_ & Fp & Sp) & (_ & _ & B1 & B2 & _)).
exact(ordinary_deploy_bundle X ws kb initialized_attempt_tail st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia) Sponge Order Name Key Ix Seed).
Qed.
End Qz365d.

Module Qz365e.
Import Qz1cba Qz21b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import Qz441 Qz1cb6 Qzd62 Qz3 Qz2f5 Qz2d73 Qz18f8 Qz2d72 Qz437 Qz2f4 Qz436 Qz22 Qz99a Qzea5 Qz891 Qz43a Qz17 Qz9e3 Qz3a5 Qz60f Qz62f Qz43c Qz19d Qz7e Qz12f9 Qz3157 Qz3166 Qz3060 Qz3030 Qz10aa Qz3115 Qz18be Qz1a3 Qz890 Qz5 Qz1d Qz434 Qz189c Qzaea.
Import Qz3168.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz21c2 Qz1cba Qz1f40 Qz21b1 Qzd62 Qz1a85 Qz1f52 Qz50 Qz2e71 Qz30f3 Qz30ef Qz313c Qz1b90 Qz162.
Open Scope N_scope.


Import Qz313d Qz329b Qz3385 Qz3380 Qz1eef Qz1a59 Qzf0b Qz9fd Qz67b Qz9ec Qzd57 Qz18bb.

Import Qz365d Qz313e Qz1cc4 Qz2192 Qzd6b Qz329a.

Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_account_deployable)s msg packet ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->caller_table_links s ->creation_journal_names s log ->
creation_deploy_operand s bs tx msg fence first owns ->creation_placement s msg ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall stop:word 64,
runtime_tables_owning t bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start s bs arr tx msg fence first packet ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
(forall v q,live_cache t v q ->live_cache s v q).
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Sponge Links (J & _)
((key & extra & Name & Group & Query) & Cell) Placement Seed.
pose proof Seed as(_ & item & address & L & Place & Gaps & JGap & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(attempt_table_bounds input ctxt s0 k st _ s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Init Path RM J)as(High & Order & _ & Before & After & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key (Cell key Name))as(Al & Low).
pose proof(owned_created_key s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1 & T2 & T3 & T4 & T5).
assert(Ob:deploy_getter_obs(function_body guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(paired_source_arena deploy_getter_obs start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M (Qz437.declaration_base _ _ _ D) U P Ob (reached_trans _ _ _ _ _ _ Wrapper Later) ltac:(lia))
as(top & fp & sp & (_ & Fp & Sp) & (_ & _ & B1 & B2 & _)).
intros stop Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws (fst stamp) world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(deploy_bundle stamp X ws kb initialized_attempt_tail st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia) Sponge Order Name Key Ix Pin)
as Post.
split;[exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(cache_owns t ws (fst stamp) kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws (fst stamp) Z (proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/cache_ownership ws (fst stamp) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj Work(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qz365e.

Module Qz365f.
Import Qz1cba Qz21b1.
Import Qz30d3.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz3 Qz1 Qz2d72 Qzd68 Qz436 Qz1757 Qz60f Qz67e Qz7e Qz329a Qz30d5 Qz18be Qzf0b Qz5 Qz1d Qz1830 Qz189c.
Import Qz30d6 Qz17 Qz22 Qz2ff.
Import Qz18d3 Qz18d1 Qzd0d Qzd19 Qz18d0 Qz1a3 Qz31f Qz19d Qz46 Qzdb Qz18ed Qz18a4 Qz67b Qz162.
Import Qz365d Qz2d73 Qz18f8 Qz3115.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Import Qz365e Qz329b Qz3385 Qz2640.
Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) en mid val packet stop:
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
creation_deploy_operand en bs tx msg fence first owns ->
creation_journal_names en log ->creation_placement en msg ->
wrapper_packet_origin start lower (function_body guestFn_account_deployable) en msg packet ->
reached Qz1d.entry_call start (function_body guestFn_account_deployable) en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->caller_table_links en ->payment_bag en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
registered mid /\caller_table_links mid /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first /\
creation_cache mid bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start mid bs arr tx msg fence first packet /\
(forall v q,live_cache mid v q ->live_cache en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key & extra & Addr & Gr & Operand) & _).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Protect:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)
by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop x len ->wide x len)
by(intros x len [R|R];left;[left;now apply Included|now right]).
assert(Out:caller_table_links mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(payment_observed_links _ (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
(fun q=>q=a) D U P Nib Sponge Pl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin) Root Run Time Room Sub ltac:(intros q ->;lia) _
(payment_deploy_setters _ (or_introl eq_refl) en lower bs tx msg fence first wide key (path_mapped _ _ _ _ M Root)
ltac:(apply Protect;left;left;left;auto) ltac:(apply Protect;left;right;auto) Addr Operand) (conj Gr (proj2 Init)) Links).
split.
- refine(creation_read_setters _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root) Sub _ (ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold contained_word;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros q ->;pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Out as(Ln & (Wide & Reg) & _).
pose proof(runtime_subset mid bs tx msg fence first owns wide Wide (fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world & kb & X & Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia) Links Journal OperandSeed Placement Old stop Tables
(or_intror(conj eq_refl eq_refl)) Fit Prior)as(Bundle & Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.
End Qz365f.

Module Qz3660.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qz3 Qz1 Qz18b1 Qz17 Qz1c87 Qz2ff Qz7e Qz50 Qz1a74 Qz18a4 Qz18a9 Qz189c.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Definition payment_nonce_sites :=
(forall en z v,reached body entry (function_body guestFn_get_account) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->caller_table_links en ->
creation_cold_rows z tx fence /\ reg z /\ caller_table_links z) /\
(forall en z v,reached body entry (function_body guestFn_modify_state_commit) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return v),z) ->caller_table_links en ->
reg z /\caller_table_links z).
Theorem payment_nonce_return:
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->creation_cold_rows entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->caller_table_links entry ->
payment_nonce_sites ->reg last /\caller_table_links last.
Proof.
intros M Run Init Cold Owned Room Links (Read & Commit).
set(P:=fun s:state 64 F=>reg s /\caller_table_links s).
assert(SameP:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s t E W). }
refine(returning_increment_nonce_to entry last ret (fun s=>creation_cold_rows s tx fence /\P s) P M
(conj Cold(conj Init Links)) _ _ _ _ _ _ Run).
- intros s t E (C & R);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|exact(SameP s t E R)].
- exact SameP.
- intros en z v At Arg (C & R & W) Ev;exact(Read en z v At Arg R C Ev W).
- intros pre _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros pre updated h top At (C & R & W) Frame Names.
split;[exact(creation_cold_heap pre updated bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
exact(payment_runtime_frame pre updated bs tx msg fence first owns h top (proj1 R) Frame W).
- intros en z v At Arg (C & R & W) Ev;exact(Commit en z v At Arg R C Ev W).
Qed.
End Nonce.
End Qz3660.

Module Qz3661.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qz18a0 Qz2f9 Qz3 Qz1 Qz18b1 Qz17 Qz2d7a Qz4d0 Qz2026 Qz1686 Qz67e Qz7e Qz3660 Qz18a4 Qz18a9 Qz18bb Qz5 Qz189c.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s o:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition payment_nonce_children:=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qz4d0.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
payment_nonce_sites en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide.
Theorem payment_nonce_call (s t:state 64 F):
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qz4d0.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->caller_table_links s ->
payment_nonce_children ->evaluate(call,s)=(None,t) ->
reg t owns /\caller_table_links t.
Proof.
intros call M At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Owned Room Links Children Ev.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qz4d0.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(payment_nonce_return en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide
M Execute Ren Cold (or_introl Owned) Room (caller_table_links_frame s en eq_refl Links)
(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold))as(Final & L).
pose proof(registered_message_frame fin (set_locals(locals s)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
split;[exact(conj(runtime_table_restriction _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|
exact(caller_table_links_frame fin (set_locals(locals s)fin) eq_refl L)].
Qed.
End Nonce.
End Qz3661.

Module Qz3662.
Import Qz30d3.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd6b Qzd62 Qz3 Qz18f8 Qz2d7d Qzd68 Qz436 Qz22 Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz30d5 Qz30d6 Qz3661 Qz3348 Qz18f3 Qz18be Qz18ee Qz1a3 Qz1d Qz1830.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guestAst.
Theorem payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->protected b len) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
wrapper_packet_origin start lower (function_body guestFn_process_create_message) en msg packet ->
reached Qz1d.entry_call start (function_body guestFn_process_create_message) en ->w2n msg+176<=w2n packet ->
payment_nonce_children en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold.
assert(Sub:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len B;left;exact(Protect b len B)).
split.
2:{ intros u z value Visit Arg R C Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
exact(proj2(payment_nonce_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query Sub Room
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev Links)). }
intros getter z value GAt Arg R ColdG Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
assert(FromPacket:wrapper_packet_origin start lower (function_body guestFn_get_account) getter msg packet).
{ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun _=>False) getter z value key D U P Nib Sponge Bl Arr Floor FromPacket To Ev ltac:(lia) Room
(fun _ E=>False_rect _ E) Sub (fun _ E=>False_rect _ E) (Arg key Key) Query R ColdG)as(After & Final & _).
split;[exact After|split;[exact Final|]].
exact(proj2(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide getter z value
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D FromPacket) To Ev ltac:(lia) Room Sub (ex_intro _ key(conj (Arg key Key) Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) getter lower bs tx msg fence first wide key (path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) (Arg key Key) Query) R Links)).
Qed.
End Qz3662.

Module Qz3663.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3057 Qz2f9 Qz22b1 Qz2416 Qzd62 Qzdb Qz3 Qz1 Qz2ef3 Qz18f8 Qz2d72 Qz2d75 Qz18c1 Qz1853 Qz436 Qz22 Qzd57 Qz191 Qz17 Qz4d0 Qz4d1 Qz3a5 Qz2ff Qz60f Qz2026 Qz1686 Qz7e Qz3158 Qz3167 Qz3140 Qz3060 Qz3030 Qz10aa Qz3115 Qz313b Qz2dac Qz18be Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz189c.
Import Qz3168.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz313f Qz313e.
Import Qzd6b Qz18bb Qz335c Qz2d8b Qz2d72 Qz67b Qzd62.
Import Qz3661 Qz3662 Qz1830 Qz436 Qz18f8.
Import Qz18a4 Qzf0b Qz1757 Qzd68 Qz162 Qz18a9 Qz50 Qz18a0.
Theorem creation_prefix_registered input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached Qz1d.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->state_frame call=state_frame s ->
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
reg entry ->reg call /\caller_table_links call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Protect Bounds Origin Root Room Msg
((Storage & Key) & Names & _) Links Path Cut Frame reg Init.
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct(cleared_creation_prefix entry s msg tx fence M Msg (proj1 Storage) Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18c1.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
assert(Packet:owns packet (w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:reg z).
{ pose proof(proj1 Init)as(h & a & b & c & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Packet Room _ _ _).
- constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(mark_creation_target_keeps_query entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute)as(Cold & NamedKey & KeptKey & Rt & Keep).
pose proof(payment_mark_call entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute (caller_table_links_data entry z Data Dom Byte Links))as Lt.
destruct(payment_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns marked s
(path_mapped _ _ _ _ M AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _)) Cut
(conj NamedKey(conj KeptKey(Cold Storage))) Rt Packet Room Lt
(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first entry packet stop owns
D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room) Inc)as(Rs & Ls).
exact(conj(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)
(caller_table_links_frame s call Frame Ls)).
Qed.
End Qz3663.

Module Qz3664.
Import Qz1cba Qz21b1.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3057 Qz2f9 Qz22b1 Qz2416 Qzd62 Qzdb Qz3 Qz1 Qz2ef3 Qz18f8 Qz2d72 Qz2d75 Qz18c1 Qz1853 Qz436 Qz22 Qzd57 Qz191 Qz17 Qz4d0 Qz4d1 Qz3a5 Qz2ff Qz60f Qz2026 Qz1686 Qz7e Qz3158 Qz3167 Qz3140 Qz3060 Qz3030 Qz10aa Qz3115 Qz313b Qz2dac Qz18be Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz189c.
Import Qz3168.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz313f Qz313e.
Theorem pinned_creation_prefix stamp input ctxt initial k lower (entry s:S) msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
pinned_bundle stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
pinned_bundle stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P (site & l & v & Seen & Bound & _ & _ & _ & _ & Later) Msg
(((Storage & _) & Key) & Names & _ & _ & Place & _) Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(wrapper_after_attempt_init start _ (proj1 Map) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Wrapper) Later)as M.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18c1.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(creation_key_data entry z bs tx msg fence first owns Data Dom Byte Key)as(key & extra & Field & Gr & Operand).
assert(Target:gas_cell entry msg 32=Word key)by(unfold gas_cell in *;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al & Low).
pose proof(owned_created_key z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:pinned_bundle stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(pinned_operand stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_ & item & address & L & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(caller_table_links_data entry z Data Dom Byte Links)as W.
pose proof(receipt_lookup_indexes z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(W bs tx B T)as(Order & Fields & _).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(plain_call_none z marked _ _ Execute)as(pc & ls & sh & rv & fin & (args & Actual & Lookup & Tick) & Body & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock z))in *.
destruct(prelude_frame_tables z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te & Ke).
pose proof(creation_mark_bundle stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(resident_mark_created en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf & Keep & _).
pose proof(created_key_keep en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in *.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(plain_call_none m s _ _ Inc)as(b & ll & rt & value & last & Enter & Call & _ & ->).
pose proof Enter as(vs & Act & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(w & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as <-.
set(u:=set_locals ll(dec_clock m))in *.
assert(V:reached creation_body entry (function_body guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(prelude_frame_tables fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu & Ku).
pose proof(proj1(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) V Names))as J.
apply(pinned_frame stamp last (set_locals(locals m)last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(attempt_nonce_bundle stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init (reached_trans _ _ _ _ _ _ Route V) U P Mm Tu Arg (or_intror Ku) J Sponge Call Cut
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qz50 Qz21b1 Qz313d Qz329b Qz3385 Qz3380 Qz1eef Qz1a59 Qzf0b Qz9fd Qz67b Qz9ec Qzd57 Qz18bb.

Import Qz365d Qz313e Qz1cc4 Qz2192 Qzd6b Qz329a.


(* At the actual process_message binding the prefix has kept the same
   cache instance, even though its account rows may have changed. *)
Theorem creation_prefix_caches input ctxt initial k lower (entry s call:S) msg packet bs pl rows n bo arr tx log buf fence first owns (stop:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
state_frame call=state_frame s ->
payment_bag entry bs pl rows n bo arr tx log buf msg fence first ->
runtime_tables_owning call bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start entry bs arr tx msg fence first packet ->
payment_bag call bs pl rows n bo arr tx log buf msg fence first /\
creation_cache call bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start call bs arr tx msg fence first packet /\
(forall v q,live_cache call v q ->live_cache entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E
(ws & kb & X & Old) Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws (fst stamp) world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X
D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(cache_owns call ws (fst stamp) kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws (fst stamp) Z (proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/cache_ownership ws (fst stamp) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj OldWork(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations call bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qz3664.

Module Qz3665.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3057 Qz2f9 Qz22b1 Qz2416 Qzd62 Qzdb Qz3 Qz1 Qz2ef3 Qz18f8 Qz2d72 Qz2d75 Qz18c1 Qz1853 Qz436 Qz22 Qzd57 Qz191 Qz17 Qz4d0 Qz4d1 Qz3a5 Qz2ff Qz60f Qz2026 Qz1686 Qz7e Qz3158 Qz3167 Qz3140 Qz3060 Qz3030 Qz10aa Qz3115 Qz313b Qz2dac Qz18be Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz189c.
Import Qz3168.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz313f Qz313e.
Import Qz335c.
Import Qz3661 Qz3662.
Import Qz1757 Qz162 Qz18a9 Qz18a0.
Import Qzd6b Qzd62 Qzdb Qz3 Qz1 Qz2d71 Qz18f8 Qz2d72 Qz2d8b Qz2d7d Qz2d8a Qz437 Qzd68 Qz436 Qz46 Qz22 Qzd57 Qz17 Qz2d7a Qz1e2a Qz2ff Qz60f Qz2026 Qz2daa Qz67e Qz7e Qz9ff Qz50 Qz51 Qz18f3 Qz2d89 Qz2dac Qz2d80 Qz18a4 Qz1e72 Qz2d7b Qz18be Qz18bb Qz18ee Qz2d7e Qz1a3 Qzf0b Qz67b Qzd2f Qz1d Qz9ec Qz1830.
Import Qz191 Qz4d1 Qz4d0.
Import Qz3391 Qz2d9d Qz2dab Qzde9 Qz1793 Qz2d73.
Theorem creation_transfer_origin input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached Qz1d.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->state_frame call=state_frame s ->
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
reg entry ->forall (after:S) hp child,table_heap_frame call after hp hp ->
gas_cell after child 112=Word msg ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
runtime_tables_owning after bs tx msg fence first wide /\
gas_cell after msg 8=Word fence /\gas_cell after fence 152=Word(n2w 0) /\
gas_cell after msg 24=Word(n2w 0) /\creation_placement after msg /\
transfer_fields after msg tx fence child wide /\
(forall a,contained_word msg 176 a ->memory after a=memory entry a) /\
(forall b len a,owns b len ->contained_word b len a ->
w2n log+journal_bytes<=w2n a ->w2n a+8<=w2n packet ->memory after a=memory entry a).
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds Origin Root Room Msg
((Storage & Key) & Names & Env & Zero & Loc & Sender) Links Path Cut Frame reg Init after hp child HF Link.
destruct Key as(target & previous & TargetCell & Gr & Operand).
destruct(sender_and_operand entry bs tx msg fence first owns previous target Gr Operand Sender)
as(key_region & sender & TargetTables & TargetQuery & SenderCell & SenderQuery).
set(protected:=fun b len=>owns b len \/key_region b len).
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len)
by(intros b len H;left;apply Included;exact H).
set(fields:=fun a=>environment_word msg fence a \/contained_word msg 176 a).
set(seen:=fun a=>fields a \/ (w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n packet /\
exists b len,owns b len /\contained_word b len a)).
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(FieldSpan:forall a,fields a ->w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [Field|Field];[exact(environment_word_bounds entry msg fence a (proj1 Env) Field)|unfold contained_word in Field;lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|[Lo [Hi _]]];[pose proof(FieldSpan a W)|];unfold creation_journal_bounds in Bounds;lia).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|[Lo [Hi _]]];[pose proof(FieldSpan a W)|];unfold creation_journal_bounds in Bounds;lia).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a [Fields|[Lo _]];[pose proof(FieldSpan a Fields)|];unfold creation_journal_bounds in Bounds;lia. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\contained_word b len a).
{ intros a [Fields|(_ & _ & b & len & R & C)];[|exists b,len;exact(conj(or_introl R)C)].
exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia]. }
assert(BroadKey:creation_key_at_route entry bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction entry bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Nonce:creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen (fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as InnerPath.
destruct(creation_journal_reached (function_body guestFn_process_create_message) entry _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) InnerPath Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
refine(registered_regular_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root InnerPath))(Arg key Key) Query _ Room _ AwaySeen
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as InnerPath.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root InnerPath) Ev ltac:(lia) Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ (Arg key Key) Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier InnerPath))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(cleared_creation_prefix entry s msg tx fence Me Msg (proj1 Storage) Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18c1.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:protected packet (w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h & a & b & c & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me (conj TargetTables(proj2 Init)) Packet Room _ _ _).
- constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(mark_creation_target_keeps_query entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Mz Rz BroadKey Data Dom Byte Named Execute)as(Cold & NamedKey & KeptKey & Rt & Keep).
destruct(marked_nonce_call_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen
marked s (fun st=>commit_rows st tx fence)
ltac:(intros u v E Q;change(commit_rows(state_frame v)tx fence);now rewrite E)
(path_mapped _ _ _ _ Me AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _)) Cut
(conj NamedKey(conj KeptKey(Cold Storage))) Rt Packet Room BeforeSeen Nonce Inc)as(Rows & Rs & K).
pose proof(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)as Rc.
assert(RowsC:commit_rows call tx fence)by(change(commit_rows(state_frame call)tx fence);now rewrite Frame).
pose proof(commit_rows_heap_frame call after bs tx msg fence first protected hp hp (proj1 Rc)
ltac:(apply Protect;left;left;left;right;right;right;right;right;auto) HF RowsC)as RowsA.
destruct HF as[H T A Span BG TG Domain Byte0 Older].
pose proof(proj1 Rc)as(h & os & fs & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Carry:forall a,seen a ->memory after a=memory entry a).
{ intros a W;rewrite Older by(pose proof(Fits _ _ Packet);pose proof(BeforeSeen a W);lia).
rewrite(f_equal (@memory _ _)Frame:memory call=memory s), (K _ W).
destruct(Saved a W)as(b & len & R & Fit);rewrite(Keep b len a R Fit).
now rewrite(f_equal fst Data:memory z=memory entry). }
exists protected;split;[intros b len I;left;exact I|].
split;[exact(reserved_tables_across_older_frame call after bs tx msg fence first hp hp protected (proj1 Rc) H T A Span BG TG Domain Byte0 Older)|].
pose proof(proj1 Env)as(_ & _ & E8 & E152).
assert(WordAt:forall i,i+8<=176 ->gas_cell after msg i=gas_cell entry msg i).
{ intros i Fit;unfold gas_cell;apply Carry;left;right;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(Addr:gas_cell after msg 32=Word target)by(rewrite WordAt by lia;exact TargetCell).
split;[unfold gas_cell;rewrite(Carry (msg+n2w 8)%w ltac:(unfold seen,fields,environment_word;tauto));exact E8|].
split;[unfold gas_cell;rewrite(Carry (fence+n2w 152)%w ltac:(unfold seen,fields,environment_word;tauto));exact E152|].
split;[rewrite WordAt by lia;exact Zero|].
split;[exact(creation_placement_keep entry after msg (WordAt 32 ltac:(lia)) Loc)|].
split;[|split].
2: { intros a W;apply Carry;left;right;exact W. }
2: { intros b len a R C Lo Hi;apply Carry;right;split;[exact Lo|split;[exact Hi|now exists b,len]]. }
refine(conj RowsA(conj Link(conj _ (ex_intro _ target(conj Addr TargetQuery))))).
exists sender;split;[rewrite WordAt by lia;exact SenderCell|exact SenderQuery].
Qed.
End Qz3665.

Module Qz3666.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz1757 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Open Scope N_scope.


Import Qz2b72 Qz1551 Qzde9.


Import Qzd57.
Definition creation_band (tx log:word 64)(owns:word 64->N->Prop)(a:word 64):=
w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n tx /\
exists b len,owns b len /\contained_word b len a.
End Qz3666.

Module Qz3667.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz1 Qze5 Qz46 Qzdb Qzd89 Qz9df Qzd8a Qzf3b Qz1a2 Qz7f Qz4d Qz4c Qz39b Qz2a0 Qz8c Qz9e1 Qz7e Qz19d Qz659.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz1589 Qzf3c Qzf3d Qzf3b Qzf3e Qze01 Qz38f Qzd8a Qz60f Qze5 Qz2a5 ProtectedGlobal Qz2f5 Qz659 Qz1 Qz2a0 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Import Qz158b Qz1e1c.
Lemma cleanup_saved_bank {F}(s t:state 64 F)child msg bank err rv:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
w2n(msg+n2w 48)%w<scratchStart ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->gas_cell t msg 48=Word bank.
Proof.
intros M Fr Ev Msg Bank Err Low Run.
set(a:=(msg+n2w 48)%w)in *;change(memory t a=Word bank).
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & Wu & _).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_heap_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_heap_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy;[exact Wu|apply(heap_away_child child a Fr Low);lia].
Qed.

(* Empty authorization lists leave the reservoir unchanged during
   preparation. The handler then writes its original value back. *)
Theorem matched_reservoir_words {F}(start h t:state 64 F) lower child msg rv keys:
forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)keys=true ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
saved_reservoir h h msg ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
(forall a,w2n a<scratchStart ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run (bank & Bank & Cell).
destruct(matched_handler_footprint start h t lower child msg rv keys Check M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
split;[exact Keys|].
intros a Low;destruct(classic(a=(msg+n2w 48)%w))as[->|Away];[|exact(Words a Low Away)].
change(gas_cell t msg 48=gas_cell h msg 48);rewrite Cell.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
refine(cleanup_saved_bank u t child msg bank err rv (mapped_preserved _ _ _ _ Call Mh) Fr _ _ _ _ Low Rest).
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
Qed.
End Qz3667.

Module Qz3668.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz1 Qze5 Qz46 Qzdb Qzd89 Qz9df Qzd8a Qzf3b Qz1a2 Qz7f Qz4d Qz4c Qz39b Qz2a0 Qz8c Qz9e1 Qz7e Qz19d Qz659.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz1589 Qzf3c Qzf3d Qzf3b Qzf3e Qze01 Qz38f Qzd8a Qz60f Qze5 Qz2a5 ProtectedGlobal Qz2f5 Qz659 Qz1 Qz2a0 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Import Qz158b Qz1e1c.
Import Qz3667 Qzde9 Qz4b Qz162 Qz13e7 Qz260.
Import alignment.
Import ListNotations.

Definition reservoir_keys:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;
journal_key;strlit "journal";strlit "journal_cap";strlit "ws"].
Lemma reservoir_keys_checked:
forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)reservoir_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_reservoir_heap {F}(start h t:state 64 F) lower child msg rv hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
saved_reservoir h h msg ->heap_ptr_at h hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_heap_frame h t hp hp /\
(forall k,List.In k reservoir_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k).
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Saved Ptr Al Max.
destruct(matched_reservoir_words start h t lower child msg rv reservoir_keys reservoir_keys_checked
M B U P At Time Fr Ev Msg Snap Run Saved)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|exact Keys].
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;right;left;reflexivity|apply Keys;right;right;left;reflexivity|exact Dom|exact Byte|].
intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End Qz3668.

Module Qz3669.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qze89 Qz1 Qz12c7 Qz22 Qz191 Qz17 Qz4d0 Qz2a3 Qz4d1 Qz9e0 Qz2ff Qz60f Qz1573 Qz7e Qz1a74 Qz18a4 Qz18a9 Qz1e19 Qz18be Qz1e18 Qz4b9 Qz1a3 Qz1d Qz9df Qzde9 Qz189c.
Import Qz30d8.
Import Qz26e9 Qz10aa Qz1cb6 Qz2f5 Qz3a5 Qz260e Qz260 Qz19d.
Open Scope N_scope.

Section Creation.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
Local Abbreviation linked s:=(reg s /\caller_table_links s).
Definition payment_creation_opened (start:state 64 F):=forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->
forall after last hp, table_heap_frame call after hp hp ->
(forall key,List.In key storage_globals ->FLOOKUP(globals after)key=FLOOKUP(globals call)key) ->reached creation_body entry process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1d.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")child ->has_word after(strlit "msg")msg ->
opened_child_layout after child ->captured_frame_packet after child ->gas_cell after child 112=panSem.Word msg ->
message_warm_handle after child msg ->linked after ->reg last ->creation_payment_fields after msg fence owns ->linked last.
Definition payment_creation_process :=
(forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->reg z ->creation_payment_fields call msg fence owns ->linked z).
End Creation.

Theorem payment_creation_open input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached Qz1d.entry_call start creation_body entry ->
owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
payment_creation_opened entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ->
payment_creation_process entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns.
Proof.
intros D start U P Origin0 Root0 PacketOwned MsgEnd Tail s ls rt frame mid Path At Enter en Name Run Cut ((Group & Catalog) & Links) FinalMid Fields.
pose proof(entry_reached creation_body entry create_route s (strlit "process_message") [Var Local(strlit "msg")] process_body ls rt At
ltac:(split;reflexivity) Enter)as VisitCall.
pose proof(reached_trans _ _ _ _ _ _ Root0 VisitCall)as Root.
assert(Origin:wrapper_packet_origin start lower process_body en msg packet).
{ destruct Origin0 as(o & l & r & A & B & C & T & L & H & V).
exists o,l,r;exact(conj A(conj B(conj C(conj T(conj L(conj H(reached_trans _ _ _ _ _ _ V VisitCall))))))). }
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(process_heap_after_open_jstor input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia) Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower process_child_tail after msg packet).
{ destruct Origin as(originSite & originLs & ret & R & E & V & T & Local & Heap & To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(After:registered_heap after bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog) PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(Storage:forall key,List.In key storage_globals ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try (apply Keys;cbn;tauto).
destruct Origin as(o & l & v & Seen & Bound & _ & _ & _ & _ & Next).
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals l(dec_clock o))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(reached_trans _ _ _ _ _ _ From Next)as Here.
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ after C (proj2 ws_pointer_after_init)
(reached_trans _ _ _ _ _ _ Here Visit)))
(eq_sym(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ en C (proj2 ws_pointer_after_init) Here)))). }
destruct(Tail s ls rt frame mid Path At Enter Name Run Cut (conj(conj Group Catalog)Links) after last hp Frame Storage (reached_trans _ _ _ _ _ _ VisitCall Visit) OriginAfter
(reached_trans _ _ _ _ _ _ Root Visit) Exec Time Cur Child Named Layout Saved Link
(Handles(runtime_access_handles en bs tx msg fence first owns Group))
(conj After(payment_runtime_frame en after bs tx msg fence first owns hp hp Group Frame Links))
(registered_message_frame mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Exit) FinalMid)
(creation_payment_open_frame en after msg fence owns hp Fields ltac:(lia) Frame))as(Final & L).
exact(conj(registered_message_frame last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Final)(caller_table_links_frame last mid Exit L)).
Qed.
End Qz3669.

Module Qz366a.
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
Import Qzd6b Qz18a0 Qzd62 Qzdb Qz3 Qz4ac Qz18f8 Qz1ce2 Qz1b61 Qz2d8f Qz12c7 Qzd68 Qz13ae Qz436 Qz46 Qze5 Qz2d9f Qz2da1 Qz13af Qz7f Qzdf8 Qzd8a Qz22 Qzd57 Qz2f0 Qz45b Qz17 Qz944 Qz6d1 Qz2ff Qz60f Qz2e4 Qz67e Qzd63 Qz945 Qz2ee Qz1177 Qz19d Qz31f Qz7e Qz2d9c Qz50 Qz1a74 Qz338b Qz338c Qz18f3 Qz18a4 Qz18a9 Qz1b30 Qz18be Qz2d9d Qz2d9e Qz1c44 Qz1a3 Qz5 Qz67b Qz1d Qz162 Qzde9 Qz13b2 Qz1a2 Qz1b2f Qz1830 Qz189c.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation startup:=(function_body guestFn_frame_start).
Local Opaque guest_table evaluate guestAst.
Local Example emitter_decl: FLOOKUP guest_table(strlit "emit_transfer_log")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:evm_quiet_fn(strlit "move_ether")=true /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.

Import HostMemory.
Import Qzf0b.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition startup_effects (Inv:T->Prop) (s:T) lower bs tx msg fence first owns:=
(forall p,reached startup s prologue p ->state_frame p=state_frame s ->
lower<=clock(snd(evaluate(prologue,p))) ->
forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
runtime_tables_owning z bs tx msg fence first owns ->Inv z) /\
(forall x ls z h top value,let en:=set_locals ls(dec_clock x)in
mapped en ->evaluate(emitter,en)=(Some(panSem.Return value),z) ->
table_heap_frame en z h top ->Inv x ->Inv z).

Theorem payment_transfers_closed input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz1d.entry_call start startup s ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst) ->
active_child s child ->frame_record child ->gas_cell s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s move en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->
(exists from,gas_cell s msg 16=Word from /\owned_query 20 owns from) ->
forall Inv,startup_effects Inv s lower bs tx msg fence first owns ->
payment_transfer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns Inv s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered (dst & Target & QD) Active Fr Link Away Geo Journal (rec & Cur & Low & Gap & FreshS) RowsStart (from & FromS & QF)
Inv (MoveInv & EmitInv) p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg Links Final IXold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:active_child p child)by(change(active_child(state_frame p)child);now rewrite Frame).
assert(LinkP:gas_cell p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p (Seq prologue_prefix prologue_dispatch)(prologue_entry p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p prologue_prefix(prologue_entry p msg))by(eapply reached_child;[exact Both|constructor]).
assert(From:gas_cell p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->scratch_order(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal (@globals _ _) Frame:globals p=globals s).
destruct(frame_start_caller_tail start s(proj1 M)Root)as(caller & Same & Path).
assert(Ordered:ordered_record_globals(globals s)).
{ change(ordered_record_globals(globals(state_frame s)));rewrite Same;destruct Path as[R|Ch].
- exact(timed_prepared_scratch_cap start caller(proj1 M)R).
- exact(ProofBatch0118.Qz2da1.reached_child_start_record_order start caller(proj1 M)Ch). }
destruct Ordered as(ptr & Name & fp & sp & Fp & Sp & RangeO);rewrite Cur in Name;injection Name as <-.
rewrite frame_slot_offset in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\(caller_table_links x ->caller_table_links z)).
{ clear IXold Final Links;clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(state_frame p)tx fence);now rewrite Frame).
assert(Dst:gas_cell p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Target)).
destruct(returning_transfer_fields p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> & Sender & Recipient).
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj1 transfer_quiet) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o & ls0 & rt0 & V & E & Ex & Cl & N & Hp & Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof(proj1 RegP)as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp RegP
(Sub _ _ (or_intror(conj eq_refl eq_refl))) Room F _ _);now rewrite G. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(commit_rows_heap_frame p en bs tx msg fence first owns h h (proj1 RegP) Protect F Rows)as RowsEn.
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
destruct(initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch high en z value from dst D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Room Range
Sub Covered Sender Recipient QF QD Away J Geo ltac:(unfold high;intros;lia)
(fun u v val key Read Ou Addr Operand Ru Body Time a Later=>
creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp
(reached_trans _ _ _ _ _ _ At Read)(Order a Later) ltac:(unfold high in Later;lia) Body Time Room Sub Addr Operand Ru)
RowsEn Full Run Cut)as(Rz & (_ & Hi) & Wa).
split;[exact Rz|split;[exact Hi|]].
intro Prev;exact(payment_move_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z value from dst D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Room Sub Sender Recipient QF QD J Geo RowsEn Full Run Cut (caller_table_links_frame x en eq_refl Prev)). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(registered_message_frame x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold creation_transfer_call in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;split.
+ exact(proj2(proj2(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)) Links).
+ exact(MoveInv p To Frame CutP site args x body ls rt r z Here Caller Enter Run Flow (proj1 Final)).
- apply bool_decide_spec in Emit;subst f.
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj2 transfer_quiet) Enter Run Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:fresh_logs_above p child floorA)by(change(fresh_logs_above(state_frame p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->calls_here q(strlit "emit_transfer_log")actual ->
fresh_logs_above u child floorA).
{ intros q u actual Path H;apply(fresh_log_fields_memory_frame p u child floorA Fr Fresh);intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(reached_trans _ _ _ _ _ _ Rp At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
assert(Sys:global_word en(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ Hit);change(global_word s0(strlit "vm_system_address")).
exact(install_word _ guestAst _ s0 false ltac:(discriminate) D ProofBatch0081.Qz1b61.system_word). }
pose proof(emitter_first_append_layout input ctxt s0 k p en child floorA D (proj1 M) Rp At Ap Fr (AtEmitter site x args Caller Here) Low)as Layout.
pose proof(proj1 Re)as(h & os & fs & warm & Ptr & Al & Max & _).
pose proof(transfer_log_older_words en z h value Me Sys Ptr Max Layout Run)as Words.
destruct(transfer_log_heap_frame en z emitter h value (or_introl eq_refl) Me Ptr Al Max Run Words)as(top & HF & Names & Ix).
split;[|exact(EmitInv x ls z h top value Me Run HF IXold)].
exact(payment_runtime_frame en z bs tx msg fence first owns h top (proj1 Re) HF (caller_table_links_frame x en eq_refl Links)).
Qed.
End Qz366a.

Module Qz366b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzd62 Qzdb Qz3 Qz18f8 Qz2da3 Qzd68 Qz13ae Qz436 Qz46 Qz22 Qzd57 Qz17 Qz2ff Qz60f Qz7e Qz30d8 Qz18f3 Qz1ce5 Qz18a4 Qz1e17 Qz18be Qz5 Qz67b Qz1d Qz1830.
Import Qz366a Qz338c Qz189c.
Import Qz1965.
Import Qz2da Qze5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition receipt_low (msg te a:word 64):=
creation_payment_field msg te a \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Definition receipt_high (child a:word 64):=
startup_observed_field child a \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w.

Lemma receipt_low_bound {F}(s:state 64 F)msg te owns a:
creation_payment_fields s msg te owns ->receipt_low msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros Seed [W|R];[exact(creation_payment_bounds s msg te owns a Seed W)|].
destruct(proj1(proj1 Seed))as(Cap & Gap & _).
change(w2n msg+176<=2952790016)in Cap.
destruct R as[->| ->];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma receipt_high_bound child rec a:frame_record child ->w2n rec+104<=w2n child ->
receipt_high child a ->handler_outside child rec a /\w2n child<=w2n a.
Proof.
intros Fr Gap [W|R];[exact(startup_field_offset child rec a Fr Gap W)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(O:forall j,j=168 \/j=176 ->handler_outside child rec (child+n2w j)%w /\w2n child<=w2n(child+n2w j)%w).
{ intros j J;split;[split|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;
repeat destruct In as[<-|In];try contradiction;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct R as[->| ->];apply O;auto.
Qed.

Theorem payment_creation_start_with input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let startup:=function_body guestFn_frame_start in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz1d.entry_call start startup s ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
creation_payment_fields s msg fence owns ->startup_geometry s child ->gas_cell s child 112=Word msg ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s (function_body guestFn_move_ether) en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->caller_table_links s ->
forall Inv,startup_frames Inv ->Inv s ->startup_effects Inv s lower bs tx msg fence first owns ->
reg t /\caller_table_links t /\Inv t /\
(forall a,receipt_low msg fence a \/receipt_high child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields
(Active & Fr & Empty & rec & Cur & Low & Gap) Link Geo Journal Logs Ready Run Cut R Links Inv Frames Initial Effects.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & Bt & Tf & Fm & Mf & _).
set(watch:=receipt_low msg fence).
assert(Watch104:watch(msg+n2w 104)%w)by(left;left;right;right;reflexivity).
assert(Range:forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet)by(intros a A0;pose proof(receipt_low_bound s msg fence owns a Fields A0);lia).
assert(Cover:forall a,watch a ->exists b len,owns b len /\contained_word b len a).
{ intros a A0;pose proof(receipt_low_bound s msg fence owns a Fields A0);exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|unfold contained_word;lia]. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a A0;pose proof(receipt_low_bound s msg fence owns a Fields A0);destruct Geo as(_ & Hgeo & B & A & _);lia. }
destruct Fields as((_ & Code) & _ & Target & _ & sender & Sender & Query & _).
pose proof(creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child
D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready
(ex_intro _ sender(ex_intro _ owns(conj Sender(conj Query(proj1 R))))))as Actions.
pose proof(payment_transfers_closed input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child
D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready
(ex_intro _ sender(conj Sender Query)))as Transfers.
set(both:=fun a=>watch a \/receipt_high child a).
assert(WithStack:creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns both s lower).
{ intros en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx)as((Rt & Keep) & Live).
split;[|exact Live];split;[exact Rt|].
intros a [W|Field];apply Keep;[left;exact W|right;exact(proj2(receipt_high_bound child rec a Fr Gap Field))]. }
refine(payment_start_observed bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns Inv s t child rec ret lower both
(or_introl Watch104) _ (path_mapped _ _ _ _ M Root) (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room
Active Fr Empty Cur Low Gap Code Link WithStack Frames Initial (Transfers Inv Effects) Run Cut R Links).
intros a [W|H];[left;exact(proj2(Range a W))|right;exact(proj1(receipt_high_bound child rec a Fr Gap H))].
Qed.

Theorem payment_creation_start input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let startup:=function_body guestFn_frame_start in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz1d.entry_call start startup s ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
creation_payment_fields s msg fence owns ->startup_geometry s child ->gas_cell s child 112=Word msg ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s (function_body guestFn_move_ether) en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->caller_table_links s ->
reg t /\caller_table_links t /\
(forall a,receipt_low msg fence a \/receipt_high child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields
Geometry Link Geo Journal Logs Ready Run Cut R Links.
destruct(payment_creation_start_with input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links
(fun _=>True) ltac:(split;intros;exact Logic.I) Logic.I ltac:(split;intros;exact Logic.I))as(Post & End & _ & Keep).
exact(conj Post(conj End Keep)).
Qed.
End Qz366b.

Module Qz366c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz13ae Qz965 Qz469 Qz322 Qze5 Qz2cb Qzdb Qz63 Qz5 Qz3.

Import Qz46 Qz13af Qz2029 Qz1e17.
Open Scope N_scope.

Definition creation_start_cells (fr rec a:word 64):=
w2n rec+104<=w2n a /\outside_fee_words fr a.

Lemma creation_start_packet {F}(s t:state 64 F)fr rec msg:
frame_record fr ->w2n rec+104<=w2n fr ->
fresh_logs_above s fr(rec+n2w 103)%w ->gas_cell s fr 112=Word msg ->
(forall a,creation_start_cells fr rec a ->memory t a=memory s a) ->
fresh_logs_above t fr(rec+n2w 103)%w /\gas_cell t fr 112=Word msg.
Proof.
intros Record Gap Logs Link Keep.
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_ & Top & _);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
split.
- apply(fresh_log_fields_memory_frame_bounded s t fr _ Record Logs).
intros a A Loc;apply Keep;split.
+ rewrite frame_slot_offset in A by lia;lia.
+ intros i I E;subst a;destruct Loc as[L|E].
* destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in L by lia;lia.
* apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- unfold gas_cell;rewrite Keep;[exact Link|].
split;[rewrite frame_slot_offset by lia;lia|exact(message_outside_fee_words fr Record)].
Qed.

Lemma creation_snapshot_packet {F}(s t:state 64 F)fr rec:
frame_record fr ->w2n rec+104<=w2n fr ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
snapshot_cells s t ->forall a,creation_start_cells fr rec a ->memory t a=memory s a.
Proof.
intros Record Gap Cur (_ & Keep) a (High & _).
apply(Keep rec Cur);intro E;subst a;rewrite frame_slot_offset in High by(pose proof(w2n_lt fr);lia);lia.
Qed.
End Qz366c.

Module Qz366d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf0a Qze5 Qz366b Qz366c Qz843 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma receipt_links_at_head {F}(after head:state 64 F) child rec msg te:
frame_record child ->w2n rec+104<=w2n child ->
child_message_links after child msg ->
(forall a,receipt_low msg te a ->memory head a=memory after a) ->
(forall a,receipt_high child a ->creation_start_cells child rec a ->memory head a=memory after a) ->
child_message_links head child msg.
Proof.
intros Fr Gap (A & B) Low High.
assert(Field:forall i,i=168 \/i=176 ->memory head (child+n2w i)%w=memory after (child+n2w i)%w).
{ intros i I.
assert(Slot:receipt_high child (child+n2w i)%w)by(right;destruct I as[->| ->];auto).
apply High;[exact Slot|].
destruct(receipt_high_bound child rec _ Fr Gap Slot)as((Outside & _) & Bound).
split;[lia|intros j J;apply Outside;cbn[List.In]in J|-*;tauto]. }
unfold child_message_links,load_table in *.
rewrite(Field 168(or_introl eq_refl)),(Field 176(or_intror eq_refl)),
(Low _ (or_intror(or_introl eq_refl))),(Low _ (or_intror(or_intror eq_refl)));auto.
Qed.
End Qz366d.

Module Qz366e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf0a Qzdb Qz1 Qzd91 Qz46 Qz22 Qz17 Qzf51 Qzdc9 Qz60f Qz19d Qz7e Qz843 Qz6d7 Qz46c Qz2c9 Qz4b9 Qz5 Qz1d Qz1a2.
Open Scope N_scope.
Import asm.
Import panLang.
Import SourceSemantics Parameters.
Import extra.

Local Opaque guestAst guest_table evaluate.
Theorem receipt_open_links input ctxt s0 k lower after child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_child_tail after ->lower<=clock after ->
has_word after(strlit "child")child ->has_word after(strlit "msg")msg ->
w2n msg+176<=scratchStart ->
(forall i,i=152 \/i=160 ->exists tab,gas_cell after msg i=panSem.Word tab /\w2n tab+88<=scratchStart) ->
child_message_links after child msg.
Proof.
intros D start U P At Time Child Msg Sized Tabs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_sole_parent _ _ _ _ _ (proj2(proj2 preparation_origins)) (proj1 M) At eq_refl)as(x & Open & Call).
pose proof(path_code _ _ (proj1 M) _ _ Open)as Cx.
change(child_run root_open x root_open_cont after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl L)as Bad;discriminate Bad end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
set(entry:=en)in *;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs & Args & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl Lookup)as ->.

unfold has_word in Child,Msg;cbn[set_var set_locals locals]in Child,Msg.
rewrite FLOOKUP_UPDATE in Child,Msg;injection Child as ->.
change(has_word x(strlit "msg")msg)in Msg.
lazymatch type of Body with evaluate(_,_)=(Some(panSem.Return _),?z)=>rename z into mid end.
change(lower<=clock mid)in Time.
change(child_message_links mid child msg).
destruct(opened_root_heap_words input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg Msg Sized)as(_ & Heap).
assert(Bound:forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart).
{ clear -Sized Tabs Heap;intros i I;destruct(Tabs i I)as(q & Slot & Fit).
change(gas_cell mid msg i=panSem.Word q)in Slot.
unfold gas_cell in Slot;rewrite Heap in Slot.
- unfold load_table;rewrite Slot;change(w2n q+32<=scratchStart);lia.
- rewrite frame_slot_offset by(assert(scratchStart<dimword 64)by reflexivity;lia);lia. }
destruct(opened_message_access_handles input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg _
Sized Msg (load_cell_word x msg 152) Bound)as((tab & _ & A & B) & K & _).
rewrite !load_cell_word in A,B;split;[injection A as A;injection B as B;exact(eq_trans A(eq_sym B))|exact K].
Qed.
End Qz366e.

Module Qz366f.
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
Import Qz993 Qzd6b Qz2a0 Qz1a92 Qz1efb Qz2333 Qz2334 Qz9b7 Qzd62 Qzdb Qz3 Qz1 Qz994 Qz436 Qz22 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz2ff Qz60f Qz7e Qz50 Qz2041 Qz1a3 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz9fd Qz1d Qz179f Qz6b0 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation S:=(state 64 F).
Local Abbreviation TK:=(fun x:S=>table_resident_key_at x tx 8 20).
Local Abbreviation BK:=(fun x:S=>table_resident_key_at x bs 72 20).
Variables (root:prog 64)(start:S).
Hypothesis Map:mapped start.
Variable P:S->Prop.
Hypothesis Frame:forall x y, RM x ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Tx:forall x y key, RM x ->RM y ->mapped x ->TK x key ->has_word x(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",x)=(None,y) ->P x ->P y.
Hypothesis Block:forall x y key v, RM x ->RM y ->mapped x ->BK x key ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Hypothesis Witness:forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->P x ->RM y /\P y.

Theorem pre_resident_optional (s t:S)key ret:
reached root start(function_body guestFn_get_pre_state_account_optional)s ->RM s ->
TK s key ->BK s key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t /\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj2 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_pre_state_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(resident_mark bs pl rows n bo arr tx log builder msg fence first P Tx s u key Tables Ms Phase B Addr Mark I)as(Ru & Ku & Bu & Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj2 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }

exact(resident_block bs pl rows n bo arr tx log builder msg fence first root start Map P Frame Block Witness u t key ret AtTail Ru Bu
(account_mark_keeps_bindings s u key Addr Mark) Tail Iu).
Qed.
End Account.

Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>runtime_tables_owning x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall (x y:S), (forall b len a,O b len ->contained_word b len a ->memory y a=memory x a) ->P x ->P y.

Theorem pre_resident_owner root (start s t:S)key ret:
mapped start ->reached root start(function_body guestFn_get_pre_state_account_optional)s ->RM s ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x /\P x ->RM y /\Own y /\P y) ->
Own s /\P s ->RM t /\Own t /\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(pre_resident_optional bs pl rows n bo arr tx log builder msg fence first root start Map
(fun x=>Own x /\P x) _ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E (O0 & I0);split;[exact(runtime_tables_frame x y bs tx msg fence first O E O0)|].
exact(Carry x y (fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_mark_read x y 8 "addr" tx (table_address row)addr
(proj1 M)Ts Slot A Mark)as(en & fin & rv & T & Arg & V & Entry & Body & Exit).
refine(owner_set bs tx msg fence first O BsR TxR MsgR P Carry x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_block_mark x y bs (table_address row) val (proj1 M) Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in A,Input;rewrite A in Input;injection Input as <-.
refine(owner_set bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.

Theorem pre_frozen {F} base root(start s t s0:state 64 F) key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_pre_state_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(pre_resident_owner bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR
(frozen owns base s0) (frozen_owned owns base s0) root start s t key ret Map Visit Tables Phase Block Addr Run _ (conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit (conj Rx Own) Read).
Qed.

Theorem pre_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
query_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=query_effect bs pl rows n bo arr tx log builder msg fence first).
pose proof(@query_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(pre_resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_pre_state_account_optional) s Ms (Q s) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run (query_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(query_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Be & _).
refine(query_from_words bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+ intro a;exact(owning_transaction_read_mark_owned x y bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R
(or_introl eq_refl)Mx A Mark tx 72 a (or_introl(or_intror(conj eq_refl eq_refl)))).
+ intros hp;exact(tx_mark_mutable x y bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) hp (Build_record_table 8 20 24 32)"addr" addr R
(or_introl eq_refl)Mx A Mark (or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(query_block_mark bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(query_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qz366f.

Module Qz3670.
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
Import Qzd6b Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz1a80 Qz20fd Qz1a87 Qz9b7 Qzdb Qz3 Qz2f5 Qz2a5 Qz1 Qz1a88 Qz1715 Qz1713 Qz16f4 Qz436 Qz1a85 Qz22 Qzd57 Qz186f Qz891 Qz260 Qz17 Qz946 Qz9e3 Qz1aa8 Qz1aad Qz2ff Qz60f Qz14f4 Qz390 Qz19d Qz7e Qz12f9 Qz366f Qz40a Qzc77 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma pre_optional_growth {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros C Init Run;refine(returning_marked_heap_floor _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem pre_optional_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
frozen (layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_pre_state_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(pre_frozen bs (function_body guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(pre_optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.

Lemma pre_optional_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_get_pre_state_account_optional,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_get_pre_state_account_optional)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem pre_optional_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
heap_ptr_at s hp ->mutable_cells s t tx hp ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(pre_optional_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(pre_optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(pre_optional_journal_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
Theorem pre_optional_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(pre_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(pre_optional_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H (Keep hp H)).
Qed.

Theorem root_pre_optional_cache input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz1d.entry_call start main sys ->
reached main sys(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l & r & Min & tab & _ & _ & _ & _ & Slot & Below & _).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold Qzdb.gas_cell in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz22.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_pre_state_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(Origin after_block_read en
(Qz1a3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O ws s t).
{ exact(pre_frozen ws (function_body guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(pre_optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_pre_state_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz3670.

Module Qz3671.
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
Import Qz2f9 Qz2a0 Qz2346 Qz20fd Qz2192 Qz253a Qz1d6e Qz3 Qz1 Qz250e Qz437 Qz436 Qz1a85 Qzd57 Qz891 Qz17 Qz946 Qz9e3 Qz195 Qz2ff Qz60f Qz60 Qz7e Qz12f9 Qz50 Qz3670 Qzc2c Qza12 Qz2041 Qz1a3 Qz5 Qzae9 Qz1d.
Open Scope N_scope.
Import ListNotations.
Local Example pre_decl_k:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_pre_state_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma get_pre_state_account_shape:function_body guestFn_get_pre_state_account=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem pre_getter_rows_placed input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first /\floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_pre_state_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Phase Block Addr Run Time.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (Pl & Rows);exact(conj(placed_frame_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(function_body guestFn_get_pre_state_account)s(function_body guestFn_get_pre_state_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_pre_state_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place & Cache) & Rows).
split.
- exact(root_pre_optional_cache input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key Tx Bs (Ad _ Addr) Cache Place).
- exact(pre_optional_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qz1a3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows). }
pose proof(reached_root (function_body guestFn_get_pre_state_account)s)as Visit.
rewrite get_pre_state_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ pre_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_pre_state_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place & Cache) & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & warm & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(cache_placed_slab b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(cache_prefix_heap_only b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span
(empty_globals b u (path_mapped _ _ _ _ Map Site) Empty) Dom By Keep). }
exact(rows_heap_step b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After).
Qed.
End Qz3671.

Module Qz3672.
Import Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import Qz1cb6 Qz22b1 Qzd62 Qz3 Qz2f5 Qz1 Qz436 Qz22 Qz99a Qzd57 Qzea5 Qz891 Qz17 Qz9e3 Qz3a5 Qz60f Qz19d Qz7e Qz12f9 Qz3060 Qz3671 Qz10aa Qz3115 Qz18be Qz1a3 Qz890 Qzf0b Qz5 Qz1d Qz9ec Qz189c Qzaea.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz313d Qz329b Qz3385 Qz3380 Qz1eef Qz1a59 Qzf0b Qz9fd Qz67b Qz9ec Qzd57 Qz18bb.

Import Qz365d Qz313e Qz1cc4 Qz2192 Qzd6b Qz329a.

Import Qz21b1.
Import Qz1cba.
Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet (stop:word 64) owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_get_pre_state_account)s msg packet ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links s ->
created_key s bs tx msg fence first key ->has_word s(strlit "addr")key ->
runtime_tables_owning t bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
payment_bag s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
payment_bag t bs pl rows n bo arr tx log buf msg fence first /\
(forall w q,live_cache t w q ->live_cache s w q).
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span
(ws & kb & X & _ & item & address & L & Place & Loc & JGap' & Empty & Rows & Sep)
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(live_cache_unique s ws item world old (proj1(proj2 Place)) Prior)as(Ew & Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links KeyGap)as Ix.
destruct(created_key_reads s bs tx msg fence first key Key (proj2(proj2 Ix)))as(Tx & Bl).
destruct(pre_getter_rows_placed input ctxt s0 k lower initialized_attempt_tail st s t bs pl rows n bo arr tx first log
(n2w 0) address (BuilderKeyBuffer buf) msg fence first (w2n tx) L key ret ws item kb D Origin M Init Path U P
(conj Place Rows) Before After Sponge Work Tx Bl Name Run Time)as(PlaceT & RowsT).
assert(Bag:payment_bag t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(runtime_subset t bs tx msg fence first _ owns Tables (fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _ (conj RowsT _))))).
+ intros b len Bad;contradiction.
+ intros q I b len c width [Bad|Zone] Seg;[contradiction|exact(Sep q I b len c width (or_intror Zone) Seg)]. }
destruct PlaceT as(Placed & Prefix).
pose proof(cache_owns t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q (proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj OldWork(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qz3672.

Module Qz3673.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz260e Qzdb Qz3 Qz2a5 Qz1 Qz2da7 Qz2da6 Qze5 Qzd8a Qzd57 Qz183 Qz17 Qz2ff Qze7a Qz4c6 Qz390 Qz7e Qz50 Qz3115 Qz3154 Qz5 Qz162.
Import Qz3168.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Import HostMemory.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Example after_read_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)after_creation_read)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma after_read_storage raised(s t:T)child ret bs pl rows n bo arr tx log buf msg fence first ws kb X:
frame_record child ->mapped s ->active_child s child ->
evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Fr M Ev Run Before After Old.
pose proof Old as((hp & os & fs & warm & H & A & Max & _) & _).
set(Q:=fun x:T=>heap_ptr_at x hp /\memaddrs x=memaddrs s /\be x=be s /\
forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(creation_after_read Q child Fr _ _ _ raised s t ret M (conj _ Ev) Run).
- intros x y _ E D B (P & Dom & Byte & K).
unfold Q,heap_ptr_at;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte K))).
- intros x (P & _);exists hp;auto.
- intros x y h _ [P S0 Al Span Bs Ts D B L] _ _ _ (P' & Dom & Byte & K).
unfold heap_ptr_at in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)_))).
intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(fun a _=>eq_refl)))). }
destruct End as(P & D & B & L).
refine(ordinary_world_bundle s t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
H P A (conj(N.le_refl _)Max) D B _ Before After (fun a _=>L a) Old).
intros k I;exact(full_globals_sound k _ (preserves_key_sound k 5) after_creation_read
(proj1(forallb_forall _ _)after_read_keys k I) s t _ (proj1 M) Run).
Qed.

Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

(* Separate the two possible writers so the fee proof can use the
   globals observed across the whole suffix. *)
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->state_frame v=state_frame u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->active_child u child ->
evaluate(after_creation_read,u)=(preparation_outcome raised rv,v) ->P v.

Theorem creation_dispatch_split raised(s t:T) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory _) _ pre_keeps_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
End Qz3673.

Module Qz3674.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Import Qz18cf Qz18d1 Qz9b7 Qz1543 Qz60f Qzd0d Qzd19 Qz186f Qz9e3 Qz436 Qz891 Qz18d2 Qz146f Qzcec Qz1830 Qz15f6 Qz944 Qz481 Qz484 Qz903 Qz45f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18d1 Qzd6b Qz9b7 Qzfd7 Qz29d Qzd62 Qz3 Qz4ac Qz1 Qz2d8d Qz2d7d Qz18ed Qz2d8f Qz2f4 Qzd68 Qz436 Qze5 Qz2d8e Qz46b Qzd8a Qz22 Qz99b Qz17 Qz9e3 Qz1965 Qz3a5 Qz18d2 Qz146f Qz2ff Qz60f Qz67e Qz1b1c Qzef9 Qz19d Qz7e Qz13bb Qz18e7 Qz18a4 Qz18be Qz1a3 Qz5 Qz1d Qz1e3b Qz1830 Qz4b.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Parameters.

Import Qz18be Qz30d3 Qz1d Qz19d Qz7e Qz17 Qz1a3 Qz50 Qz1 Qz3a5 Qz249 Qz1a2 Qz2ff Qz4b Qz22 Qz19b.
(* wrapper_packet_origin without its two facts about the return of the message
   call. Every lemma on the way to a driver head uses only the path. The two
   trivial slots keep the shape of the original. *)
Definition wrapper_packet_origin {F}(start:state 64 F)(lower:N) p (en:state 64 F) msg packet:=
exists site ls (ret:state 64 F),let entry:=set_locals ls(dec_clock site)in
reached Qz1d.entry_call start invoke_message site /\
Qz7e.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
(ret=ret /\ lower<=clock site /\
has_word entry(strlit "msg")msg /\heap_ptr_at entry packet /\reached message_wrapper entry p en).

Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->input_nibble_order start pl ->
exists nib,FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))as Later.
destruct(output_nibble_order input ctxt s0 k out p en D R Later)as(bs & nib & B & N & Fit).
exists nib;split;[exact N|apply (Bound nib);rewrite (output_descendant_nibble_origin input ctxt s0 k out en p D R Later) in N;exact N].
Qed.

Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(output_storage_key_binding input ctxt s0 k out p en D R
(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))).
Qed.

Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->under_output start root after.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R (reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End Qz3674.

Module Qz3675.
(* ReceiptTransferReadFrame for a message call that need not return: the packet origin is
   OpusRangePacketRoute.wrapper_packet_origin. *)
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d7b Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18f7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Import Qz3674.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import Qz3674.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qzd63 Qz18b1 Qz18ef Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz18d4 Qz18c0 Qz466 Qz461.
Import Qz18ee Qz18f3 Qz18af Qz9fd Qz9f7.
Local Opaque evaluate guest_table guestAst.

Import Qz2d9d Qz2d7d Qz18f3 Qz1e76 Qz2d7e.
Local Abbreviation getter:=(function_body guestFn_get_account).

Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en key world:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
w2n world<=w2n arr+128 ->w2n world<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1d.entry_call start getter en ->
(forall a,watch a ->w2n world<=w2n a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl)) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b & len & O & [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem transfer_read_frame (body:prog 64) world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1d.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Empty:read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns (fun _=>False) body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
body Checked (fun s=>commit_rows s tx fence /\W s) mid val _ _ _ Me Run Cut Empty Init (conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame (Q & Words).
split.
2:{ intros a Seen;rewrite <-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct (Before a Seen) as(b & len & O & [_ BoundA]).
destruct(proj1 Reg)as(h0 & os & fs & wm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
pose proof(Fit b len O);lia. }
exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 Reg) Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R ((S & h & Ptr & A) & Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R) a Seen)(Words a Seen)). }
destruct(creation_read_setter_rows body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R (conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(account_row_at_heap z bs tx msg fence first owns h top (proj1 Rz) H Az))].
- intros child x z v Kind To Ev End Reg (Q & Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\creation_account_row z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(account_row_at_heap z bs tx msg fence first owns h h0 (proj1 Rz) Top(proj2 Pair)))]. }
refine(regular_rows_older x z bs tx msg fence first owns h (proj1 Reg) Protect Ptr Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Qz3675.

Module Qz3676.
(* ReceiptTransferLeaf for a message call that need not return: the packet origin is
   OpusRangePacketRoute.wrapper_packet_origin. *)
Import Qz31f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.

Import Qz1e72 Qz18bb Qz1a59 Qz1cba Qz1eef Qz20dc Qz1f40 Qz1cb6 Qz3388 Qz329b Qz3385 Qz21b1 Qzc77 Qz2f5 Qz18f8 Qz1e76 Qz1915 Qzc31.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3675 Qz2d7d Qz18be Qz18e7 Qz22 Qz12f9 Qz1830 Qz60f Qz1d.
Import Qz3674.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Theorem transfer_leaf_cache input ctxt s0 k lower p (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start p s ->lower<=clock t ->
((p=commit /\creation_journal_names s log) \/ (p=getter /\wrapper_packet_origin start lower getter s msg packet)) ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
Live s ->commit_rows t tx fence /\Live t.
Proof.
intros D Start U P Root Time Kind M Addr (KeyFit & Query) Owned Room (BL & LB & BA & AT & AF) Rows Run
((Tables & Catalog) & (w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
assert(Q:owned_query 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b & len & O & C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).
assert(Sub:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len).
{ intros b len [B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len /\contained_word b len a).
{ intros a (_ & b & len & O & C & _);exists b,len;auto. }
assert(Post:commit_rows t tx fence /\
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\
forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> & J & Cap)|(-> & Origin)].
- exact(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret
M Addr Q Sub Room (fun a Seen=>or_intror(Cover a Seen))
ltac:(intros a (_ & _ & _ & _ & _ & Outside);exact Outside) BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap (conj Full Catalog) Rows Run).
- destruct Work as(Front & _ & _ & nib & Nib & Early).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w
D U P Order Front ltac:(lia) ltac:(lia) ltac:(lia) Origin Root (fun a Watch=>proj1 Watch) Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Order Front ltac:(lia) Origin Root Run Time Room Cover Sub
(ex_intro _ key(conj Addr Q)) Updates (conj Full Catalog) Rows). }
destruct Post as(Next & (New & Cat) & Keep).
split;[exact Next|].
pose proof New as(top & _ & _ & _ & After & Al & Limit & _).
destruct(returning_marked_heap_floor p s t (w2n h) ret (proj1 M) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity)
(ex_intro _ h(conj H(conj(N.le_refl _)Max))) Run)as(top' & Ptr & Grow & _).
unfold heap_ptr_at in After;rewrite After in Ptr;injection Ptr as <-.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t h top w item Ready Grow
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (p,s) (proj1 M) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) _ _ Run) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s h item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New)|exact Cat]|split].
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.
End Qz3676.

Module Qz3677.
(* ReceiptTransferPair for a message call that need not return: the packet origin is
   OpusRangePacketRoute.wrapper_packet_origin. *)
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzde9 Qz1793 Qz18a3 Qzf0b Qz1757 Qz1552 Qz13e7 Qz17 Qz5 Qz3 Qzed0 Qz155e Qz155c Qzd8e Qze5 Qz46 Qz2b2 Qz67b.
Open Scope N_scope.

Import Qz18a4 Qz51.
Import Qz1ec6 Qz50 Qz9ff Qz461 Qz31f Qz12c7 Qz7e Qz19d Qz1a3 Qz944 Qz945 Qz1a2 Qz2ff Qz162 Qz4b Qz1.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.

Import Qz338d Qz338e Qz3388 Qz3387 Qz329b Qz3385 Qz1247 Qz2ee.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3676 Qz1eb8 Qz1ec3 Qz2d9d Qz18f8 Qz1e76 Qz18be Qz60f Qz67e Qz1eef Qz1915 Qzd62 Qz1d.
Import Qz3674.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Strong s:=(commit_rows s tx fence /\Live s).
Definition move_seed (s:S):=
commit_rows s tx fence /\
exists sender recipient,has_word s(strlit "sender")sender /\has_word s(strlit "recipient")recipient /\
owned_query 20 owns sender /\owned_query 20 owns recipient.

Theorem transfer_seed_return input ctxt s0 k (en t:S) lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
(forall s,reached move en commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init (Rows & sender & recipient & Sender & Recipient & QS & QR).
set(R:=fun x:S=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu (Initial & Ru & Cold & Cache) Frame W Names Ix.
split.
{ destruct Cold as(world & item & _ & _ & _ & _ & Tables).
exact(commit_rows_heap_frame u v bs tx msg fence first _ h top Tables (or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) Frame Initial). }
split;[exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct Kind as[->| ->].
- destruct(transfer_getter_address en u sender recipient (proj1 M) At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
assert(Route:(b=commit /\creation_journal_names u log) \/ (b=getter /\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl (Journal _ At))].
destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower b u v key value D Start U P (reached_trans _ _ _ _ _ _ Root At) ltac:(lia)
Route (path_mapped _ _ _ _ M At) Addr Operand Owned Room Geo (proj1 State) Ex (proj2 State))as End.
apply(Intro v (mapped_preserved _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(transfer_workspace en t R ret M (Intro en M (conj Rows Init)) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj2 get_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj1 get_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.


Definition move_seeds (p:S) lower:=
forall site x args ls rt v y,
reached prologue p site x ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call x(strlit "move_ether")args move ls rt ->
reached prologue p move (set_locals ls(dec_clock x)) ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Live(set_locals ls(dec_clock x)) ->move_seed (set_locals ls(dec_clock x)).

Lemma move_writer_from_seeds input ctxt s0 k (p:S) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
move_seeds p lower ->cache_prologue_writer Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(B:b=move)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x y (strlit "move_ether") args move ls rt r C ltac:(vm_compute;reflexivity) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move (set_locals ls(dec_clock x)) msg packet).
{ destruct Origin as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P (reached_trans _ _ _ _ _ _ Root Visit) O
(fun s Path=>Journal s (reached_trans _ _ _ _ _ _ Visit Path)) Geo (path_mapped _ _ _ _ Mp Visit) Owned Room Run Time Init
(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End Qz3677.

Module Qz3678.
(* ReceiptMoveWorkspace with the journal counter among the kept globals. *)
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
Import Qz117d Qz123 Qz464 Qz2a0 Qzdb Qz3 Qz1 Qz1176 Qz17 Qzc43 Qz2ff Qz50 Qz51 Qz19d Qz7e Qz684 Qz5 Qz1181 Qz130 Qz162 Qzde9 Qz1a2 Qz117e Qz8c Qz4b.

Module Receiver.
Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem receiver_journal_workspace {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) ->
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
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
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
Import Qz1099.
Import Qz3 Qz1eb6 Qz1 Qz1eba Qz1eb9 Qzd57 Qz797 Qz191 Qz17 Qzdfe Qz2ff Qz321 Qz945 Qz51 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz9ec Qz6b7 Qz1a2.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qz109a Qz1eb7 Qz1180 Qz117f Qzde9 Qz162 Qz4b Qz12c7 Qz944 Qz45b.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qzd95 Qz50.
Local Opaque guest_table.
Theorem transfer_journal_workspace {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(Receiver.receiver_journal_workspace s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qz3678.

Module Qz3679.
(* An account transfer keeps the fee links and the untouched storage row. *)
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz972 Qz973 Qz6b5 Qz3 Qz1 Qz18ed Qz12c7 Qz17 Qz2ff Qz67e Qz945 Qz30d5 Qz1a7a Qz5 Qz6b0 Qz1a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18d1 Qz9b7 Qz13e7 Qz3 Qz2f5 Qz437 Qz436 Qz22 Qz17 Qz9e3 Qz60f Qz19d Qz7e Qz1a73 Qzc77 Qzf0b Qz5 Qz1d Qz18d0 Qz189c Qzd0d Qzd19.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import Qzd6b Qz18a0 Qz13e7 Qzd62 Qzdb Qz3 Qz18f1 Qz18f2 Qz1 Qz18af Qzd68 Qz46 Qzd57 Qz17 Qz2ff Qz67e Qz7e Qz1a73 Qz1a7a Qz18a4 Qz18f0 Qzddf Qz162 Qz889 Qz189c.
Import alignment.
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
Import Qzd6b Qz18a0 Qzd62 Qzdb Qz3 Qz1 Qz18af Qzd70 Qzd68 Qzd57 Qz17 Qz2ff Qz67e Qz7e Qz50 Qz51 Qz1a74 Qz3347 Qz18f3 Qz18a4 Qz18a9 Qz1e72 Qz162 Qzde9 Qz18f4 Qz189c Qz18ad.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzde9 Qz1793 Qz18a3 Qzf0b Qz1757 Qz1552 Qz13e7 Qz17 Qz5 Qz3 Qzed0 Qz155e Qz155c Qzd8e Qze5 Qz46 Qz2b2 Qz67b.
Import Qz18a4 Qz51.
Import Qz1ec6 Qz50 Qz9ff Qz461 Qz31f Qz12c7 Qz7e Qz19d Qz1a3 Qz944 Qz945 Qz1a2 Qz2ff Qz162 Qz4b Qz1.
Import panProps.
Import Qz338d Qz338e Qz3388 Qz3387 Qz329b Qz3385 Qz1247 Qz2ee.
Import HostMemory.
Import Qz1eb8 Qz1ec3 Qz2d9d Qz18f8 Qz1e76 Qz18be Qz60f Qz67e Qz1eef Qz1915 Qzd62 Qz1d.


Import Qz353f Qz35fa Qz35fb Qz3295 Qz35fc Qz3606 Qz3602 Qz3395 Qz3626 Qz3625 Qz360e Qzebd Qz1aab Qzdf9 Qz18a4 Qz30d6 Qz30d4 Qz3347 Qz3348 Qz18d1 Qz18e7.
Import Qz3674 Qz3675 Qz3676 Qz3677 Qz3678.
Import Qz942.
Import Qz1830.
Import Qz9ec.
Import Qz2d7d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Definition fee_rows (tx log fence:word 64)(s:T):=fee_links tx log s /\untouched_storage s tx fence.
Definition with_count rn (s:T):T:=set_globals (globals s |+(journal_key,ValWord rn)) s.

Lemma with_count_same rn (s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s |+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.

Lemma with_count_key rn (s:T) key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.

Lemma with_count_heap_frame rn (s t:T) hp top:
table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros [H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold heap_ptr_at in *;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.

Lemma with_count_tables rn (s:T) bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h & _ & _ & _ & Ptr & Al & Max & _).
refine(owning_heap_frame s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold heap_ptr_at;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.

Lemma fee_rows_growth (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros G Own [H E A Span B U D By W] Below Count (Fee & St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E (proj1 Span) B U D By
(fun a Bound _=>W a Bound) Below Count Fee St).
Qed.

Lemma counted_growth rn (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
fee_rows tx log fence(with_count rn s) ->fee_rows tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top (with_count_tables rn s _ _ _ _ _ _ G) Own (with_count_heap_frame rn s t hp top F) Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.

Lemma fee_rows_same (s t:T) bs tx log msg fence first owns:
w2n log+journal_bytes<=w2n tx ->runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros Below G Own Eq D B (Fee & St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.

(* Account reads leave the journal counter alone. *)
Local Definition read_calls:=Eval vm_compute in call_closure 5000 [](Qz942.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qz2f5.entry_ok journal_key read_member)(functions guestAst)=true /\
Qz2f5.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1d.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_ & rn & Count & _).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qz2f5.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qz2f5.run_keeps_key _ _ (proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(KeyOwn:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log journal_bytes)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite <-(with_count_same rn mid End).
refine(proj1(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter nonce_getter_checked (fun s=>fee_rows tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) en key pl
D U P Nib Sponge Bl Arr Floor Origin Root (fun _ E=>False_ind _ E) Sub (fun _ E=>False_ind _ E) Addr Operand) Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top (proj1 Reg) Region Frame Below Q).
- intros site f args x body ls rt r z -> Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(entry_reached getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
rewrite(with_count_same rn call (Counts _ _ Inside))in Q;destruct Q as(Fee & St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qz2f5.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)Inside)as(Kb & _).
rewrite(Qz2f5.run_keeps_key _ _ (proj1 read_count_check)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(read_set_destination getter en call (or_intror(or_introl eq_refl)) (proj1 Me) Inside)as(field & holder & dst & k0 & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
+ rewrite Ts in G;injection G as <-;pose proof(creation_read_key getter en call key k0 (or_intror(or_introl eq_refl)) (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v
(proj1 Reg) ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand]) TxOwn LogOwn Fee St).
+ rewrite Bs in G;injection G as <-;pose proof(creation_read_key getter en call key k0 (or_intror(or_introl eq_refl)) (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some true) account_index_table dst key (n2w 1) v
(proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand]) TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x (Counts _ _ At))in Q;destruct Q as(Fee & St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qz2f5.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At)as(Kb & _).
exact(Qz2f5.run_keeps_key _ _ (proj1 read_count_check)(child,x)(proj1 Mx) Kb _ _ Ev). }
rewrite(with_count_same rn z (eq_trans Zk (Counts _ _ At))).
pose proof(proj1 Reg)as(hp & os & fs & warm & Hp & Al & Hi & _).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(witness_word_kept x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(witness_word_kept_sr x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(returning_marked_heap_floor child x z(w2n hp)v (proj1 Mx) ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S0);apply andb_true_iff in A as(G & W).
assert(K:Qz2f5.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qz2f5.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns (block_key_address bs) (w2n pl) Bl BsKey KeyLog KeyOwn Prefix
(proj1 Reg) Hp H (proj1 Span) (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte
(fun a Low Top _=>Old a Low Top) Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.

Theorem commit_journal (en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
creation_journal_names en log ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
fee_rows tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo (J & Cap) Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows tx log fence s).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((St & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After (proj1 R) Region Data Dom Byte W). }
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After (proj1 R) Region (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
assert(Names:creation_journal_names u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo (proj1 Names) (proj2 Names) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code Visit Ts)as(tab & arg & val & _ & Slot & Tab & K1 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key Visit)as K0.
change(has_word u(strlit "key")key)in K0;unfold has_word in K0,K1;rewrite K0 in K1;injection K1 as <-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec tab key val value Mu
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
ltac:(apply Base;left;left;left;right;right;right;left;right;auto) Names Before After
ltac:(unfold modified_account_spec,tx_rows;cbn[List.In];tauto) ltac:(cbn;lia) Slot ltac:(left;reflexivity) Q Tab K0 Value (proj1 R) Eval
(proj1 W)(proj2 W)).
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init Fee))).
Qed.

Local Lemma move_returns:evm_quiet_fn(strlit "get_account")=true /\
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.

Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en t:T) ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz1d.entry_call start move en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
(forall u,reached move en commit u ->creation_journal_names u log) ->creation_journal_bounds bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
fee_rows tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL & LB & BA & AT & AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(Below:w2n log+journal_bytes<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows tx log fence s).
set(R:=fun x:T=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu (Rows & Ru & Fu) Frame A I0 J.
split;[exact(commit_rows_heap_frame u v bs tx msg fence first _ h top (proj1 Ru) Area Frame Rows)|split].
- exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1 Ru) Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows & Reg & Fu).
pose proof(reached_return_time _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct Kind as[->| ->].
- destruct(transfer_getter_address en u sender recipient (proj1 M) At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v (mapped_preserved _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u key pl
D U P Nib Sponge Bl Arr Floor O To (fun _ E=>False_ind _ E) Sub (fun _ E=>False_ind _ E) Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia) Room (fun _ E=>False_ind _ E) Sub
(ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & New & _).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia) Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia) ltac:(lia) (Names u At) Reg Rows Ex Fu). }
apply(Extract t);refine(transfer_journal_workspace en t R ret M (Intro en M(conj InitialRows(conj Init Fee))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Qz3679.

Module Qz367a.
Import Qz3666.
Import Qzd57.
Import Qz1a74 Qz329a Qz3168 Qz18a0 Qz3115 Qz260.
Import Qz3391.
Import Qz3388.
Import Qz3390 Qz18f8.

Import Qz322 Qz3238 Qz33a2 Qz13e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qz3 Qz4ab Qz2a5 Qze89 Qz1 Qzebd Qz437 Qzd68 Qzdf8 Qz1757 Qzd8a Qz22 Qz18b4 Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz2ff Qz60f Qz2e4 Qze7a Qze01 Qz390 Qz155e Qz155c Qzd8e Qz7e Qz9ff Qz50 Qz51 Qz33a3 Qz33a7 Qz1a73 Qz1e1e Qz18a4 Qz18a9 Qz1e17 Qz18b7 Qz175c Qz18be Qz1e18 Qz4b9 Qz1a3 Qzf0b Qz1e1c Qz5 Qz1d Qz9df Qz162 Qzde9 Qz1c8 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz338e Qz33a8 Qz3385 Qz329b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Import Qz33ab Qz3673 Qz2da6 Qz2da7 Qz2d9d Qz2029 Qz46 Qzdb Qz260e Qz2f5.
Import Qz365b.

Section Creation.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Example after_read_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)after_creation_read)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.


(* The fee suffix changes the child gas words, but keeps its message
   pointer and every word below the old heap cursor. *)
Import Qz1cba Qz21b1.
Lemma creation_read_suffix raised(s t:S)child ret:
frame_record child ->mapped s ->active_child s child ->
evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
owns(n2w 88)(w2n bs+80-88) ->
live_child_cache s ->transfer_fields s msg tx fence child owns ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns fence(w2n first-w2n fence) ->nonce_fee tx log fence s ->
caller_table_links s ->payment_bag s bs pl rows n bo arr tx log buf msg fence first ->
(forall v q,live_cache t v q ->live_cache s v q) /\
(live_child_cache t /\transfer_fields t msg tx fence child owns) /\
nonce_fee tx log fence t /\caller_table_links t /\payment_bag t bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell t msg i=gas_cell s msg i) /\
forall a,creation_band tx log owns a ->memory t a=memory s a.
Proof.
intros Fr M Ev Run Owned Room Prefix ((Group & Cat) & Cold & Cache) (Rows & Link & Src & Dst) BL LX Fence Fees Links (w & kb & X & Bundle).
pose proof Group as(hp & os & fs & warm & H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
set(Q:=fun x:S=>heap_ptr_at x hp /\memaddrs x=memaddrs s /\be x=be s /\
gas_cell x child 112=Word msg /\forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(creation_after_read Q child Fr _ _ _ raised s t ret M (conj _ Ev) Run).
- intros x y _ E D B (P & Dom & Byte & Child & K).
unfold Q,heap_ptr_at,gas_cell;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte(conj Child K)))).
- intros x (P & _);exists hp;auto.
- intros x y h _ [P S0 Al Span Bs Ts D B L] _ _ Cells (P' & Dom & Byte & Child & K).
unfold heap_ptr_at in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _ _)))).
+ unfold gas_cell;rewrite(Cells _ (message_outside_fee_words child Fr));exact Child.
+ intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(conj Link(fun a _=>eq_refl))))). }
destruct End as(P & D & B & L & Keep).
assert(Keys:forall k,List.In k storage_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 5) after_creation_read
(proj1(forallb_forall _ _)after_read_keys k I) s t _ (proj1 M) Run). }
assert(F:table_heap_frame s t hp hp).
{ constructor;try assumption;[exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto]. }
split.
{ intros v q Q0.
destruct Cold as(world & item & _ & Place & Before & _).
pose proof(Fits _ _ Prefix)as(_ & _ & Size);change(w2n(n2w 88:word 64))with 88 in Size.
destruct(live_placed_at_open s t bs hp hp world item F ltac:(lia)
(Keys (strlit "ws") ltac:(cbn;tauto)) Before Place)as(Z & _).
destruct(live_cache_unique t v q world item Q0 Z)as(-> & ->);exact Before. }
split.
2:{ split;[exact(Qz3679.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX (Keys _ (or_introl eq_refl)) Fees)|].
split;[exact(payment_runtime_frame s t bs tx msg fence first owns hp hp Group F Links)|].
split.
- exists w,kb,X;exact(ordinary_world_bundle s t hp hp bs pl rows n bo arr tx log buf msg fence first w kb X
H P A (conj(N.le_refl _)Max) D B Keys BL LX (fun a _=>Keep a) Bundle).
- split.
+ intros i Fit;pose proof(Fits _ _ Owned);unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia.
+ intros a (_ & Hi & _);apply Keep;destruct Group as(_ & _ & _ & _ & _ & _ & _ & _ & BT & FM & _);pose proof(Fits _ _ Owned);lia. }
split.
- split.
+ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M (conj Group Cat) Owned Room F _ _).
all:exact(full_globals_sound _ _ (preserves_key_sound _ 5) after_creation_read
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run).
+ exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(Keys (strlit "ws") ltac:(cbn;tauto)) Cold Cache).
- refine(conj(commit_rows_heap_frame s t bs tx msg fence first owns hp hp Group Prefix F Rows)(conj L _)).
pose proof(Fits _ _ Owned).
destruct Src as(a & Sa & Qa);destruct Dst as(b & Db & Qb).
split;[exists a;split;[|exact Qa]|exists b;split;[|exact Qb]];unfold gas_cell;rewrite Keep;
[exact Sa|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|exact Db|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia].
Qed.
End Creation.
End Qz367a.

Module Qz367b.
Import Qz3666.
Import Qz30d3.
Import Qz3033 Qz1c3f Qz2c4 Qz463.
Import Qz2d73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qz3 Qz4ab Qz2a5 Qze89 Qz1 Qzebd Qz437 Qzdf8 Qzd8a Qz22 Qz191 Qz17 Qz4d0 Qz2a3 Qz4d1 Qz38f Qz9e0 Qz2ff Qz60f Qz2e4 Qze7a Qze01 Qz390 Qz155e Qz155c Qzd8e Qz7e Qz9ff Qz50 Qz51 Qz3669 Qz33a3 Qz1a74 Qz1e1e Qz18a4 Qz18a9 Qz1e17 Qz18be Qz1e18 Qz4b9 Qz1a3 Qz1e1c Qz5 Qz1d Qz9df Qz162 Qzde9 Qz1c8 Qz189c.
Import Qz30d8.
Import Qze8e Qz2da7 Qz30d5 Qz30d6 Qz1830 Qz436 Qzd6b Qzd68 Qzd62 Qz183 Qz2d7e Qzf0b Qz67b Qz3031 Qz366d Qz366e Qzf0a Qz1e19 Qz366c Qz46 Qz2da9 Qz13ae Qz2d8d Qz6d8 Qz4ac Qz18f3 Qz2d9d Qz366b Qz18f8.
Import Qz3672 Qz3030 Qz3391 Qz3388 Qz329a Qzd57 Qze5 Qz67e Qz4c6 Qz9ec.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Import Qz1cba.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (depth x fin:S) value key frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
wrapper_packet_origin start lower pre x msg packet ->
reached Qz1d.entry_call start depth_prepare depth ->
reached depth_prepare depth pre x ->scratch_order cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->frame_record frame ->
evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word x(strlit "addr")key ->owned_query 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->
caller_table_links x ->payment_bag x bs pl rows n bo arr tx log buf msg fence first ->
live x ->transfer_fields x msg tx fence frame owns ->
(forall w q,live_cache fin w q ->live_cache x w q) /\
(live fin /\transfer_fields fin msg tx fence frame owns) /\
caller_table_links fin /\payment_bag fin bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell fin msg i=gas_cell x msg i) /\
forall a,creation_band tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub
Name Query Al Low W Bag (R & Cold & Cache) (Q & Link & Src & Dst).
pose proof(reached_trans _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & A & Max & BT & TF & FM & MF & _).
set(watch:=fun a=>Qz67b.contained_word msg 176 a \/creation_band tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet).
{ intros a [[Lo Hi]|(Lo & Hi & _)];lia. }
assert(Inside:forall a,contained_word msg 176 a ->contained_word fence (w2n first-w2n fence) a).
{ intros a [Lo Hi];unfold contained_word;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len /\contained_word b len a).
{ intros a [A0|(_ & _ & SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _ (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key
D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia) Room Range Sub
Save Name Query)as Updates.
destruct(payment_observed_links _ (or_intror(or_intror eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D O) ToRead Read ltac:(lia) Room Sub (fun a A=>proj2(Range a A)) Updates
(payment_deploy_setters _ (or_intror(or_intror eq_refl)) x lower bs tx msg fence first owns key (path_mapped _ _ _ _ M ToRead)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R W)as(Wf & Rf & Kf).

destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns
D O U P Read Cut BL LX ltac:(lia) KeyEnd W
(owned_created_key x bs tx msg fence first owns key (proj1 R) Al Low Query) Name
(proj1 Rf) (Sub _ _ (or_intror(conj eq_refl eq_refl))) Span Bag Cache)as(Cf & Pf & BagF & Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->gas_cell fin msg i=gas_cell x msg i).
{ intros i Fit;unfold gas_cell;apply Kf;left;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF (conj MsgKeep(fun a W0=>Kf a (or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value
(or_intror(or_intror eq_refl)) ProofBatch0117.Qz2d7e.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia) Room
(fun a A=>proj2(Range a A)) Sub (ex_intro _ key(conj Name Query)) Updates R Q)). }

split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F & Top & _);change(w2n frame+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold gas_cell;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key (frame+n2w 112)%w cap
D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a & Sa & Qa);destruct Dst as(b & Db & Qb);split.
+ exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+ exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.
End Qz367b.

Module Qz367c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz972 Qz973 Qz6b5 Qz3 Qz1 Qz18ed Qz12c7 Qz17 Qz2ff Qz67e Qz945 Qz30d5 Qz1a7a Qz5 Qz6b0 Qz1a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18d1 Qz9b7 Qz13e7 Qz3 Qz2f5 Qz437 Qz436 Qz22 Qz17 Qz9e3 Qz60f Qz19d Qz7e Qz1a73 Qzc77 Qzf0b Qz5 Qz1d Qz18d0 Qz189c Qzd0d Qzd19.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import Qzd6b Qz18a0 Qz13e7 Qzd62 Qzdb Qz3 Qz18f1 Qz18f2 Qz1 Qz18af Qzd68 Qz46 Qzd57 Qz17 Qz2ff Qz67e Qz7e Qz1a73 Qz1a7a Qz18a4 Qz18f0 Qzddf Qz162 Qz889 Qz189c.
Import alignment.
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
Import Qzd6b Qz18a0 Qzd62 Qzdb Qz3 Qz1 Qz18af Qzd70 Qzd68 Qzd57 Qz17 Qz2ff Qz67e Qz7e Qz50 Qz51 Qz1a74 Qz3347 Qz18f3 Qz18a4 Qz18a9 Qz1e72 Qz162 Qzde9 Qz18f4 Qz189c Qz18ad.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzde9 Qz1793 Qz18a3 Qzf0b Qz1757 Qz1552 Qz13e7 Qz17 Qz5 Qz3 Qzed0 Qz155e Qz155c Qzd8e Qze5 Qz46 Qz2b2 Qz67b.
Import Qz18a4 Qz51.
Import Qz1ec6 Qz50 Qz9ff Qz461 Qz31f Qz12c7 Qz7e Qz19d Qz1a3 Qz944 Qz945 Qz1a2 Qz2ff Qz162 Qz4b Qz1.
Import panProps.
Import Qz338d Qz338e Qz3388 Qz3387 Qz329b Qz3385 Qz1247 Qz2ee.
Import HostMemory.
Import Qz1eb8 Qz1ec3 Qz2d9d Qz18f8 Qz1e76 Qz18be Qz60f Qz67e Qz1eef Qz1915 Qzd62 Qz1d.


Import Qz353f Qz35fa Qz35fb Qz3295 Qz35fc Qz3606 Qz3602 Qz3395 Qz3626 Qz3625 Qz360e Qzebd Qz1aab Qzdf9 Qz18a4 Qz30d6 Qz30d4 Qz3347 Qz3348 Qz18d1 Qz18e7.
Import Qz3674 Qz3675 Qz3676 Qz3677 Qz3678.
Import Qz942.
Import Qz1830.
Import Qz9ec.
Import Qz2d7d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz30d3.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18d1 Qzd6b Qzd62 Qz3 Qz1 Qz18ed Qzd68 Qz436 Qz22 Qz45b Qz17 Qz18d3 Qz2ff Qz60f Qz67e Qz31f Qz7e Qz1a73 Qz30d4 Qz18e7 Qz18a4 Qz18be Qz1a3 Qzf0b Qz5 Qz1d Qzde9 Qz1830 Qz189c.

Import Qz3679 Qz2d7e Qz2d7d.
Open Scope N_scope.
Local Definition read_calls:=Eval vm_compute in call_closure 5000 []
(Qz942.callees(function_body guestFn_account_deployable)++
Qz942.callees(function_body guestFn_get_account)++
Qz942.callees(function_body guestFn_get_pre_state_account)).
Section Reads.
Variable getter:prog 64.
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check (Choice:creation_read_root getter):
List.forallb(Qz2f5.entry_ok journal_key read_member)(functions guestAst)=true /\
Qz2f5.keeps_key journal_key read_member getter=true.
Proof. destruct Choice as[->|[->| ->]];vm_compute;split;reflexivity. Qed.

Theorem creation_read_fee (Choice:creation_read_root getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached Qz1d.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(read_count_check Choice)as Checked.
pose proof(proj2(proj1 Rows))as(_ & rn & Count & _).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qz2f5.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qz2f5.run_keeps_key _ _ (proj1 Checked)(getter,en)(proj1 Me)(proj2 Checked)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(KeyOwn:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log journal_bytes)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite <-(with_count_same rn mid End).
refine(proj1(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0117.Qz2d7e.pre_getter_checked]) (fun s=>fee_rows tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
_ Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top (proj1 Reg) Region Frame Below Q).
- intros site f args x body ls rt r z -> Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(entry_reached getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
rewrite(with_count_same rn call (Counts _ _ Inside))in Q;destruct Q as(Fee & St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qz2f5.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)Inside)as(Kb & _).
rewrite(Qz2f5.run_keeps_key _ _ (proj1 Checked)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(read_set_destination getter en call Choice (proj1 Me) Inside)as(field & holder & dst & k0 & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
+ rewrite Ts in G;injection G as <-;pose proof(creation_read_key getter en call key k0 Choice (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v
(proj1 Reg) ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand]) TxOwn LogOwn Fee St).
+ rewrite Bs in G;injection G as <-;pose proof(creation_read_key getter en call key k0 Choice (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some true) account_index_table dst key (n2w 1) v
(proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand]) TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x (Counts _ _ At))in Q;destruct Q as(Fee & St).
destruct(under_output_nibble input ctxt s0 k getter en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qz2f5.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)At)as(Kb & _).
exact(Qz2f5.run_keeps_key _ _ (proj1 Checked)(child,x)(proj1 Mx) Kb _ _ Ev). }
rewrite(with_count_same rn z (eq_trans Zk (Counts _ _ At))).
pose proof(proj1 Reg)as(hp & os & fs & warm & Hp & Al & Hi & _).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(witness_word_kept x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(witness_word_kept_sr x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(returning_marked_heap_floor child x z(w2n hp)v (proj1 Mx) ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S0);apply andb_true_iff in A as(G & W).
assert(K:Qz2f5.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qz2f5.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns (block_key_address bs) (w2n pl) Bl BsKey KeyLog KeyOwn Prefix
(proj1 Reg) Hp H (proj1 Span) (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte
(fun a Low Top _=>Old a Low Top) Below Zk Fee St).
- split.
+ exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
(fun _=>False) Choice Me Sub (fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
+ intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.

Theorem creation_read_region_fee (Choice:creation_read_root getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Qz18be.wrapper_packet_origin start lower getter en msg packet ->reached Qz1d.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
deployable_key_region en bs tx msg fence first owns ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BK KL Below (key & extra & Addr & Gr & Operand) Init Run Time Rows.
exact(creation_read_fee Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
(fun b len=>owns b len \/extra b len) en mid val key D U P Nib Sponge Bl Arr Floor
(Qz30d3.wrapper_under_output input ctxt s0 k lower getter en msg packet D Origin) Root Room
(fun b len B=>or_introl(Sub b len B)) BK KL Below Addr Operand (conj Gr(proj2 Init)) Run Time Rows).
Qed.
End Reads.
End Qz367c.

Module Qz367d.
Import Qz3666.
Import Qz30d3.
Import Qz3033 Qz1c3f Qz2c4 Qz463.
Import Qz2d73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qzdb Qz3 Qz4ab Qz2a5 Qze89 Qz1 Qzebd Qz437 Qzdf8 Qzd8a Qz22 Qz191 Qz17 Qz4d0 Qz2a3 Qz4d1 Qz38f Qz9e0 Qz2ff Qz60f Qz2e4 Qze7a Qze01 Qz390 Qz155e Qz155c Qzd8e Qz7e Qz9ff Qz50 Qz51 Qz3669 Qz33a3 Qz1a74 Qz1e1e Qz18a4 Qz18a9 Qz1e17 Qz18be Qz1e18 Qz4b9 Qz1a3 Qz1e1c Qz5 Qz1d Qz9df Qz162 Qzde9 Qz1c8 Qz189c.
Import Qz30d8.
Import Qze8e Qz2da7 Qz30d5 Qz30d6 Qz1830 Qz436 Qzd6b Qzd68 Qzd62 Qz183 Qz2d7e Qzf0b Qz67b Qz3031 Qz366d Qz366e Qzf0a Qz1e19 Qz366c Qz46 Qz2da9 Qz13ae Qz2d8d Qz6d8 Qz4ac Qz18f3 Qz2d9d Qz366b Qz18f8.
Import Qz3672 Qz3030 Qz3391 Qz3388 Qz329a Qzd57 Qze5 Qz67e Qz4c6 Qz9ec.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Import Qz33ab Qz367a Qz367b Qz3140 Qz2da6 Qz339f Qz2f5 Qz2a3 Qz3385.
Import Qz3673.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

(* Separate the two possible writers so the fee proof can use the
   globals observed across the whole suffix. *)
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->state_frame v=state_frame u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->active_child u child ->
evaluate(after_creation_read,u)=(preparation_outcome raised rv,v) ->P v.

Theorem creation_dispatch_entry raised(s t:T) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
state_frame en=state_frame s ->has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory _) _ pre_keeps_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At (eq_trans EnFrame Fa) Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import Qz365b Qz367c.

Import Qz1cba.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (depth finish:S) raised v frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
wrapper_packet_origin start lower depth_prepare depth msg packet ->
reached Qz1d.entry_call start depth_prepare depth ->scratch_order cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->frame_record frame ->
evaluate(depth_prepare,depth)=(preparation_outcome raised v,finish) ->lower<=clock finish ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
active_child depth frame ->gas_cell depth msg 8=Word fence ->gas_cell depth fence 152=Word(n2w 0) ->
gas_cell depth msg 24=Word(n2w 0) ->creation_placement depth msg ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->nonce_fee tx log fence depth ->
caller_table_links depth ->payment_bag depth bs pl rows n bo arr tx log buf msg fence first ->
live depth ->transfer_fields depth msg tx fence frame owns ->
(forall w q,live_cache finish w q ->live_cache depth w q) /\
(live finish /\transfer_fields finish msg tx fence frame owns) /\
nonce_fee tx log fence finish /\caller_table_links finish /\payment_bag finish bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell finish msg i=gas_cell depth msg i) /\
forall a,creation_band tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub
Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_ & Link & _ & key & Addr & Query).
destruct(Place key Addr)as(Al & Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,live_cache s w q ->live_cache depth w q) /\
(live s /\transfer_fields s msg tx fence frame owns) /\
nonce_fee tx log fence s /\caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell s msg i=gas_cell depth msg i) /\
forall a,creation_band tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (Back & (L & F) & Fee & C & (w & kb & X & Bundle) & Keep & Band);split.
{ intros vv q Z;apply Back;exact(live_cache_same b a vv q Z
(f_equal memory_globals (eq_sym E))(f_equal memaddrs (eq_sym E))(f_equal be (eq_sym E))). }
split.
2:{ split;[exact(nonce_fee_frame _ _ _ a b E Fee)|].
split;[exact(caller_table_links_frame a b E C)|split].
- exists w,kb,X;exact(store_bundle_frame a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold gas_cell;rewrite(f_equal (@memory _ _) E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(transfer_fields_same a b bs tx msg fence first frame owns owns (proj1(proj1 L)) Prefix
(f_equal (@memory_globals HostMemory.HostMemory)E) (f_equal (@memaddrs 64 HostMemory.HostMemory)E)
(f_equal (@be 64 HostMemory.HostMemory)E) F). }
destruct(empty_depth_finished_dispatch raised depth finish frame msg fence v (proj1 Md) Active
(scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl) Link Env Empty Body)
as(dispatch & ended & rv & ToBody & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame (fun u t _=>Exit u t) _ raised dispatch ended msg key rv Ms _ _ _ _ Eval
(Exit depth dispatch Frame (conj (fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag (conj (fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))) _).
- intros flag fa fb result MapA (Back & (L & F) & Fee & C & B & Words & Band) Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto) Fee C B)as(Rev & Next & Ft & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q (Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj (fun i Hi=>eq_trans (Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans (ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame) Active).
- exact(conj(scalar_frame_access dispatch frame 112 Ms Rec ltac:(lia) eq_refl)
(eq_trans(f_equal(fun x=>gas_cell x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>gas_cell x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read (Back & (L & F) & Fee & C & B & Words & Band).
pose proof(reached_trans _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(reached_return_time _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o & l & ret & V & E & Ex & C0 & N & Hp & Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre (or_intror(or_intror eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key
D U P Nib Sponge Bl Arr Floor (Qz30d3.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source)
(reached_trans _ _ _ _ _ _ Root At) Room Sub BK KL LX Name Query (proj1 L) Read ltac:(lia) Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap
D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia) Room Span Sub Name Query Al Low
C B L F)as(Rev & Next & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q (Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj (fun i Hi=>eq_trans (Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans (ReadBand i Hi) (Band i Hi))))))).
Qed.
End Qz367d.

Module Qz367e.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd6b Qzdb Qz18f8 Qzebd Qz160f Qz161 Qz171c Qz1a85 Qzd57 Qz1614 Qzdd7 Qz1622 Qz183 Qzc30 Qz191d Qzd6c Qz1642 Qz9fd Qz6b0 Qzd66 Qz889 Qz18ad.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz3169 Qz30f2 Qz329a Qz1b2a Qz1fed Qz1ecd Qz1f46 Qz60f Qz843 Qz7e Qz2a3 Qz1d Qz1a3 Qz2c4 Qz67e Qzf0b Qz2d73 Qz19a2 Qz353f Qz18a0 Qz67b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Lemma creation_launch_words (entry opened head:S) bs tx msg fence first (owns:word 64->N->Prop):
w2n msg+176<dimword 64 ->
message_warm_order entry msg ->
(forall a,contained_word msg 176 a ->memory opened a=memory entry a) ->
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell opened msg i) ->
creation_placement opened msg ->(exists dst,gas_cell opened msg 32=Word dst /\owned_query 20 owns dst) ->
runtime_tables_owning head bs tx msg fence first owns ->
message_warm_order head msg /\creation_placement head msg /\
exists key,gas_cell head msg 32=Word key /\owned_query 20 owns key /\runtime_tables_owning head bs tx msg fence first owns.
Proof.
intros Fit Order Keep Words Place (dst & Name & Query) Tables.
split.
- pose proof(message_warm_order_frame entry opened msg ltac:(lia) Keep Order)as Warm.
unfold message_warm_order,load_table in *;unfold gas_cell in Words.
rewrite(Words 152 ltac:(cbn;auto)),(Words 160 ltac:(cbn;auto));exact Warm.
- pose proof(Words 32 ltac:(cbn;auto))as Target.
split;[exact(creation_placement_keep opened head msg Target Place)|].
exists dst;exact(conj(eq_trans Target Name)(conj Query Tables)).
Qed.
End Qz367e.

Module Qz367f.
Import Qz9d3 Qz19d.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz6f Qzf.
Import Qz1c6 Qz1c1 Qz1c3.

Import Qz250 Qz7d Qz8f.

Import Qz25f Qz12b9 Qz26b2 Qzf43 Qz2c4 Qz13c1 Qz2a3 Qz1a3 Qz1d Qz7e Qz50 Qz2e8e.


Import Qz3483.

Lemma returning_head_ticks {F}(s t:state 64 F) rv:
code s=guest_table ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
clock t+2<=clock s.
Proof.
intros C E.
destruct(source_work_total statement_steps driver s)as(k & K).
destruct(run_frames_trace _ _ _ _ E K)as(fin & j & Trace & _).
inversion Trace as[st Off|st y last h rest On Run Work More];subst.
- cbn[frame_guard eval initial_frames set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate.
- exact(returning_active_ticks s t (initial_frames s) rv C E (prefix_entry s) On).
Qed.
End Qz367f.
