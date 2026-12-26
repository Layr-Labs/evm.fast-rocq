From Candidate Require Import ProofBatch0053 ProofBatch0006 ProofBatch0076 ProofBatch0056 ProofBatch0071 ProofBatch0011 ProofBatch0073 ProofBatch0080 ProofBatch0054 ProofBatch0012 ProofBatch0051 ProofBatch0077 ProofBatch0046 ProofBatch0040 ProofBatch0044 ProofBatch0125 ProofBatch0124 ProofBatch0128 ProofBatch0081 ProofBatch0090 ProofBatch0088 ProofBatch0089 ProofBatch0039 ProofBatch0043 ProofBatch0003 ProofBatch0021 ProofBatch0000 ProofBatch0013 ProofBatch0022 ProofBatch0057 ProofBatch0117 ProofBatch0078 ProofBatch0133 ProofBatch0135 ProofBatch0134 ProofBatch0127 ProofBatch0087 ProofBatch0130 ProofBatch0132 ProofBatch0113 ProofBatch0114 ProofBatch0069 ProofBatch0002 ProofBatch0036 ProofBatch0055 ProofBatch0028 ProofBatch0084 ProofBatch0038 ProofBatch0045 ProofBatch0033 ProofBatch0064 ProofBatch0026 ProofBatch0023 ProofBatch0024 ProofBatch0035 ProofBatch0025 ProofBatch0066 ProofBatch0001 ProofBatch0079 ProofBatch0014 ProofBatch0034 ProofBatch0007 ProofBatch0123 ProofBatch0075 ProofBatch0120 ProofBatch0131 ProofBatch0018 ProofBatch0104 ProofBatch0083 ProofBatch0094 ProofBatch0103 ProofBatch0093 ProofBatch0119 ProofBatch0082 ProofBatch0074 ProofBatch0085 ProofBatch0129 ProofBatch0118 ProofBatch0122 ProofBatch0092 ProofBatch0126 ProofBatch0091 ProofBatch0068 ProofBatch0096 ProofBatch0099 ProofBatch0029 ProofBatch0072 ProofBatch0060 ProofBatch0062 ProofBatch0004 ProofBatch0019 ProofBatch0115 ProofBatch0070 ProofBatch0063 ProofBatch0067 ProofBatch0061 ProofBatch0052 ProofBatch0041 ProofBatch0102 ProofBatch0010 ProofBatch0086 ProofBatch0058 ProofBatch0032 ProofBatch0097 ProofBatch0048 ProofBatch0049 ProofBatch0005 ProofBatch0050 ProofBatch0047 ProofBatch0020 ProofBatch0042 ProofBatch0059 ProofBatch0037 ProofBatch0112 ProofBatch0111 ProofBatch0065 ProofBatch0009 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0031 ProofBatch0095 ProofBatch0110.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.

Module Qz3680.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd6b Qzdb Qz18f8 Qzebd Qz160f Qz161 Qz171c Qz1a85 Qzd57 Qz1614 Qzdd7 Qz1622 Qz183 Qzc30 Qz191d Qzd6c Qz1642 Qz9fd Qz6b0 Qzd66 Qz889 Qz18ad.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz3169 Qz30f2 Qz329a Qz1b2a Qz3113 Qz1fed Qz1ecd Qz1f46 Qz60f Qz843 Qz7e Qz2a3 Qz1d Qz1a3 Qz2c4 Qz67e Qzf0b Qz2d73 Qz19a2 Qz353f Qz18a0 Qz67b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz367e Qz3647 Qz35f7 Qz367f Qz3238 Qz17 Qz19d Qz1e18 Qz3391 Qz3388 Qz3484 Qz2b72 Qz2b8a Qz35fa Qz329b Qzd8a Qzf0a Qz2cd Qz9ec Qz353f Qz189c Qz1502 Qz4b Qz3171 Qz3134.

Theorem creation_reservation input ctxt s0 k cut (entry after head finish:S) rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start cut ->saved_pair_words Qz1d.entry_call start cut ->
payment_seeds start cut ->evaluate(driver,head)=(Some(panSem.Return rv),finish) ->cut<=clock finish ->
w2n msg+176<=w2n packet ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names head log ->
message_warm_order entry msg ->
(forall a,contained_word msg 176 a ->memory after a=memory entry a) ->
creation_placement after msg ->transfer_fields after msg tx fence child owns ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head ->
ordinary_range_roots start (cut+1) ->ordinary_range_debits start (cut+1) ->
fee_links tx log head ->untouched_storage head tx fence ->
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell after msg i) ->
history_read_limit head dir (w2n tx) ->cache_read_layout head dir ->
active_child head child ->gas_cell head child 112=Word msg ->child_message_links head child msg ->
gas_cell head child 16=Word(n2w 0) ->
ordinary_reservation_inputs cut bo arr pl rows n bs msg tx log buf dir fence first start head.
Proof.
intros D start At U P Seeds Run Paid End Base BL LX Names Warm Keep Placement Fields
((Tables & _) & Cold & _) Roots Debits (Links & Journal) Storage Words Limit Cache Active Handle Child Height.
destruct(Seeds cut (N.le_refl _))as(Setters & Auth & Transfers & _).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
pose proof(returning_head_ticks head finish rv (path_code Qz1d.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ At) Run)as Ticks.
destruct(creation_launch_words entry after head bs tx msg fence first owns
ltac:(pose proof(w2n_lt packet);lia) Warm Keep Words Placement (proj2(proj2(proj2 Fields))) Tables)
as(Order & Place & key & Name & Query & Owned).
assert(Low:w2n bs<=w2n heap_limit).
{ destruct Tables as(hp & _ & _ & _ & _ & _ & Bound & Before & After & Fm & Mf & Top & _);lia. }
pose proof(untouched_payment_bag head bs pl rows n bo arr tx log buf msg fence first Base
(block_key_above_record bs Low) LX Names Storage Journal Cold)as Bag.
refine(conj Limit(conj Order(conj (caller_table_links_frame head (initial_frames head) eq_refl Links)
(conj Cache(conj _ (conj _ (conj _ (conj Roots Debits)))))))).
- intros ev E;unfold active_child in E,Active;rewrite Active in E;injection E as <-.
split;[exact Handle|split;[exact Child|unfold cell_nat;rewrite Height;reflexivity]].
- right;split;[exact Place|exists key,owns;exact(conj Name(conj Owned Query))].
- destruct Bag as(world & kb & X & Bundle).
refine(protected_initial_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At Up Sp (setter_tables_next _ _ Setters) Auth (timed_transfer_sites_up start cut (cut+1) ltac:(lia) Transfers) ltac:(lia) _).
intros Root Fields2;exact(root_bundle_head head bs pl rows n bo arr tx log buf msg fence first world kb X BL LX Root Fields2 Bundle).
Qed.
End Qz3680.

Module Qz3681.
Import Qz3666.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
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


Import Qz367e Qz3647 Qz35f7 Qz367f Qz3238 Qz17 Qz19d Qz1e18 Qz3391 Qz3388 Qz3484 Qz2b72 Qz2b8a Qz35fa Qz329b Qzd8a Qzf0a Qz2cd Qz9ec Qz353f Qz189c Qz1502 Qz4b.


Import Qz3680 Qz4b9 Qz199a Qz199e Qz1e17 Qz1e1e Qze7a Qz38f Qz33ab.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz365b.
Import Qz1cba.
Definition creation_prepared (after:S) msg tx log fence frame wide (post:S):=
nonce_fee tx log fence post /\transfer_fields post msg tx fence frame wide /\
(forall i,i+8<=176 ->gas_cell post msg i=gas_cell after msg i) /\
(forall w q,live_cache post w q ->live_cache after w q) /\
forall a,creation_band tx log wide a ->memory post a=memory after a.
Section Sites.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
(* Preparation and its rollback are internal. Only active driver sites remain. *)
Definition replay_sites_for (ready:S->Prop) msg tx log buf dir floor fence first packet stop owns (after last:S) (frame:word 64):=
let live:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->~settled_root_entry head ->~matched_empty_root head ->
ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head).

Definition child_replay_sites:=replay_sites_for (fun _=>True).
End Sites.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_facts:=
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
fee_links tx log head /\untouched_storage head tx fence /\
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell after msg i) /\
(~settled_root_entry head ->~matched_empty_root head ->
history_read_limit head dir (w2n tx) /\cache_read_layout head dir /\
active_child head frame /\gas_cell head frame 112=Word msg /\child_message_links head frame msg /\
gas_cell head frame 16=Word(n2w 0)).

Theorem creation_replay_from_heads input ctxt s0 k (entry:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1d.entry_call start process_child_tail after ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->ordinary_range_roots start (lower+1) ->ordinary_range_debits start (lower+1) ->
w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
message_warm_order entry msg ->
(forall a,contained_word msg 176 a ->memory after a=memory entry a) ->
creation_placement after msg ->transfer_fields after msg tx fence frame wide ->
creation_launch_facts ->
replay_sites_for start lower bo arr pl rows n bs ws (creation_prepared after msg tx log fence frame wide) msg tx log buf dir floor fence first packet stop wide after last frame /\
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
settled_root_entry head \/matched_empty_root head ->
fee_links tx log head /\untouched_storage head tx fence /\gas_cell head msg 32=gas_cell after msg 32).
Proof.
intros D Init Root U P Seeds Roots Debits Room Base BL LX Names Order Keep Place Fields Facts.
split;intros post ToPost Body Active Lp Ready head finish out Visit Run Cut Live.
all:destruct(Facts post ToPost Body Active Lp Ready head finish out Visit Run Cut Live)as(Fee & Untouched & Words & More).
2:{ intro Short;exact(conj Fee(conj Untouched(Words 32 ltac:(cbn;auto)))). }
intros NS NM;destruct(More NS NM)as(Limit & Cache & Ev & Handle & Link & Height).
pose proof(reached_trans _ _ _ _ _ _ ToPost Visit)as ToHead.
pose proof(creation_reservation input ctxt s0 k lower entry after head finish out bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide frame D)as Step.
rewrite <-Init in Step.
exact(Step (reached_trans _ _ _ _ _ _ Root ToHead) U P Seeds Run Cut Room Base BL LX (Names _ _ ToHead)
Order Keep Place Fields Live Roots Debits Fee Untouched Words Limit Cache Ev Handle Link Height).
Qed.
End Replay.
End Qz3681.

Module Qz3682.
Import Qz3666.
Import Qz3668.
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
Import Qz33ab Qz367d Qz313b Qz329a Qz2d73 Qz6d8 Qz4ac Qz3057 Qz436 Qz1830.
Import Qz3681 Qz365b Qz360e.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Import Qz1cba.
Theorem creation_child_return (Post:S->Prop) input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall z,reached process_child_tail after (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz1d.entry_call start process_child_tail after ->opened_child_layout after frame ->gas_cell after frame 112=Word msg ->
mapped after ->has_word after(strlit "msg")msg ->active_child after frame ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->
w2n packet+96<=w2n stop ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(block_key_address bs)+59<=w2n tx ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
gas_cell after msg 8=Word fence ->gas_cell after fence 152=Word(n2w 0) ->
gas_cell after msg 24=Word(n2w 0) ->creation_placement after msg ->
caller_table_links after ->payment_bag after bs pl rows n bo arr tx log buf msg fence first ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->nonce_fee tx log fence after ->
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->
(forall x h t hp,live_child_cache x ->transfer_fields x msg tx fence frame owns ->
caller_table_links x ->payment_bag x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->state_frame h=state_frame x ->table_heap_frame h t hp hp ->
(forall k,List.In k reservoir_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Done t ->Post t) ->
Post last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields
Span Nib Sponge Bl Arr Floor KeyEnd Cover EnvA EmptyA ZeroA Placement Links Bag BK KL FeeA PreparedSites PostFrame Matched.
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->Post last).
{ intros post To Ev Ac Live Ready.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_post_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Post input ctxt s0 k post last frame D Init U P Seeds Geo O (fun z R=>JournalAt z (reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live (proj1(proj2 Ready)) PostFrame (PreparedSites post To Ev Ac Live Ready)). }
pose proof Geo as(BL & LB & BA & AX & AF).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
assert(KeepFee:forall x y,live_child_cache x ->memory_globals y=memory_globals x ->
memaddrs y=memaddrs x ->be y=be x ->nonce_fee tx log fence x ->nonce_fee tx log fence y).
{ intros x y L Eq Dm B (F & St);exact(same_journal bs msg tx log fence first owns ltac:(lia) x y
(proj1(proj1 L)) Fence Eq Dm B F St). }
destruct(saved_child_preparation_path after last (ValWord frame)msg(proj1 Ma) Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold active_child;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post Owned Room Ma Same (reached_domain _ _ _ _ At)
(Qzdf8.reached_byte_order _ _ _ _ At) Initial).
+ split;[exact(KeepFee after post Initial Same (reached_domain _ _ _ _ At)
(Qzdf8.reached_byte_order _ _ _ _ At) FeeA)|].
split.
2:{ split;[intros i _;unfold gas_cell;now rewrite(f_equal fst Same:memory post=memory after)|].
split;[|intros a _;now rewrite(f_equal fst Same:memory post=memory after)].
intros w q Z;exact(live_cache_same post after w q Z (eq_sym Same)
(eq_sym(reached_domain _ _ _ _ At))(eq_sym(Qzdf8.reached_byte_order _ _ _ _ At))). }
exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post frame Initial Same (reached_domain _ _ _ _ At)
(Qzdf8.reached_byte_order _ _ _ _ At) Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qzdf8.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(reached_return_time _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as RootDepth.
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
destruct Layout0 as(_ & _ & rec & NameRec & Gap).
destruct(reached_depth_record_order start depth (proj1 M0) RootDepth)as(_ & current & NameCur & Bound).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem0.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl0.
rewrite Gl0,NameRec in NameCur;injection NameCur as <-.
assert(AtDepth:wrapper_packet_origin start lower depth_prepare depth msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ Earlier Depth))))))). }
assert(BagD:payment_bag depth bs pl rows n bo arr tx log buf msg fence first).
{ destruct Bag as(w & kb & X & Old);exists w,kb,X.
exact(store_operand after depth bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia)
(conj Gl0(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))) Old). }
assert(Gf0:(forall w q,live_cache finish w q ->live_cache depth w q) /\
(live_child_cache finish /\transfer_fields finish msg tx fence frame owns) /\
nonce_fee tx log fence finish /\caller_table_links finish /\payment_bag finish bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell finish msg i=gas_cell depth msg i) /\
forall a,creation_band tx log owns a ->memory finish a=memory depth a).
{ pose proof(creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
depth finish raised v frame (w2n rec) D)as Step.
rewrite <-Init in Step.
refine(Step M0 U P Nib Sponge Bl Arr Floor BL ltac:(lia) KeyEnd AtDepth RootDepth Bound _ Rec Body ltac:(lia) Room Span Cover
_ _ _ _ _ BK KL (KeepFee after depth Initial Eq Dom Byte FeeA) (caller_table_links_data after depth Eq Dom Byte Links) BagD
(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth frame Initial Eq Dom Byte Fields)).
- destruct Rec as(_ & High & _);change(w2n frame+280<=2965299200)in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold active_child;now rewrite Gl0.
- unfold gas_cell;now rewrite Mem0.
- unfold gas_cell;now rewrite Mem0.
- unfold gas_cell;now rewrite Mem0.
- exact(creation_placement_keep after depth msg ltac:(unfold gas_cell;now rewrite Mem0) Placement). }
destruct Gf0 as(Back & (Gf & Ff) & FeeF & LinksF & BagF & BankF & BandF).
assert(Live:active_child finish frame).
{ unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
pose proof(reached_return_time _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(PostFrame done last End).
assert(N:has_word handler(strlit "msg")msg)by(unfold has_word;rewrite Msg;exact Named).
assert(L:active_child handler frame)by(unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish handler Same Gf)as Current.
destruct(classic(snapshot_matches handler))as[Yes|No].
* destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
pose proof(reached_trans _ _ _ _ _ _ Root Entry)as AtHandler.
assert(TimeH:lower<=clock handler)by(pose proof(evaluate_clock _ _ _ _ Handler);lia).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Init;exact(declaration_base _ _ _ D)).
assert(Saved:saved_reservoir handler handler msg).
{ destruct SavedBank as(bank & Local & Cell);exists bank;split;[exact Local|].
change(gas_cell(state_frame handler)msg 48=Word bank);rewrite Same.
change(gas_cell finish msg 48=Word bank);rewrite (BankF 48 ltac:(lia)).
unfold gas_cell;rewrite Mem0;exact Cell. }
pose proof(proj1(proj1 Current))as(hp & os & fs & ws0 & Ptr & Al & Max & _).
destruct(matched_reservoir_heap start handler done lower frame msg _ hp
M Base Up Sp AtHandler TimeH Rec L N Yes Handler Saved Ptr Al Max)as(Framed & Keeps).
exact(Matched finish handler done hp Gf Ff LinksF BagF (path_mapped _ _ _ _ M AtHandler) Same Framed Keeps
(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M Base Up Sp AtHandler TimeH Rec L N Yes Handler (proj2(proj2 Current)))).
* assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact Active|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(conj EnvA EmptyA).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold active_child;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post Owned Room (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qzdf8.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
split.
{ refine(KeepFee finish post Gf Same _ _ FeeF).
- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
- rewrite Bf,Byte;exact(Qzdf8.reached_byte_order _ _ _ _ At). }
split.
2:{ split.
2:{ split;[|intros a W;rewrite(f_equal fst Same:memory post=memory finish),(BandF a W);now rewrite Mem0].
intros w q Z;refine(live_cache_same depth after w q (Back w q _) (eq_sym Eq) (eq_sym Dom) (eq_sym Byte)).
refine(live_cache_same post finish w q Z (eq_sym Same) _ _).
- rewrite Df,Dom;exact(eq_sym(reached_domain _ _ _ _ At)).
- rewrite Bf,Byte;exact(eq_sym(Qzdf8.reached_byte_order _ _ _ _ At)). }
intros i Fit;transitivity (gas_cell finish msg i);[unfold gas_cell;now rewrite(f_equal fst Same:memory post=memory finish)|].
rewrite(BankF i Fit);unfold gas_cell;now rewrite Mem0. }
refine(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post frame Gf Same _ _ Ff).
-- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qzdf8.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Qz3682.

Module Qz3683.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c5 Qz1c6 Qzf43 Qzf Qz2a3 Qz2c4 Qz10 Qz7e Qz50 Qz5 Qzc Qz9d3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz2e8e.
(* Results are required only on the edge that clears the loop guard.
   A zero clock alone does not establish a normal driver exit. *)
Theorem terminal_history {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->
(forall x y j,(exists pre,Qzf43.driver_prefix s pre /\live_history Live s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
(eval y frame_guard=Some(ValWord(n2w 0)) ->Result y) /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qzf43.driver_prefix s u ->live_history Live s u ->reached driver s frame_loop u ->(eval u frame_guard=Some(ValWord(n2w 0)) ->Result u) ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact(Before Off)|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl)))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter (More On) L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (history_entry Live s) (reaches_frame_loop s));[cbn[initial_frames frame_guard eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;discriminate|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.
End Qz3683.

Module Qz3684.
Import Qz342d Qz3141 Qz3414.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.

Import Qz3683 Qz342e Qz93e Qz250 Qz455 Qz454 Qz1972 Qz26b5 Qz1c29 Qz1c1.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):

evaluate(frame_step_select,before_selection(dec_clock x))=(None,a) ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
evaluate(child_arm,ep)=(None,b) ->
eval (leave_local(dec_clock x)b(strlit "done"))frame_guard=eval x frame_guard.
Proof.
intros Sel Epi Arm.
pose proof(keeps_local_sound(strlit "go") (frame_step_select,before_selection(dec_clock x)) ltac:(vm_compute;reflexivity) _ _ Sel (or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "go") (Qz455.epilogue_call,a) ltac:(vm_compute;reflexivity) _ _ Epi (or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "go") (child_arm,ep) ltac:(vm_compute;reflexivity) _ _ Arm (or_introl eq_refl))as K3.
set(y:=leave_local(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,leave_local;cbn [set_locals locals];rewrite res_var_lookup;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(set_var_key(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go") ltac:(discriminate)). }
assert(Guard:eval y frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).
exact Guard.
Qed.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



(* A successful last iteration is necessarily a root finish. Child pops
   and dispatch preserve go, even when the remaining clock is zero. *)
Definition terminal_sites (s:S)(Result:S->Prop):=
forall pre a b ep,Qzf43.driver_prefix s pre ->live_history G s pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->G pre ->
reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
state_frame a=state_frame pre ->G a ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->evaluate(Qz455.epilogue_call,a)=(None,ep) ->
evaluate(root_finish,ep)=(None,b) ->Result b.

Theorem ordinary_terminal (s t:S) rv (Result:S->Prop):
mapped s ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
(forall x y,state_frame y=state_frame x ->Result x ->Result y) ->
terminal_sites s Result ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros M Init (Finish & Other) Gf Last Run Time.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
apply(terminal_history G Result s t rv lower Lf Gf Init);[|exact Run|exact Time].
intros x y j (pre & Prefix & History & On0 & ->) At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(frame_loop_enter _ On0)as(w & _ & _ & Pos);lia. }
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & Sel & Done0 & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- assert(Origin:payment_origin G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
split.
+ intro Off.
destruct(finish_branches_root mid fin Done0 End)as(ep & _ & Epi & [(_ & Root)|(_ & _ & Arm)]).
* eapply(Gf fin);[reflexivity|].
exact(Last pre mid fin ep Prefix History On0 Above (Lf (dec_clock pre) pre eq_refl Before) Site Done0 Frame (Lf _ _ Frame Before) End Cut Epi Root).
* rewrite(child_guard_unchanged pre mid ep fin Sel Epi Arm)in Off.
destruct(frame_loop_enter _ On0)as(w & Test & NZ & _);rewrite Off in Test;injection Test as <-;contradiction NZ;reflexivity.
+ destruct(Finish _ _ Site Done0 End Cut Origin (Lf _ _ Frame Before))as[(Stop & Z)|Next].
* intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
* intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
pose proof(returning_dispatch_edge s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(priced_stack_at a op /\driver_stack_placed a))as[(Test & ev & rec & Fr & Low & Gap & St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 Ma) eq_refl _ _ Body) Cold Cache). }
split;[|intros _;eapply(Lf out);[reflexivity|exact Next]].
intro Off.
set(z:=leave_dispatch(dec_clock pre)out pc)in *.
assert(Go:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals pre)(strlit "go")).
{ unfold z,leave_dispatch.
do 3(rewrite leave_go by discriminate).
rewrite(framed_h_sound (strlit "go") frame_dispatch_call eq_refl _ _ _ Body Logic.I).
unfold a;cbn[frame_call_state before_selection set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z frame_guard=eval pre frame_guard)by(unfold frame_guard;cbn[eval];now rewrite Go).

destruct(frame_loop_enter _ On0)as(w & Test & NZ & _);rewrite Guard,Test in Off;injection Off as ->;contradiction NZ;reflexivity.
Qed.
End Driver.
End Qz3684.

Module Qz3685.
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
Import Qz1eef Qz1cba Qz1cc4 Qz21b1 Qz2192 Qz2640 Qz2157 Qzd62 Qz1715 Qz1a85 Qz1f52 Qzd57 Qzefa Qz2e71 Qz30ee Qz30f3 Qz30ef Qz30f1 Qz1b90 Qzf0b Qz67b Qz9fd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz329a Qz3115 Qz1cc3 Qz9ec Qz313e Qz3220 Qz455 Qz30f6 Qz189c Qz18a0 Qz18f8 Qz3652 Qz17.

(* At root return the suspended packets can be forgotten. Retain the
   separation of every registered journal target from the cache. *)
Lemma terminal_bag (a:S) bs pl rows n bo arr tx log buf msg fence first frames:
w2n bs<=w2n(block_key_address bs) ->w2n bs<=w2n log ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
payment_bag a bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Low Before (Cache0 & Loc & _ & address & lo & prior & Min & R & Fl & Gap).
assert(Empty:storage_head bs pl rows n bo arr tx log buf msg fence first a []).
{ split;[exact Cache0|split;[exact Loc|split]].
- intros _ w i C p r I;contradiction.
- exists address,lo,prior;split;[exact Min|split;[exact R|split;[exact Fl|]]].
intros hp q H Ready Reg b k c l [(Res & p & r & I & _)|Live] Seg;[contradiction|].
exact(Gap hp q H Ready Reg b k c l(or_intror Live) Seg). }
destruct Cache0 as(world & item & Gaps & Place & Cache & Group).
assert(Apart:cache_key_apart world item bs).
{ pose proof(cache_slot_below_block a world bs item Cache Place).
intros p len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Gaps p len Seg)as([L|L] & _);lia. }
exists world,(block_key_address bs),(chain_regions a []).
refine(store_bundle_entry a bs pl rows n bo arr tx log buf msg fence first [] world item _ Empty _ _ Before _).
- eexists;split;[exact Group|intros p r I;contradiction].
- eexists;split;[exact Group|intros p r I;contradiction].
- refine(cache_owned_return a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len T;specialize(Apart p len T);unfold segment_apart in *;lia.
Qed.

Lemma terminal_restore_input (a ep:S) bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped a ->w2n bs<=w2n(block_key_address bs) ->creation_journal_bounds bs tx log bo arr floor ->
caller_table_links a ->storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
creation_restore_input bs pl rows n bo arr tx log buf msg fence first ep.
Proof.
intros M Low Bounds Links Head Run.
split;[exact(proj1(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Bounds Links Head Run))|].
destruct(terminal_bag a bs pl rows n bo arr tx log buf msg fence first frames Low ltac:(pose proof(proj1 Bounds);lia) Head)
as(ws & kb & X & Bundle).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp & Pin).
pose proof(epilogue_bundle stamp a ep bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Pin)as Post.
exists ws,kb,X;exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp ep Post)).
Qed.
End Qz3685.

Module Qz3686.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qz3658 Qz3657 Qz3653 Qz3685 Qz18f8 Qz30ef Qz455 Qz1793 Qz30f6 Qzd57 Qzdb Qz3652 Qz9ec.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzd6b Qz18a0 Qz1cba Qz1924 Qz21b1 Qz1a59 Qz1a6b Qz26b5 Qzd62 Qz18f8 Qz1735 Qz1733 Qz1c6 Qz22 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz7e Qz50 Qz2e71 Qz1a7e Qz2e8e Qz30f2 Qz30f4 Qz30ef Qz30f5 Qz2c3 Qz5 Qz1d Qz162 Qz189c.
Import Qz455 Qz1a83.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1a7f Qzf0a Qze5 Qz30e8 Qz2e8f Qz3040 Qzdb Qz326a Qz18a4 Qz1911.

Import Qz30f8 Qzd68 Qzd6b Qzd62.
Import Qz30f9.
Import Qz2b72 Qz30fb Qz323a Qz191e Qz191d.
Import Qz323d Qz1d6f Qz17bb Qz7e Qz31f.
Import Qzd8a Qz323e.
Section Driver.
Variables (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Geo:creation_journal_bounds bs tx log bo arr floor.
Lemma terminal_root_finish (s t:S):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(root_finish,s)=(None,t) ->Data s ->Data t.
Proof.
intros M Owned Room Run (Live & Reg & key & wide & Cell & Tables & Query);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }

split.
- refine(restore_input_heap _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t hp hp Heap _ Live).
intros k [<-|[<-|[<-|[<-|[]]]]];apply Keys;reflexivity.
- split.
+ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap _ _);apply Keys;reflexivity.
+ exists key,wide;split;[unfold gas_cell;now rewrite Mem|split;[|exact Query]].
destruct Heap as[H T Align Size BG TG D B Older].
exact(reserved_tables_across_older_frame s t bs tx msg fence first _ _ wide Tables H T Align Size BG TG D B Older).
Qed.

Lemma terminal_target (x ep:S) frames:
mapped x ->caller_table_links x ->storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qz455.epilogue_call,x)=(None,ep) ->
gas_cell ep msg 32=gas_cell x msg 32.
Proof.
intros M Links H Run;pose proof Geo as Bounds.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory ep=memory x). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds Live W)as(_ & _ & High & _ & Groups).
pose proof(journal_message_words e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first
Live Groups 32 ltac:(lia))as K.
unfold gas_cell in K|-*.
rewrite (f_equal (@memory _ _)Fl:memory ep=memory last),K,(f_equal (@memory _ _)Fe:memory e=memory x);reflexivity.
Qed.

Lemma terminal_epilogue (a ep:S) frames:
mapped a ->w2n bs<=w2n(block_key_address bs) ->caller_table_links a ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->history_read_limit a dir (w2n tx) ->
registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
install_key bs msg tx fence first a ->Data ep.
Proof.
intros M Low Links Storage Run Cover Room Keep RegA (key & wide & Cell & R & Q).
pose proof(terminal_target a ep frames M Links Storage Run)as Eq.
assert(Reg:registered_heap ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
{ pose proof Storage as(_ & _ & _ & address & lo & prior & Min & State & Floor & Gap).
assert(Active:floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)).
{ exists prior;split;[exact State|intros p T;exact(N.le_trans _ _ _ Min (Floor p T))]. }
exact(history_epilogue_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room M Links Geo Storage Run
(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address M Links Geo Active (proj2 RegA) Keep)) RegA). }
split;[exact(terminal_restore_input a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Low Geo Links Storage Run)|].
split;[exact Reg|exists key,wide;split;[exact(eq_trans Eq Cell)|split;[|exact Q]]].
exact(proj2(proj2(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Geo Links Storage Run)) wide R).
Qed.
End Driver.
End Qz3686.

Module Qz3687.
Import Qz342d Qz3141 Qz3414.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.

Import Qz3683 Qz342e Qz93e Qz250 Qz455 Qz454 Qz1972 Qz26b5 Qz1c29 Qz1c1.

Import Qz3684 Qz3686 Qz3658 Qz3657 Qz3653 Qz3482 Qz3261 Qz30fd Qz30ef Qz3031 Qz30e8 Qz30f2 Qz3427 Qz179f Qzd62 Qzd6b Qzd68 Qz18f8 Qz9ec Qzdb Qz13ce Qz2e3.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.




Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:creation_journal_bounds bs tx log bo arr floor.

Lemma root_return_frame (s t:S):state_frame t=state_frame s ->Data s ->Data t.
Proof.
intros Frame (Pre & R & key & wide & Cell & T & Query).
split;[exact(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t Frame Pre)|split].
- exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exists key,wide;split;[unfold gas_cell;now rewrite(f_equal (@memory _ _)Frame:memory t=memory s)|].
exact(conj(runtime_tables_frame s t bs tx msg fence first wide Frame T)Query).
Qed.

Definition last_target (s:S):=
forall pre a b ep,Qzf43.driver_prefix s pre ->live_history G s pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->G pre ->
reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
state_frame a=state_frame pre ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->evaluate(Qz455.epilogue_call,a)=(None,ep) ->
evaluate(root_finish,ep)=(None,b) ->
exists key,gas_cell s msg 32=panSem.Word key /\gas_cell pre msg 32=panSem.Word key.

Lemma terminal_from_heads (s:S):
mapped s ->w2n bs<=w2n(block_key_address bs) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target s ->
terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s Data.
Proof.
intros M Low Base (Heads & _) Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key & HeadWord & Now).
destruct(Heads pre Hist On Tick)as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof Active as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & _) & _ & _ & Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
pose proof(proj1 X)as(EvHead & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(terminal_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
ep b (mapped_preserved _ _ _ _ Epi Ma) Owned Room Root _).
refine(terminal_epilogue bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
a ep ((ev,rec)::tail) Ma Low (caller_table_links_frame pre a Eq Caller)
(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))
Epi Base Room (history_limit_same pre a dir (w2n tx) Eq (covered_limit _ _ _ _ _ Cover)) (proj1 Ga) _).
exists key,owns;split;[unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory a=memory pre)|].
exact(conj(proj1(proj1 Ga))(Query key HeadWord)).
Qed.

Theorem active_root_data (s t:S) rv:
mapped s ->w2n bs<=w2n(block_key_address bs) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Data t.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
s t rv Data M Live Sites root_return_frame (terminal_from_heads s M Low Base Heads Key) Run Cut).
Qed.
End Driver.
End Qz3687.

Module Qz3688.
Import Qz46.
Import Qz342d Qz3141 Qz3414.
Import Qz1 Qz5.
Import Qz1bf Qz1c5 Qz7e Qz2ff.
Import Qz2d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz2f5 Qz199e Qz25f Qz2b2 Qzd8a Qz17 Qz2a3 Qz10 Qz1911 Qz50 Qz2e8f Qz1a74 Qz13e8 Qz199a Qz18a4 Qz18a9 Qz2c3 Qz5 Qzc Qz162 Qzde9 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import HostMemory.
Import Qz33ab Qz3385 Qz3388 Qz1cb6 Qz338e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz342b.

Import Qz3683 Qz342e Qz93e Qz250 Qz455 Qz454 Qz1972 Qz26b5 Qz1c29 Qz1c1.

Import Qz3684 Qz3658 Qz3657 Qz3653 Qz3482 Qz3261 Qz30fd Qz30ef Qz3031 Qz30e8 Qz30f2 Qz3427 Qz179f Qzd62 Qzd6b Qzd68 Qz18f8 Qz9ec Qzdb Qz13ce Qz2e3.
Import Qz3687 Qz3686 Qze5 Qz1793 Qz2f5.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.




Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:creation_journal_bounds bs tx log bo arr floor.

Theorem initial_root_data (s t:S) rv:
mapped s ->Data s ->(~settled_root_entry s ->~matched_empty_root s ->Data t) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->Data t.
Proof.
intros M Initial Sites Run.
pose proof(root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Geo)as Same.
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(classic(settled_root_entry s))as[Stopped|More].
{ destruct(proj2(finished_root_result s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(Same s t E Initial).
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
exact(Same fin t Back(terminal_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo ep fin Me Owned Room Root (Same s ep E Initial))). }
destruct(classic(matched_empty_root s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(matched_empty_root_driver s t rv k Data M Ready Run Work Same _ _ Initial)).
- intros x y Mx Root;exact(terminal_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo x y Mx Owned Room Root).
- intros en last err v Eq Arg Body (Pre & Re & key & wide & Cell & Tables & Query).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & MF & FH & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }

split.
+ refine(restore_input_heap _ _ _ _ _ _ _ _ _ _ _ _ _ Geo en last hp hp Frame _ Pre).
intros name Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key name helpers _ (exception_fn,en)(proj1 Me) _ _ _ Body);destruct Member as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity.
+ split.
* refine(registered_table_heap_frame en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
* exists key,wide;split;[unfold gas_cell;rewrite Words by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);exact Cell|split;[|exact Query]].
destruct Frame as[H T Align Size BG TG X Y Older].
exact(reserved_tables_across_older_frame en last bs tx msg fence first _ _ wide Tables H T Align Size BG TG X Y Older).
Qed.
End Driver.
End Qz3688.

Module Qz3689.
Import Qz1502.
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
Import Qz3647 Qz3688 Qz3687 Qz3658 Qz2640.
Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem reserved_root_data input ctxt s0 k (s t:S) rv:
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
(~settled_root_entry s ->~matched_empty_root s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) ->
(forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
(settled_root_entry s \/matched_empty_root s ->Data s) ->
Data t.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(settled_root_entry s \/matched_empty_root s))as[Early|Later].
{ refine(initial_root_data bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room Bounds s t rv Map (Before Early) _ Run).
intros A B;exfalso;tauto. }
assert(A:~settled_root_entry s)by tauto.
assert(B:~matched_empty_root s)by tauto.
assert(BKey:w2n bs<=w2n(block_key_address bs)).
{ pose proof(proj1(proj1 Live))as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _).
pose proof(block_key_above_record bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut (Init A B))
as(wide & Incl & Base & W & Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_ & _ & (_ & WordAt) & _) & _).
destruct(Init A B)as(_ & _ & _ & _ & _ & Dest & _).
destruct Dest as[(key & _ & _ & Field)|(_ & key & w & Field & _)];
exists key;exact(conj Field(eq_trans WordAt Field)). }
destruct(active_root_data start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room Bounds s t rv Map BKey Base W (Sites wide Base Heads) Heads
Key Run Cut)as(Undo & (Tables & Reg) & Install).
exact(conj Undo(conj(conj(runtime_subset t bs tx msg fence first owns wide Tables Incl)Reg)Install)).
Qed.
End Driver.
End Qz3689.

Module Qz368a.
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

Import Qz365b Qz3679.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Theorem marked_nonce_fee input ctxt s0 k lower (entry s t:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
Qz18be.wrapper_packet_origin start lower creation_body entry msg packet ->
reached Qz1d.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
creation_journal_names entry log ->
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
reached creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(call,s)=(None,t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect (Lo & End & Hi & Tx & Lim) BK KL Origin Root Room Names
call At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Ev Fee.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as M.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet))by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qz4d0.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).

change(lower<=clock fin)in Time.
assert(Sub:forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->wide b size)
by(intros b size B;left;exact(Protect b size B)).
refine(nonce_fee_frame _ _ _ fin (set_locals(locals s)fin) eq_refl _).
refine(nonce_fee_run bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) wide en fin v M Execute
(conj Cold (conj Ren (nonce_fee_frame _ _ _ s en eq_refl Fee))) _ Room _ ltac:(lia) _ _).
- apply Sub;right;auto.
- apply Sub;left;right;auto.
- intros u z value GAt Arg (C & Reg & Fees) Run.
pose proof(reached_trans _ _ _ _ _ _ Visit GAt)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite Execute,Run in T;cbn[snd]in T.
assert(O:Qz18be.wrapper_packet_origin start lower (function_body guestFn_get_account) u msg packet).
{ destruct Origin as(o & l & ret & V & E & Ex & Cut & N & Hp & Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj Cut(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inner))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide (fun _=>False) u z value key
D U P Nib Sponge Bl Arr Floor O Path Run ltac:(lia) Room ltac:(intros;contradiction) Sub ltac:(intros;contradiction)
(Arg key Addr) Operand Reg C)as(C1 & R1 & _).
refine(conj C1(conj R1 (getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide u z value key
D U P Nib Sponge Bl Arr Floor _ Path Room Sub BK KL ltac:(lia) (Arg key Addr) Operand Reg Run ltac:(lia) Fees))).
destruct O as(o & l & ret & V & E & Ex & Cut & N & Hp & Earlier);exists o,l,ret.
pose proof(evaluate_clock _ _ _ _ Ex)as Bound;change(clock ret<=clock o-1)in Bound.
refine(conj V(conj E(conj eq_refl(conj _ (conj N(conj Hp Earlier))))));lia.
- intros u z value CAt Arg (C & Reg & Fees) Run.
pose proof(reached_trans _ _ _ _ _ _ Visit CAt)as Inner.
pose proof(creation_journal_reached creation_body entry _ u log (proj1 Me) ltac:(split;reflexivity) Inner Names)as N.
pose proof(proj1 Reg)as(h & os & fs & warmRows & Ptr & _).
exact(proj2(proj2(commit_journal u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value
(path_mapped _ _ _ _ Me Inner) (Arg key Addr) Operand Sub Room Lo ltac:(lia) ltac:(lia) ltac:(lia) N Reg
(conj (proj1 C) (ex_intro _ h (conj Ptr (account_row_at_heap u bs tx msg fence first wide fence h (proj1 Reg) Ptr (proj2 C))))) Run Fees))).
Qed.
End Qz368a.

Module Qz368b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qz993 Qzd6b Qz18a0 Qz2f9 Qz2a0 Qzd62 Qzdb Qz3 Qz1 Qz2d72 Qz18ed Qzd68 Qz17 Qz1793 Qz2026 Qz1686 Qz50 Qz51 Qz1a7a Qz18a4 Qz18a9 Qz18bb Qzf0b Qz5 Qz9fd Qz6b0 Qzd66 Qz889 Qz8c Qz189c.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Import HostMemory.
Import Qz365b Qz3601 Qzd57.
Theorem fee_mark_body(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
deployable_key_region s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
nonce_fee tx log fence s ->nonce_fee tx log fence t.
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
destruct(nonce_fee_frame _ _ _ s en Entry Links)as((L & J) & St).
apply(nonce_fee_frame _ _ _ fin (empty_locals mid) Exit).
destruct(mark_keeps_rollback en fin bs tx msg fence first wide log (Some false) spec (table_address stored) key (n2w 1) value G
Member ltac:(cbn;tauto) Cell Me Dst K V E
ltac:(left;apply Base;left;left;right;auto)
ltac:(left;apply Base;left;left;left;right;right;right;left;right;auto) J St)as(J1 & St1).
split;[split;[|exact J1]|exact St1].
exact(payment_runtime_set en fin bs tx msg fence first wide false spec (table_address stored) key (n2w 1) value G
ltac:(left;apply Base;left;left;left;left;auto) ltac:(left;apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq) Member Cell Me Dst K V (proj1 Query)(proj2 Query) E).
Qed.
Theorem fee_mark_call(en s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
creation_key_at_route en bs tx msg fence first owns ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
nonce_fee tx log fence s ->nonce_fee tx log fence t.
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
apply(nonce_fee_frame _ _ _ fin (set_locals(locals s)fin) eq_refl).
exact(fee_mark_body call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O)) M (conj Group(proj2 Reg)) KR Execute (nonce_fee_frame _ _ _ s call eq_refl Links)).
Qed.
End Qz368b.

Module Qz368c.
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
Import Qz368a Qz368b Qz365b Qz360e.
Theorem creation_prefix_fee input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached Qz1d.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->

caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->state_frame call=state_frame s ->
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
reg entry ->nonce_fee tx log fence entry ->nonce_fee tx log fence call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds BK KL Origin Root Room Msg
((Storage & Key) & Names & Env & Zero & Loc & Sender) Path Cut Frame reg Init (Fee & St).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(cleared_creation_prefix entry s msg tx fence Me Msg (proj1 Storage) Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18c1.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:owns packet (w2n stop-w2n packet))by(apply Included;right;auto).
assert(Rz:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h & a & b & c & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me (conj (proj1 Init)(proj2 Init)) Packet Room _ _ _).
- constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(mark_creation_target_keeps_query entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Mz Rz Key Data Dom Byte Named Execute)as(Cold & NamedKey & KeptKey & Rt & Keep).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(same_journal bs msg tx log fence first owns ltac:(lia) entry z (proj1 Init)
ltac:(apply Included;left;right;auto) Data Dom Byte Fee St)as AtZFee.
pose proof(fee_mark_call entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Mz Rz Key Data Dom Byte Named Execute AtZFee)as Marked.
refine(nonce_fee_frame _ _ _ s call Frame _).
exact(marked_nonce_fee input ctxt s0 k lower entry marked s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U P Nib Sponge Bl Arr Floor Included (conj Lo(conj End(conj Hi(conj Tx Lim)))) BK KL Origin Root Room Names
(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _)) Cut
(conj NamedKey(conj KeptKey(Cold Storage))) Rt Inc Marked).
Qed.
End Qz368c.

Module Qz368d.
(* ReceiptCacheStart with the journal counter among the kept globals. *)
Import Qz333a Qz333d Qz30fd Qz2ff.
Import Qz3152 Qz314f.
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
Import Qz1cb6 Qz3 Qz2f5 Qz2df Qz2d9 Qz352 Qz46 Qz2b2 Qze5 Qzd8a Qzd57 Qz2f0 Qz45b Qz17 Qz2ee Qz7e Qz50 Qz3140 Qz3115 Qz313b Qz3154 Qz13e8 Qz5 Qz1b1b Qz1b24 Qz2ed Qz162.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz155e Qz2a5 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis same_step:forall x y,state_frame y=state_frame x ->Step x ->Step y.
Hypothesis step_heap:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k (strlit "journal_n"::strlit "ws"::startup_catalog_keys) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma journal_start_from_prologue (s t:S) ev rec ret:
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
refine(step_heap st u Mst D Byte _ (fun a Bound=>Words a ltac:(lia))
(same_step z st Hst (Keep en z _ Site Entry B eq_refl))).
intros k [<-|[<-|K]].
+ exact(full_globals_sound (strlit "journal_n") _ (preserves_key_sound (strlit "journal_n") 5) exception_fn
ltac:(vm_compute;reflexivity) st u _ (proj1 Mst) Hand).
+ exact(full_globals_sound (strlit "ws") _ (preserves_key_sound (strlit "ws") 5) exception_fn
ltac:(vm_compute;reflexivity) st u _ (proj1 Mst) Hand).
+ apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R & Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(same_step last t End).
refine(step_heap before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(state_frame before)).
destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
rewrite Res;apply(mapped_preserved _ _ _ _ Hand).
change(mapped(state_frame handler));rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
Qed.
End Start.
End Qz368d.

Module Qz368e.
(* The journal steps also keep the recipient and access-table words of an ordinary message. *)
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
Import alignment.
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
Import Qz2c75 Qz338a Qz3392 Qz3391 Qz329b Qz3385 Qz3388 Qz4b.
Import HostMemory.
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
Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.
Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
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
Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.
Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
Import Qz3395 Qz3600 Qzf76 Qz1f18 Qz17 Qz19d Qz1a3 Qz1 Qz39b Qz6af.
Import Qz1a7a Qz3601 Qz1a78 Qz66d Qzefd Qz1a52 Qz11fa Qz30dc Qz170c Qz9f7 Qz18ac Qz6b5.
Import Qz35fa Qz35fb Qz35fc Qz3606 Qz3602 Qz3625 Qz3626 Qz360e Qz3635.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* base *)
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition message_offsets:=[24;32;152;160].
(* Chosen values for the recipient and access-table words of the message. *)
Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {message_words:MessageWords}.
Definition words_kept (msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i (gas_cell s msg i).
Definition untouched_message (msg:word 64)(s:S) tx fence:=untouched_storage s tx fence /\words_kept msg s.

Lemma message_words_keep (s t:S) msg:
(forall i,List.In i message_offsets ->gas_cell t msg i=gas_cell s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.

Lemma message_offset_bound i:List.In i message_offsets ->24<=i /\i+8<=176.
Proof. unfold message_offsets;cbn;intros [<-|[<-|[<-|[<-|[]]]]];lia. Qed.
Lemma message_words_low (s t:S) bs tx msg fence first owns hp:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
(forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->gas_cell t msg i=gas_cell s msg i.
Proof.
intros (h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _) H K i I;pose proof(message_offset_bound i I).
pose proof(warm_heap_unique s h hp Ptr H)as Eq;subst h.
unfold gas_cell;apply K;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region (s t:S) bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall a,contained_word fence(w2n first-w2n fence)a ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->gas_cell t msg i=gas_cell s msg i.
Proof.
intros (h & _ & _ & _ & Ptr & _ & _ & _ & _ & Fm & Mf & Fh & _) K i I;pose proof(message_offset_bound i I).
unfold gas_cell;apply K;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first (owns:word 64->N->Prop) (Bound:w2n log+journal_bytes<=w2n tx) (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->(untouched_message msg) s tx fence ->
fee_links tx log t /\(untouched_message msg) t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee (St & Words).
destruct(Qz360e.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F & U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
(forall i,List.In i message_offsets ->gas_cell site msg i=gas_cell e msg i) ->
fee_links tx log e ->(untouched_message msg) e tx fence ->
fee_links tx log site /\(untouched_message msg) site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee (St & Words).
destruct(Qz35fc.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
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
fee_links tx log e ->(untouched_message msg) e tx fence ->
fee_links tx log site /\(untouched_message msg) site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee (St & Words).
destruct(Qz3606.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe & U).
refine(conj Fe(conj U(message_words_keep e site msg (message_words_low e site bs tx msg fence first owns hp G H _) Words))).
pose proof G as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
intros a Fit High;apply O;lia.
Qed.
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
fee_links tx log s ->(untouched_message msg) s tx fence ->
fee_links tx log t /\(untouched_message msg) t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee (St & Words).
destruct(Qz3602.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe & U).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg (message_words_region s t bs tx msg fence first owns A (fun a=>W fence _ a K)) Words))).
Qed.
Theorem mutable_set_rollback (s t:S)bs tx msg fence first owns log row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
owns bs 80 ->owns tx 72 ->owns log journal_bytes ->
List.In row tx_rows ->record_offset row<>32 ->
gas_cell s tx(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_query (record_key_size row) owns key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->(untouched_message msg) s tx fence ->
fee_links tx log t /\(untouched_message msg) t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee (St & Words).
destruct(Qz3625.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe & U).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns (Some false) row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg (message_words_region s t bs tx msg fence first owns A (fun a=>W fence _ a R)) Words))).
Qed.
Theorem mutable_jset_rollback (s t:state 64 HostMemory.HostMemory)bs tx log msg fence first (owns:word 64->N->Prop) spec dst key val rv:
mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log journal_bytes ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->runtime_tables_owning s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
fee_links tx log s ->(untouched_message msg) s tx fence ->
fee_links tx log t /\(untouched_message msg) t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown (J & Cap) Before After Member Off Slot Mut Query Tab K0 Value R Run (Links & J0) St.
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
{ destruct St as(St & _);refine(untouched_by_frame s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold gas_cell;apply Write;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg (message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia) Field (path_mapped _ _ _ _ Ms Visit) T K V Query Exec (conj L Je) (conj Se Words))
as((Lf & Jf) & Sf).
split;[exact(conj(caller_table_links_frame fin t End Lf)(admission_journal_frame fin t tx log End Jf))|].
change((untouched_message msg) (state_frame t) tx fence);rewrite End.
exact Sf.
Qed.

Lemma fee_links_lookup (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
lookup_kept e site bs tx msg owns ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->(untouched_message msg) e tx fence ->
fee_links tx log site /\(untouched_message msg) site tx fence.
Proof.
intros A B C D E F G H I J K L Fee (St & Words).
assert(W:forall i,List.In i message_offsets ->gas_cell site msg i=gas_cell e msg i).
{ pose proof A as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _ & _ & Bl & Tr & Wa & Gr & _).
intros i In;pose proof(message_offset_bound i In).
unfold gas_cell;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(Qz3635.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.

(* A write to one other message field, with the old heap otherwise unchanged. *)
Lemma message_words_field (s t:S) bs tx msg fence first owns hp off:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->off<=168 ->~List.In off message_offsets ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->gas_cell t msg i=gas_cell s msg i.
Proof.
intros (h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _) H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(warm_heap_unique s h hp Ptr H)as Eq;subst h.
unfold gas_cell;apply K;[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.

End Words.
End Qz368e.

Module Qz368f.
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
Import Qz368e.
Import Qz3674 Qz3675 Qz3676 Qz3677 Qz3678.
Import Qz942.
Import Qz1830.
Import Qz9ec.
Import Qz2d7d.
Section Words.
Context {message_words:MessageWords}.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Definition fee_rows (msg tx log fence:word 64)(s:T):=fee_links tx log s /\(untouched_message msg) s tx fence.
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
fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros G Own [H E A Span B U D By W] Below Count (Fee & St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E (proj1 Span) B U D By
(fun a Bound _=>W a Bound) Below Count (message_words_low s t bs tx msg fence first owns hp G H (fun a Fit _=>W a Fit)) Fee St).
Qed.

Lemma counted_growth rn (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
fee_rows msg tx log fence(with_count rn s) ->fee_rows msg tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top (with_count_tables rn s _ _ _ _ _ _ G) Own (with_count_heap_frame rn s t hp top F) Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.

Lemma fee_rows_same (s t:T) bs tx log msg fence first owns:
w2n log+journal_bytes<=w2n tx ->runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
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
fee_rows msg tx log fence en ->fee_rows msg tx log fence mid.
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
getter nonce_getter_checked (fun s=>fee_rows msg tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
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
fee_rows msg tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows msg tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo (J & Cap) Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows msg tx log fence s).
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
exact(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec tab key val value Mu Region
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
fee_rows msg tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows msg tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL & LB & BA & AT & AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(Below:w2n log+journal_bytes<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows msg tx log fence s).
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

End Words.
End Qz368f.

Module Qz3690.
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
Import Qz1cba Qz21b1 Qz268e Qz13e7 Qzdb Qz50 Qzefa Qz2b8b Qzf0b Qz5 Qz67b Qz9fd Qz1a40 Qz162 Qz9f7 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f40 Qz1f3c Qz46 Qz183 Qzc31 Qz2ba8.


Import Qzde9 Qz338e.
Lemma open_cache_back (s t:S) bs hp top w item:
table_heap_frame s t hp top ->w2n bs<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
live_cache s w item ->cache_placed s w bs ->
forall v q,live_cache t v q ->live_cache s v q.
Proof.
intros Frame End Key L P v q Q.
destruct(live_placed_at_open s t bs hp top w item Frame End Key L P)as(Z & _).
destruct(live_cache_unique t v q w item Q Z)as(-> & ->);exact L.
Qed.
End Qz3690.

Module Qz3691.
Import Qz3666.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4 Qz46c.
Import Qz10dd Qz46b.
Import Qz112d Qz1d Qzce4 Qzcdb Qz99b.
Import Qz10de.
Import Qz38f Qz2a3.
Import Qz1143 Qz34f.
Import Qz2b2 Qz2c8 Qz469 Qzdb Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qzd8e Qz15ac Qz15ad Qzd8a Qz322 Qz191 Qz38f Qzd95 Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz22 Qz1 Qz162 Qz4b Qz60f Qz2f0 Qze5 Qz390 Qz2a3 Qz73e Qzdf8 Qz1c8 Qz2ff Qzec9 Qz67b.

Import Qz1221 Qz1e18 Qz1e17 Qz3681 Qz365b Qz3391 Qz329b Qz33a8 Qz17f9 Qz338e Qz3385 Qz3388 Qzd57 Qz46.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Lemma unique_prepared_driver (sys s t:S):
code sys=guest_table ->reached prepared sys driver s ->reached prepared sys driver t ->s=t.
Proof.
destruct driver_unique_tables as(Closed & Inv & _).
assert(Body:excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names above_system)prepared=true)
by(vm_compute;reflexivity).
assert(Hit:driver_mark driver=true)by reflexivity.
intros C A B.
set(mark:=driver_mark)in *;set(outside:=outside_driver)in *;set(root:=prepared)in *;set(p:=driver)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside Closed root sys p s
(marked_focused mark outside Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside Closed root sys p t C Safe B Live) Hit)).
Qed.

Import Qz1cba Qz3690.
Section Origin.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Theorem creation_start_origin input ctxt s0 k post head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
wide packet(w2n stop-w2n packet) ->wide fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->
w2n log+journal_bytes<=w2n tx ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live post ->creation_prepared after msg tx log fence frame wide post ->reached prepared post driver head ->
exists launch en mid rv,reached prepared post process_launch_tail launch /\
lower<=clock launch /\state_frame en=state_frame launch /\
reached prepared post (function_body guestFn_frame_start)en /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
lower<=clock mid /\state_frame head=state_frame mid /\startup_geometry en frame /\
live en /\creation_prepared after msg tx log fence frame wide en.
Proof.
intros D Init U P Root Cut Active Packet Fence Room Below Run L (Fee & Fields & Words & Back & Band) At.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
pose proof(registered_prepared_driver input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet (w2n stop-w2n packet) D)as Step.
rewrite <-Init in Step.
destruct(Step Up Sp Root Cut Active (proj1 L) Packet Room Run)
as(launch & en & mid & rv & actual & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & Link & Geometry & Quiet).
assert(Code:code start=guest_table)by(rewrite Init;exact(evaluate_decls_functions _ guestAst s0 D)).
pose proof(unique_prepared_driver post head actual (path_code _ _ Code _ _ Root) At (reached_trans _ _ _ _ _ _ Visit Head))as ->.
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as To.
pose proof(reached_return_time _ _ _ _ To)as Time;rewrite Run,InitRun in Time;cbn[snd]in Time.
exists launch,en,mid,rv;refine(conj Visit(conj _ (conj In _))).
{ pose proof(reached_clock _ _ _ _ Entry);pose proof(evaluate_clock _ _ _ _ InitRun);lia. }
refine(conj To(conj InitRun(conj (N.le_trans _ _ _ Cut Time)(conj Fh(conj Geometry _))))).
pose proof L as(Reg & Cold & Cache).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells)) Cold Cache)as(CL & PL).
split;[exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL)))|].
split.
- refine(nonce_fee_frame _ _ _ launch en In _).
exact(Qz3679.fee_rows_growth post launch bs tx log msg fence first wide h h (proj1 Reg) Fence HF Below
ltac:(now rewrite(proj1 Cells)) Fee).
- split;[exact(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
post launch en h frame L HF In Link Fields)|].
split.
2:{ split.
{ intros w item Live;apply Back.
destruct Cold as(v & q & _ & Place & L0 & _).
pose proof(proj1 Reg)as(g & _ & _ & _ & Hp & _ & _ & B & F & M & J & End & _).
pose proof(table_heap_before _ _ _ _ HF)as Hp0.
unfold heap_ptr_at in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as <-.
exact(open_cache_back post launch bs h h v q HF ltac:(lia) ltac:(now rewrite(proj1 Cells)) L0 Place w item
(live_cache_same en launch w item Live (f_equal memory_globals (eq_sym In))
(f_equal memaddrs (eq_sym In))(f_equal be (eq_sym In)))). }
intros a W;rewrite <-(Band a W);destruct W as(_ & _ & b & len & O & C);exact(Older b len a O C). }
intros i Fit;rewrite <-(Words i Fit).
pose proof(proj1 Reg)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & Fm & Mf & _).
unfold gas_cell;apply(Older _ _ _ Fence);unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia.
Qed.
End Origin.
End Qz3691.

Module Qz3692.
(* The fee links and the untouched storage row at the driver head of an ordinary message. *)
Import Qz1e30 Qz5e6.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.

Import Qz18c5.

Import Qzd6b Qzd62 Qz9ec.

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
Import Qz3674.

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
Import Qz3674.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz338e Qz33a8 Qz3385 Qz329b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.

Import alignment.
Import Qz469.
Import Qz33ab Qz3677.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4b.
Import Qz4d.
Import Qzec9.
Import Qz7f.
Import Qz4c.
Import Qz2f0.

Import Qzd57.
Import Qz3388 Qz353f Qz35fa Qz35fb Qz35fc Qz3606 Qzebd Qzdf9 Qz25ff Qz260e Qz3679 Qz368d.
Import Qz368e Qz368f.

Import Qz19d.
Import Qzd8b.
Import Qz4b3.
Import Qz1b65.
Import Qz945.
Import Qz3691 Qz3681 Qz365b Qz1e17.
Import Qz3674.
Section Words.
Context {message_words:MessageWords}.
(* A precompile call at the root keeps every word from the witness cache up. *)
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->calls_here site(strlit "run_precompile")args ->
Qz7e.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init (Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(wd & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & End & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(world_dispatch_word input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns (block_key_address bs) (w2n wd) Le BsKey KeyLog
(Sub _ _ (or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _ (message_prefix_region _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End (proj1 Span) (All(strlit "bs") ltac:(cbn;tauto)) (All(strlit "ts") ltac:(cbn;tauto)) Dom Byte
(fun a Low High _=>Mem a Low High) Below (All journal_key (or_introl eq_refl)) Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(function_body guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::startup_catalog_keys)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz1830 Qz436.
Theorem creation_started_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (post x en mid head:state 64 HostMemory.HostMemory) child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
unpaired_releases_from Qz1d.entry_call start cut ->saved_pair_words Qz1d.entry_call start cut ->payment_seeds start cut ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Qz18be.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post (function_body guestFn_modify_state_commit) q ->creation_journal_names q log) ->
reached Qz1d.entry_call start prepared post ->
reached prepared post process_launch_tail x ->cut<=clock x ->state_frame en=state_frame x ->
reached prepared post (function_body guestFn_frame_start)en ->
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->state_frame head=state_frame mid ->startup_geometry en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg tx log fence en ->
Live head /\fee_rows msg tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn & Fr & Empty & rec & Name & Low & Gap) Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & ? & ? & ? & _);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below (proj1(proj1 Lu)) Region
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1(proj1 Lu)) Region F Below J Fu). }
assert(RX:reached Qz1d.entry_call start process_launch_tail x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(reached_trans _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal (@globals 64 _) In:globals en=globals x)as Gen.
assert(ActiveX:active_child x child)by(unfold active_child in *;now rewrite <-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gen.
enough(Live mid /\Rows mid)as(Lm & Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(quiet_system_message en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1 & os1 & fs1 & ws1 & Ptr1 & Align1 & High1 & _).
destruct(quiet_start_heap_frame en mid child rec rv hp1 (strlit "journal_n"::strlit "ws"::startup_catalog_keys)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _ (or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed (K _ (or_introl eq_refl)) FeeEn)].
split;[|exact(conj Cm Pm)].
refine(registered_table_heap_frame en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me (proj1 Initial) Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u /\Rows u).
refine(journal_start_from_prologue Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E (Lu & Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words (Lu & Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q (or_intror I0)) Words Lu)|].
pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _ (Keys _ (or_introl eq_refl)) Fu).
constructor;[exact Ph|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(reached_return_time _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:active_child u child).
{ unfold active_child;rewrite(f_equal (@globals 64 _) SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal memory_globals SameU) (f_equal memaddrs SameU) (f_equal be SameU) Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut (path_mapped _ _ _ _ Me Site) ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:Qz18be.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qz3390.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P (reached_trans _ _ _ _ _ _ RootEn Site) O
(fun q R=>Names q (reached_trans _ _ _ _ _ _ FromP R))
Geo (path_mapped _ _ _ _ Me Site) Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D (reached_trans _ _ _ _ _ _ RootEn Site) ActiveU Fr ltac:(lia) ArrLo)as Dispatch.
assert(Emit:forall rn,cache_prologue_writer(fun q=>Live q /\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(launched_cache_emitter input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia) RX Evx Cur
(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In) Body Finished ltac:(lia) _ _).
- intros y0 (((Group & _) & _) & _).
destruct Group as(hp2 & os2 & fs2 & ws2 & Ptr2 & Align2 & High2 & _);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys (Lx & Fx);pose proof Lx as(Registered & ColdX & CacheX).
split.
+ split.
* refine(registered_table_heap_frame x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
* exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _ (or_introl eq_refl)) ColdX CacheX).
+ exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top (proj1 Registered) Region Framed Below Fx). }
refine(cache_prologue_from_writers Step u z0 r cut _ (path_mapped _ _ _ _ Me Site)
(conj LiveU (FrameRows en u SameU Initial FeeEn)) Body Finished ltac:(lia) (conj _(conj _ _))).
+ intros x0 y0 Mx0 (Gl0 & Dom & Byte & Words) (Lu & Fu).
split.
* refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
* pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0) Fu).
constructor;[exact Ph|unfold heap_ptr_at;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(path_code _ _ (proj1 Mu) _ _ At0)as C.
assert(B0:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x0 y0 (strlit "move_ether") args _ ls rt v C ltac:(vm_compute;reflexivity) Enter Run0 Flow)as(value & ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr & sender & recipient & Sn & Rc & QS & QR).
assert(O0:Qz3674.wrapper_packet_origin start cut (function_body guestFn_move_ether) (set_locals ls(dec_clock x0)) msg packet).
{ destruct O as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj (N.le_trans _ _ _ C0 (N.le_trans _ _ _ Bound (N.le_sub_l _ _)))(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia) ltac:(lia) ltac:(lia) O0 (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ RootEn Site) Visit) Room Cover BsKey KeyLog
Sn Rc QS QR (fun q R=>Names q (reached_trans _ _ _ _ _ _ FromP (reached_trans _ _ _ _ _ _ Visit R))) Geo Cr (proj1 Lx) Run0 Time0 Fx))).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(reached_trans _ _ _ _ _ _ RootEn Site) ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
pose proof(proj2(proj1 Fx))as(_ & rn & Count & _).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(path_code _ _ (proj1 Mu) _ _ At0)as C.
assert(B0:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1247.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx (eq_rect_r Rows Fx (with_count_same rn _ Count))))as(Ly & Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key (or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(run_keeps_key _ _ Cl (function_body guestFn_emit_transfer_log,set_locals ls(dec_clock x0)) C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.

End Words.
End Qz3692.

Module Qz3693.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4 Qz46c.
Import Qz10dd Qz46b.
Import Qz112d Qz1d Qzce4 Qzcdb Qz99b.
Import Qz10de.
Import Qz38f Qz2a3.
Import Qz1143 Qz34f.
Import Qz2b2 Qz2c8 Qz469 Qzdb Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qzd8e Qz15ac Qz15ad Qzd8a Qz322 Qz191 Qz38f Qzd95 Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz22 Qz1 Qz162 Qz4b Qz60f Qz2f0 Qze5 Qz390 Qz2a3 Qz73e Qzdf8 Qz1c8 Qz2ff Qzec9 Qz67b.

Import Qz1221 Qz1e18 Qz1e17 Qz3681 Qz365b Qz3391 Qz329b Qz33a8 Qz17f9 Qz338e Qz3385 Qz3388 Qzd57 Qz46.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz4b9 Qz263e Qz46a Qz1143.

Lemma exact_preparation (sys post:S):
code sys=guest_table ->reached process_child_tail sys prepared post ->evaluate(preparation,sys)=(None,post).
Proof.
intros C Path.
destruct(reached_prepared_normal sys post C Path)as(mid & Run).
enough(post=mid)as -> by exact Run.
assert(Other:reached process_child_tail sys prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))sys prepared mid).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct prepared_unique_tables as(Closed & Inv & _).
assert(Body:excludes_site(fun q=>negb(separated prepared_mark outside_preparation q))(outside_names above_system)process_child_tail=true)
by(vm_compute;reflexivity).
assert(Hit:prepared_mark prepared=true)by reflexivity.
set(mark:=prepared_mark)in *;set(outside:=outside_preparation)in *;set(root:=process_child_tail)in *;set(p:=prepared)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside Closed root sys p post
(marked_focused mark outside Closed root sys p post C Safe Path Live) Hit C p mid
(marked_focused mark outside Closed root sys p mid C Safe Other Live) Hit)).
Qed.
End Qz3693.

Module Qz3694.
(* The child's refund, message and access-table cells survive a completed preparation. *)
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque guest_table guestAst.
Import Qz13b1 Qzee2 Qz46 Qzd8a Qzee3 Qz4eb Qz1965 Qz1b25 Qz1b1d Qz4b1 Qz2e4 Qzeab Qz22 Qz437 Qz1a3 Qz31c Qz60f Qz5f Qz946.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9e0 Qz1b29 Qz1b26 Qz6c9 Qz1b2a Qz3113 Qze5 Qz1fce Qz1d Qz17 Qz3 Qz5 Qz7e Qz437 Qz22 Qz1 Qzdb Qz1a3 Qz50 Qz2ee Qz4b5 Qz4c6 Qz6c2 Qz6c6 Qz6c5 Qz6c4 Qz6c0 Qz1c8a Qz1c86 Qz5e8 Qz4c8 Qz5e7 Qz31f Qz5e9 Qz4ad Qz1b25 Qz1c6a Qz13b7 Qz1c6b Qz60f Qz2a3 Qz38f Qz2b7 Qz51 Qz19d Qz6c3 Qz6c7 Qz6c8 Qz2f5 Qz352 Qz1c69 Qz1c59.
Import Qz2ff Qz46 Qz12c7 Qz1fe0 Qz1c8b.
Open Scope N_scope.
Import Qz1fcf Qz1fe0.
Import Qz4c2 Qz72 Qzeab Qzd8a Qz9d6 Qz6d7 Qz9e0 Qz6dd Qz5f Qz9ec Qze5 Qz1f5d Qz6de Qz2b2 Qz4ab Qz13b2 Qz9df.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque guest_table guestAst.
Import Qz13b1 Qzd8a Qzee3 Qz4eb Qz4b1 Qz2e4 Qz22 Qz1a3 Qz5f Qz946.
Import Qz2a3 Qz1b26 Qz1b1d Qz1965 Qz1b25 Qz1b27 Qz1b29 Qz11e4 Qz1b2a Qz3113 Qze59 Qz6c2 Qz6bb Qz6d8 Qzeab Qzee2 Qz51.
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
Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Import Qz1830 Qz436.
Import Qz1822 Qzf0b Qz31c Qz60f Qz18be Qz1e2c.
Import Qz1e30 Qz5e6.
Import Qz1e35 Qze89 Qz1e2d Qzdf8.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.
Import Qz18c5.
Import Qzd6b Qzd62 Qz9ec.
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
Import Qz18f8.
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
Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Import Qz1e30 Qz5e6.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.
Import Qz18c5.
Import Qzd6b Qzd62 Qz9ec.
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
Import Qz18f8.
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
Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.
Import Qz3640 Qz38f.
Open Scope N_scope.
Import Qz360d Qz35fd Qz360e Qz10 Qzc Qz35fa Qz35fb Qz353f.
Import Qz1b26 Qz1ffd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1fed.
(* prep *)
Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field (ev a:word 64):=exists i,List.In i [16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i [16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F) ev a e off:
frame_record ev ->active_child s ev ->link_field ev a ->(off=192 \/ off=200) ->
Qzee2.word_locals s ->word_value e=true ->
evaluate(Store(gas_addr(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros (_ & Bound & _) Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i & I & ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite frame_slot_offset by lia;reflexivity).
destruct(bounded_store_effect _ e s t None (ev+n2w off)%w 8 (gas_address_eval s _ ev off Current)
ltac:(rewrite Addr;lia) ltac:(intros v V;rewrite(word_value_length s e v Loc One V);reflexivity) Run)as(_ & Keep).
apply Keep;unfold outside_interval;rewrite Addr;rewrite frame_slot_offset by (cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:
mapped en ->active_child en ev ->gas_cell en ev 112=panSem.Word msg ->handler_frame_cells ev ->frame_record ev ->
w2n msg+176<=scratchStart ->link_field ev a ->
(forall p s,reached depth_prepare en p s ->Qzee2.word_locals s) ->depth_prepare_outcome_cells en a ->
evaluate(depth_prepare,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i & I & ->);destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@tracked_word F a(memory en a)).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P(tracked_word_frame a(memory en a))
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold direct_prepare in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound no_reads no_reads_sound p Pure s z outcome(proj1 Ms)Eval).
+ apply prepare_store_exact in Stores;unfold P,tracked_word in *.
pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(normal_store_flow _ _ _ _ _ Eval Flow)as ->.
* rewrite(link_store s z ev a (Var Local(strlit "used")) 200 Fr Current Field (or_intror eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* rewrite(link_store s z ev a (panLang.Const(n2w 0)) 192 Fr Current Field (or_introl eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(reservoir_message_read en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(frame_slot_read s ev 72 w Current Slot Read)as Value.
destruct(stored_word s z _ _ _ _(increment_eval s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,tracked_word in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound _ no_reads_sound (function_body guestFn_frame_state_gas_used)
eq_refl (set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End Qz3694.

Module Qz3695.
(* Child record cells kept from the launch to the driver head. *)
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

Import Qz1ff9 Qzdb Qz3 Qz2f5 Qz4ab Qz4ac Qz1247 Qz34e Qz2cb Qz2da Qz13d3 Qz352 Qz13ae Qz46 Qz351 Qz13af Qzd8a Qz113c Qz22 Qz1ed0 Qz1ff5 Qzec9 Qz1c9e Qz1ff7 Qz2f0 Qz45b Qz17 Qz946 Qz2a3 Qz1b89 Qz38f Qz1965 Qz2ff Qz60f Qz10 Qz2e4 Qz4b3 Qz1fef Qz1fed Qz1b33 Qz2ee Qz1c48 Qz1ecd Qz11a9 Qzd8e Qzecc Qz19d Qz1b2a Qz3113 Qz947 Qz7e Qz50 Qz1919 Qz322 Qz1b25 Qz463 Qz1a3 Qz5 Qz1d Qzc Qz1197 Qzd8b Qz1c4a Qz1b24 Qzed0 Qz13b2 Qz948 Qz1a2 Qz8c Qz468.
Import Qz3134.
Import Qz3112 Qz312f Qz312e.
Open Scope N_scope.

Local Opaque guest_table guestAst evaluate.

Import Qz1b82 Qz1b8a Qz21b8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* cells *)
Theorem head_prologue_fields input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start cut ->saved_pair_words Qz1d.entry_call start cut ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached Qz1d.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz1d.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
precompile_observed_cell_lh ev a ->w2n ev<=w2n a ->
memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P Setters (proj1 Auth) Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(gas_cell en ev 112)as[msg]eqn:Ptr;destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
- exact(initialized_quiet_prologue_observed_lh input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(prepared_fresh_log_outcomes_exited input ctxt s0 k x cut D U P Setters (proj1 Auth) Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(startup_prologue_record_word input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:scratch_order(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz1247.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt s0 k site y args ls rt ev a o z D
(Qz1a3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good).
Qed.

(* The depth, message and warm-table cells of the child at its launch. *)
Theorem start_call_cells input ctxt s0 k lower (x y:state 64 HostMemory.HostMemory) ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
setter_tables_from start(lower+1+1) ->completed_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
reached Qz1d.entry_call start process_launch_tail x ->active_child x ev ->lower+1<=clock y ->
evaluate(Qz322.start_call,x)=(None,y) ->
forall i,List.In i [16;112;168;176] ->gas_cell y ev i=gas_cell x ev i.
Proof.
intros D start U P Setters Auth Sites At E Time Call i Ii.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P At ltac:(lia) E)as(rec & Fr & Cur & Lo & Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D At ltac:(cbn;auto))as Empty.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Mx);apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
assert(Wide:w2n ev+280<=18446744073709551616)by(destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;lia).
assert(Ib:i<=232)by(cbn in Ii;intuition lia).
set(a:=(ev+n2w i)%w).
assert(Outside:handler_outside ev rec a).
{ split;[intros j K Eq;unfold a in Eq;apply(f_equal w2n)in Eq;cbn in K,Ii;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;unfold a in Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
change(memory y a=memory x a).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(normal_call_has_clock _ _ _ _ _ Call)).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
change(memory last a=memory en a).
destruct(classic(quiet_system_message x ev))as[Q|B].
+ exact(proj2(quiet_start_table_words en last ev rec ret Mx Empty E Cur Fr Gap Q Body) a Outside).
+ assert(Entry:reached process_launch_tail x (function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with (rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(function_body guestFn_frame_start)en prologue pen ->
state_frame pen=state_frame en ->evaluate(prologue,pen)=(rr,z) ->finish_or_error rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Body Do)as T.
assert(Hi:w2n ev<=w2n a)by(unfold a;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
refine(head_prologue_fields input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur
(Qz1a3.reached_trans _ _ _ _ _ _ At(Qz1a3.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
cbn in Ii;destruct Ii as[<-|[<-|[<-|[<-|[]]]]];[left;right;exists 16;split;[tauto|reflexivity]|right;exists 112;split;[tauto|reflexivity]|left;right;exists 168;split;[tauto|reflexivity]|left;right;exists 176;split;[tauto|reflexivity]]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qz3695.

Module Qz3696.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4 Qz46c.
Import Qz10dd Qz46b.
Import Qz112d Qz1d Qzce4 Qzcdb Qz99b.
Import Qz10de.
Import Qz38f Qz2a3.
Import Qz1143 Qz34f.
Import Qz2b2 Qz2c8 Qz469 Qzdb Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qzd8e Qz15ac Qz15ad Qzd8a Qz322 Qz191 Qz38f Qzd95 Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz22 Qz1 Qz162 Qz4b Qz60f Qz2f0 Qze5 Qz390 Qz2a3 Qz73e Qzdf8 Qz1c8 Qz2ff Qzec9 Qz67b.

Import Qz1221 Qz1e18 Qz1e17 Qz3681 Qz365b Qz3391 Qz329b Qz33a8 Qz17f9 Qz338e Qz3385 Qz3388 Qzd57 Qz46.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz46a Qz1143.


Import Qz2a0 Qz1a2 Qz3693 Qz3691 Qz367f Qz3694 Qz3695 Qz3238 Qz1f46 Qz366e Qz9e0 Qz2d92 Qz684 Qz2f5 Qzd8b Qzf0a Qz843 Qz2b2 Qz2c8 Qz469 Qz263e Qz4b9.
Import panLang.
Local Opaque evaluate guest_table guestAst.

Theorem creation_start_path input ctxt s0 k lower (post last head finish:S) child out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prepared post ->active_child post child ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->
reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
exists x y,reached Qz1d.entry_call start process_launch_tail x /\active_child x child /\
evaluate(Qz322.start_call,x)=(None,y) /\state_frame head=state_frame y /\lower+1<=clock y /\
(forall i,List.In i [16;112;168;176] ->gas_cell x child i=gas_cell post child i).
Proof.
intros D start U P Root Active Run Visit DriveRun Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(returning_head_ticks _ _ _ (path_code _ _ (proj1 Mp) _ _ Visit) DriveRun)as Time.
pose proof(reached_clock _ _ _ _ Visit)as Top.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared post) Run)
as(s & t & Path & To & _ & Actual).
pose proof(path_mapped _ _ _ _ Mp To)as Ms.
destruct(returning_sequence Qz322.start_call driver_tail s t _ eq_refl Actual)as(next & Call & Tail).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out0 & last0 & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).

pose proof(unique_prepared_driver post head actual (proj1 Mp) Visit (reached_trans _ _ _ _ _ _ To Rhead))as Heq.
assert(T:lower+1<=clock next).
{ rewrite Heq in Time;change(clock finish+2<=clock next-1)in Time;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root To)as RX.
destruct(snapshot_older_words input ctxt s0 k lower post s D U P Root ltac:(lia) Path)as(Gl & _).
assert(A:active_child s child)by(unfold active_child;now rewrite Gl).
exists s,next;refine(conj RX(conj A(conj Call(conj _ (conj T _))))).
- rewrite Heq;reflexivity.
- destruct(initialized_launch_record input ctxt s0 k lower s child D U P RX ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia) A)
as(rec & Fr & Cur & Low & Gap).
rewrite Gl in Cur.
destruct(before_mark_state _ _ _ _ _ Path)as(atmark & Prefix & Data).
destruct(snapshot_effect post atmark rec (proj1 Mp) Cur Prefix)as(_ & Words).
intros i I;unfold gas_cell;rewrite <-(f_equal fst Data:memory atmark=memory s);apply Words.
destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi.
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
End Qz3696.

Module Qz3697.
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

Import Qz464 Qz6c3 Qzdb Qz3 Qz2f5 Qz4ab Qz4ac Qz1 Qz6c4 Qz1fe0 Qz4b5 Qz1b26 Qz13b1 Qz4bd Qz6c2 Qz2cb Qz437 Qz12c7 Qz352 Qz46 Qz2b2 Qze5 Qz4c Qz7f Qz1b29 Qz2b8 Qzd8a Qz22 Qz31c Qz39b Qzee2 Qz17 Qz2a3 Qz6cc Qzee3 Qz38f Qz11e4 Qz9e0 Qz1b27 Qz4eb Qzedb Qz2ff Qz60f Qz10 Qz2e4 Qzeab Qz4c6 Qz1ffd Qz19d Qz1b2a Qz3113 Qz31f Qz7e Qz9ff Qz461 Qz51 Qz3112 Qz360e Qz310f Qz3111 Qz3110 Qz3130 Qz466 Qz6c1 Qze59 Qz52 Qz1b25 Qz1a3 Qz5 Qz1c8b Qz6de Qz1d Qzc Qz152 Qz1a2 Qz2b7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field (ev a:word 64):=exists i,List.In i [16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i [16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F) ev a e off:
frame_record ev ->active_child s ev ->link_field ev a ->(off=192 \/ off=200) ->
Qzee2.word_locals s ->word_value e=true ->
evaluate(Store(gas_addr(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros (_ & Bound & _) Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i & I & ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite frame_slot_offset by lia;reflexivity).
destruct(bounded_store_effect _ e s t None (ev+n2w off)%w 8 (gas_address_eval s _ ev off Current)
ltac:(rewrite Addr;lia) ltac:(intros v V;rewrite(word_value_length s e v Loc One V);reflexivity) Run)as(_ & Keep).
apply Keep;unfold outside_interval;rewrite Addr;rewrite frame_slot_offset by (cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:
mapped en ->active_child en ev ->gas_cell en ev 112=panSem.Word msg ->handler_frame_cells ev ->frame_record ev ->
w2n msg+176<=scratchStart ->link_field ev a ->
(forall p s,reached depth_prepare en p s ->Qzee2.word_locals s) ->depth_prepare_outcome_cells en a ->
evaluate(depth_prepare,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i & I & ->);destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@tracked_word F a(memory en a)).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P(tracked_word_frame a(memory en a))
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold direct_prepare in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound no_reads no_reads_sound p Pure s z outcome(proj1 Ms)Eval).
+ apply prepare_store_exact in Stores;unfold P,tracked_word in *.
pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(normal_store_flow _ _ _ _ _ Eval Flow)as ->.
* rewrite(link_store s z ev a (Var Local(strlit "used")) 200 Fr Current Field (or_intror eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* rewrite(link_store s z ev a (panLang.Const(n2w 0)) 192 Fr Current Field (or_introl eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(reservoir_message_read en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(frame_slot_read s ev 72 w Current Slot Read)as Value.
destruct(stored_word s z _ _ _ _(increment_eval s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,tracked_word in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound _ no_reads_sound (function_body guestFn_frame_state_gas_used)
eq_refl (set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
(* A preparation that returns late keeps the child's refund, message and access-table cells. *)
Theorem return_link_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_authorizations start lower ->
forall s en fin ev rec v,
reached Qz1d.entry_call start preparation s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation s depth_prepare en ->memory_globals en=memory_globals s ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
forall a,link_field ev a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Raw prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(path_clock_bound _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
assert(Auth:forall cell,cell=(ev+n2w 112)%w \/link_field ev cell ->authorization_word_sites en msg cell).
{ intros cell Choice te count Te Cnt Pos entry Deleg site s f args b ls rt Hits Here Class Enter.
assert(Off:exists i,List.In i [16;112;168;176] /\cell=(ev+n2w i)%w)by(destruct Choice as[->|F];[exists 112;split;[cbn;auto|reflexivity]|exact(link_field_offset _ _ F)]).
destruct Off as(i & Off & ->).
assert(Roof:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(descendant_write_separation deleg_body entry b _ _ (entry_reached _ _ _ _ _ _ _ _ _ Hits Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg _ D (Raw prep en Site Time Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Cut)))) Hit Deleg
(preparation_depth_arenas start prep en lower M (declaration_base _ _ _ D) U P Site Time Same)
A (proj1 Fr) Cells V Ext _ _ _).
- rewrite frame_slot_offset by(cbn in Off;intuition lia);pose proof(proj1 Fr);lia.
- apply(cursor_order_for start en rec _ (proj1 M)Hit);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite frame_slot_offset by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia. }
assert(Init:Qzee2.word_locals start).
{ change(Qzee2.word_locals s0);eapply declarations_keep_word_locals;[exact D|apply wl_empty]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i & Fits & ->);rewrite frame_slot_offset by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(link_field_offset _ _ Field)as(i & Fits & ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz7e.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_link_field en fin ev msg v a Me A V Cells Fr Ext Field);[| |exact Run].
- intros p x At;exact(proj1(reached_word_locals Qz1d.entry_call start p x (proj1 M) eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+ exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
+ pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:gas_cell x ev 112=panSem.Word msg).
{ apply(original_dispatch_message en x ev msg site args C V);try assumption.
apply(authorization_message_cell en ev msg Me A Cells V Ext (proj1 Fr)).
intros; eapply Delegate;try eassumption;now left. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
pose proof(opened_record_order_at_dispatch start prep en entry lower ev rec a M (declaration_base _ _ _ D) U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(finished_inside _ _ _ _ _ _ _ _ Run R Body);lia).
exact(dispatch_exact_offsets_from_accounts input ctxt s0 k entry ev msg a r z D Global (eq_trans G A) Cells Msg Ext Floor Away
(bitmap_order_frames_cell entry a _ (path_mapped _ _ _ _ Me R) Ord)
(reusable_dispatch_setter_frame input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r (lower+1) a Setters Global Body Good End))Body Good).
Qed.

Theorem completed_child_cells input ctxt s0 k lower (p s:state 64 HostMemory.HostMemory) ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->
reached Qz1d.entry_call start preparation p ->opened_child_layout p ev ->
evaluate(preparation,p)=(None,s) ->lower<=clock s ->
forall i,List.In i [16;112;168;176] ->gas_cell s ev i=gas_cell p ev i.
Proof.
intros D start U P Setters Auth Site Lay Run Cut i I.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
destruct(source_work_total statement_steps preparation p)as(work & W).
destruct(normal_preparation_mapped_trace p s work(proj1 Mp)Run W)as[(Same & _)|(depth & fin & v & j & _ & Entry & Body & _ & Same & _ & _ & To)].
- unfold gas_cell;now rewrite(f_equal fst Same:memory s=memory p).
- destruct Lay as(Fr & Act & rec & Cur & Gap).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(return_link_fields input ctxt s0 k lower D U P Setters (proj2 Auth) p depth fin ev rec v Site Act Cur Fr Gap To Entry Body ltac:(lia)
(ev+n2w i)%w (ex_intro _ i(conj I eq_refl)))as Keep.
unfold gas_cell;rewrite(f_equal fst Same:memory s=memory fin),Keep;now rewrite(f_equal fst Entry:memory depth=memory p).
Qed.

(* The operand fields that the driver-head placement needs, from completed preparations. *)
Theorem completed_operand_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->depth_operand_fields start lower.
Proof.
intros D start U P Setters (_ & Ret).
exact(return_guarded_depth_operands input ctxt s0 k lower D U P Setters
(return_preparation_field_authorizations input ctxt s0 k lower _(fun ev a H=>or_introl H)D
(return_prepared_authorization_fields input ctxt s0 k lower D U P Ret))).
Qed.
End Qz3697.

Module Qz3698.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4 Qz46c.
Import Qz10dd Qz46b.
Import Qz112d Qz1d Qzce4 Qzcdb Qz99b.
Import Qz10de.
Import Qz38f Qz2a3.
Import Qz1143 Qz34f.
Import Qz2b2 Qz2c8 Qz469 Qzdb Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qzd8e Qz15ac Qz15ad Qzd8a Qz322 Qz191 Qz38f Qzd95 Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz22 Qz1 Qz162 Qz4b Qz60f Qz2f0 Qze5 Qz390 Qz2a3 Qz73e Qzdf8 Qz1c8 Qz2ff Qzec9 Qz67b.

Import Qz1221 Qz1e18 Qz1e17 Qz3681 Qz365b Qz3391 Qz329b Qz33a8 Qz17f9 Qz338e Qz3385 Qz3388 Qzd57 Qz46.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz46a Qz1143.


Import Qz2a0 Qz1a2 Qz3693 Qz3691 Qz367f Qz3694 Qz3695 Qz3238 Qz1f46 Qz366e Qz9e0 Qz2d92 Qz684 Qz2f5 Qzd8b Qzf0a Qz843 Qz2b2 Qz2c8 Qz469 Qz263e Qz4b9.
Import panLang.
Local Opaque evaluate guest_table guestAst.


Import Qz3696 Qz352 Qz2d92 Qz1e19 Qzf0b Qzd6b Qzdb Qzd57 Qz3238 Qz3697 Qz3134 Qz1b2a Qz3113.
Theorem creation_head_cells input ctxt s0 k lower (p post last head finish:S) child out msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->payment_seeds start lower ->
reached Qz1d.entry_call start process_child_tail p ->opened_child_layout p child ->
gas_cell p child 112=panSem.Word msg ->child_message_links p child msg ->
reached process_child_tail p prepared post ->active_child post child ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->
reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell p msg i) ->
active_child head child /\gas_cell head child 112=panSem.Word msg /\child_message_links head child msg /\
gas_cell head child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Seeds Rp Layout Link Links To Active Run Visit Drive Cut Words.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rp To)as Root.
pose proof(exact_preparation p post (path_code _ _ (proj1 M) _ _ Rp) To)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Rp(child_tail_preparation_site p))as Site.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
destruct(Seeds lower (N.le_refl _))as(Setters & Auth & Busy & _).
destruct(Seeds (lower+1) ltac:(lia))as(_ & Auth1 & _).
pose proof(returning_head_ticks _ _ _ (path_code _ _ (path_code _ _ (proj1 M) _ _ Root) _ _ Visit) Drive)as T.
pose proof(reached_clock _ _ _ _ Visit)as T0.
pose proof(completed_child_cells input ctxt s0 k lower p post child D Up Sp (setter_tables_next _ _ Setters) Auth Site Layout Prep ltac:(lia))as Prepared.
pose proof(initialized_preparation_height input ctxt s0 k p child D Site (proj1(proj2 Layout)))as Zero.
destruct(creation_start_path input ctxt s0 k lower post last head finish child out D Up Sp Root Active Run Visit Drive Cut)
as(x & y & RX & ActiveX & StartRun & Head & Time & Snapped).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(start_call_cells input ctxt s0 k lower x y child D Up Sp (setter_tables_next _ _ (setter_tables_next _ _ Setters)) Auth1 (timed_transfer_sites_up start lower (lower+1) ltac:(lia) Busy) RX ActiveX Time StartRun)as Started.
assert(All:forall i,List.In i [16;112;168;176] ->gas_cell head child i=gas_cell p child i).
{ intros i I;rewrite <-(Prepared i I),<-(Snapped i I),<-(Started i I);unfold gas_cell;now rewrite(f_equal (@memory _ _) Head:memory head=memory y). }
split.
{ unfold active_child;rewrite(f_equal (@globals _ _) Head:globals head=globals y).
pose proof(run_keeps_key _ _ (proj1 active_writer_table)(Qz322.start_call,x)(proj1 Mx) eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Link|].
split;[|rewrite All by(cbn;auto);exact Zero].
destruct Links as(A & B);unfold child_message_links in *.
change(theWord(gas_cell p child 168)=theWord(gas_cell p msg 152))in A;change(theWord(gas_cell p child 176)=theWord(gas_cell p msg 160))in B.
change(theWord(gas_cell head child 168)=theWord(gas_cell head msg 152) /\theWord(gas_cell head child 176)=theWord(gas_cell head msg 160)).
rewrite !All,!Words by(cbn;auto);exact(conj A B).
Qed.
End Qz3698.

Module Qz3699.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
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


Import Qz367e Qz3647 Qz35f7 Qz367f Qz3238 Qz17 Qz19d Qz1e18 Qz3391 Qz3388 Qz3484 Qz2b72 Qz2b8a Qz35fa Qz329b Qzd8a Qzf0a Qz2cd Qz9ec Qz353f Qz189c Qz1502 Qz4b.


Import Qz3680 Qz4b9 Qz199a Qz199e Qz1e17 Qz1e1e Qze7a Qz38f Qz33ab.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz365b.
Import Qz3681 Qz3692 Qz3691 Qzd68 Qzd62 Qz18be Qz436 Qz1830 Qz368e.
Import Qz3698 Qz1e19 Qz366e Qz9e0 Qz17f9 Qze5 Qz1 Qz5.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_layout:=
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~settled_root_entry head ->~matched_empty_root head ->
history_read_limit head dir (w2n tx) /\cache_read_layout head dir).

Theorem creation_launch_with_layout input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall p q,reached process_child_tail after p q ->creation_journal_names q log) ->
reached Qz1d.entry_call start process_child_tail after ->lower<=clock last ->
opened_child_layout after frame ->has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
gas_cell after frame 112=Word msg ->runtime_tables_owning after bs tx msg fence first wide ->
creation_launch_layout ->
creation_launch_facts start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Open Child Msg Link Tables Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead.
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto) ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_ & ? & ? & ? & _);lia) Run Live Ready Visit)
as(x & en & mid & rv & PX & Tx & In & At & Ev & T & H & Geometry & Initial & (Fee & St) & Fields & Words & _).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o & l & ret & V & E & Ex & C & N & Hp & Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
set(W:=(fun i v=>v=gas_cell after msg i):MessageWords).
assert(K:@words_kept W msg en).
{ intros i Hi;exact(Words i (proj2(message_offset_bound i Hi))). }
pose proof(@creation_started_journal W input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post x en mid head frame rv D)as Step.
rewrite <-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room Cover Origin
(fun q R=>Names _ q (reached_trans _ _ _ _ _ _ To R)) Rp PX Tx In At Ev T H Geometry Initial Fields
(conj Fee(conj St K)))as(_ & F & S0 & WordsH).
refine(conj F(conj S0(conj WordsH _))).
intros NS NM.
destruct(Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM)as(Limit & Cache).
refine(conj Limit(conj Cache _)).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp1).
pose proof(creation_head_cells input ctxt s0 k lower after post last head finish frame out msg D)as Cells.
rewrite <-Init in Cells.
refine(Cells U P Seeds Root Open Link _ To Active Run Visit Body Time WordsH).
pose proof(receipt_open_links input ctxt s0 k lower after frame msg D)as Links.
rewrite <-Init in Links.
refine(Links Up Sp1 Root _ Child Msg _ (runtime_access_handles after bs tx msg fence first wide Tables)).
- pose proof(reached_clock _ _ _ _ To);pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Tables as(hp & _ & _ & _ & _ & _ & High & _ & _ & _ & Mf & End & _).
change(w2n hp<=scratchStart)in High;lia.
Qed.
End Replay.
End Qz3699.

Module Qz369a.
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

Import Qz2b67 Qz2b73 Qz2ba7.

(* The directory description with the tighter bound need not use the same
   witnesses as the catalog that provides the live builder index. *)
Lemma creation_route_limit {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet stop area:
mapped s ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor fence ->
history_reads_within s dir (bounded_reads area tx) ->w2n tx<=w2n packet ->
table_heap_frame s t packet stop ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
history_reads_within t dir (bounded_reads area tx).
Proof.
intros M (hp & parts & records & zones & D & (old & fresh & B & T & G & _) & Ix & _)
(h & ps & rs & zs & Alt & Within) Tx [H P Al Span Bl Tr Dom Byte Older] Ac Id.
destruct(Ix hp old fresh (proj1 D) B T G)as(index & Name & _ & _ & Ready & _).
assert(hp=packet)by(pose proof(proj1 D)as A;unfold heap_ptr_at in A,H;rewrite H in A;now injection A).
assert(h=packet)by(pose proof(proj1 Alt)as A;unfold heap_ptr_at in A,H;rewrite H in A;now injection A).
subst hp h.
pose proof Within as(Pieces & Index & _).
assert(Keep:forall b len,directory_read_piece s packet dir ps rs zs b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len I a W;apply Older;unfold contained_word in W;pose proof(proj1(Pieces b len I));lia. }
assert(New:instance_ready t stop index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t packet stop _ _ _ (table_lanes index)_ Live (proj1 Span) W eq_refl Dom Byte).
intros b len a Seg Inside;apply Older;unfold contained_word in Inside.
pose proof(proj1(Index index Name (conj Base(conj W(conj Wide Live))) b len Seg));lia. }
exists stop,ps,rs,zs;split.
- exact(catalog_directory_piece_frame s t packet stop dir ps ps rs zs Alt M Dom Byte P (proj1 Span) (or_introl eq_refl) Ac Keep).
- exact(catalog_reads_within_frame s t packet stop dir ps ps rs zs _ index Alt Within Keep Name Id Ready New).
Qed.
End Qz369a.

Module Qz369b.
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

Import HostMemory.
Import Qz18f8 Qzd57 Qz1550 Qz369a Qz151c Qz192c Qzd68 Qzd6b Qzf0b Qz1e1f Qzde9 Qz14e8.
Import Qz2b72 Qz14e7 Qz14e9 Qz1759 Qz14f3 Qz14f1 Qz15f7 Qz1444 Qzefa Qz175c Qz18b4.
Import Qz9fd.
Import Qz154f.
Import Qzd6c.
Import Qzc30.
Import Qz14be.
Import Qz9f7.
Import Qz680.
Import Qz18b3.
Import Qz6b5.
Import Qz889.

(* The words that fix the account directory and its index at one state. *)
Definition frozen_piece (s:state 64 HostMemory.HostMemory) dir parts records zones index (b:word 64) len:=
exists hp,heap_ptr_at s hp /\(directory_read_piece s hp dir parts records zones b len \/instance_segments index b len).

Import Qz2b73 Qz2ba7.
Theorem scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns (p:state 64 HostMemory.HostMemory) area:
creation_journal_bounds bs tx log bo arr floor ->
registered_scan_tables p bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->index_message_separation p msg ->
history_reads_within p dir (bounded_reads area tx) ->
exists parts records zones index,history_frozen p dir (w2n tx) parts records zones index /\
(forall b len,frozen_piece p dir parts records zones index b len ->area b len) /\
(forall hp old fresh warm,heap_ptr_at p hp ->
List.Forall2(represents_block_row p bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row p tx)tx_rows fresh ->List.Forall2(represents_block_row p msg)message_access_rows warm ->
forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready p hp r ->
forall b len c k,frozen_piece p dir parts records zones index b len ->instance_segments r c k ->segment_apart b len c k) /\
forall b len,frozen_piece p dir parts records zones index b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n tx) /\w2n log+journal_bytes<=w2n b.
Proof.
intros(_ & LogBo & BoArr & ArrTx & Lo) (Runtime & Packet) IndexMsg (top & more & others & zs & Alt & Pieces & Idx & _).
destruct Packet as(hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Pack & Warm) & IX).
assert(top=hp)by(pose proof(proj1 Alt)as A;unfold heap_ptr_at in A,H;rewrite H in A;now injection A);subst top.
pose proof(history_directory_meet p hp dir parts records zones more others zs Dir Alt)as Meet.
set(rs:=fun v=>records v /\others v)in *.
assert(Origin:forall b len,directory_read_piece p hp dir parts rs zones b len ->directory_read_piece p hp dir more others zs b len).
{ intros b len P.
apply(directory_read_piece_origin p p hp hp dir more parts others zs Alt (fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] & L)|(ad & k & [_ A] & V & L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
assert(FloorR:catalog_address_floor dir rs zones floor).
{ destruct Floor as(L & R & Z);split;[exact L|split];[intros ad [A _];exact(R ad A)|intros ad k b len [A _];exact(Z ad k b len A)]. }
assert(ReadIx:reusable_instance_ready p hp index)by exact(fresh_instance_is_reusable _ _ _ Ready).
exists parts,rs,zones,index.
split.
{ exists hp;split;[exact Meet|split;[split|split;[exact Name|exact Ready]]].
- intros b len P;exact(proj1(Pieces b len(Origin b len P))).
- intros r A R b len P;exact(proj1(Idx r A R b len P)). }
split.
{ intros b len (h & Ptr & R).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct R as[I|I];[exact(proj2(Pieces b len(Origin b len I)))|exact(proj2(Idx index Name Ready b len I))]. }
split.
- intros h os fs wrs Ptr Os Fs Wrs r In R b len c k (h1 & Ptr1 & Piece) Seg.
unfold heap_ptr_at in Ptr,Ptr1,H;rewrite H in Ptr,Ptr1;injection Ptr as <-;injection Ptr1 as <-.
assert(SameRow:forall x base specs xs ys,List.Forall2(represents_block_row p base)specs xs ->List.Forall2(represents_block_row p base)specs ys ->
List.In x xs ->exists y,List.In y ys /\table_address y=table_address x).
{ intros x base specs xs ys F;revert ys;induction F as[|sp a sps az Row F IH];intros ys G I;[destruct I|].
inversion G as[|sp' b0 sps' bz RowB G'];subst;destruct I as[<-|I].
- exists b0;split;[now left|].
unfold represents_block_row in Row,RowB.
destruct Row as((_ & Row) & _),RowB as((_ & RowB) & _);rewrite Row in RowB;now injection RowB.
- destruct(IH _ G' I)as(y & Iy & Ey);exists y;split;[now right|exact Ey]. }
assert(Cat:account_list_catalog p hp parts rs zones)by exact(proj2(proj2(proj2(proj2(proj2 Meet))))).
assert(TablePiece:catalog_separates_table parts records zones r ->directory_read_piece p hp dir parts rs zones b len ->segment_apart b len c k).
{ intros Cs P;destruct(Cs c k Seg)as(Cov & Recs & Zs).
exact(catalog_pieces_apart p hp dir parts rs zones c k Cat Cov(fun ad A=>Recs ad(proj1 A))(fun ad j q m A=>Zs ad j q m(proj1 A)) b len P). }
apply List.in_app_or in In as[In|In].
+ assert(Member:List.In r(old++fresh)).
{ assert(Find:exists y,List.In y(old++fresh) /\table_address y=table_address r).
{ apply List.in_app_or in In as[In|In].
- destruct(SameRow r _ _ _ _ Os Bl In)as(y & Iy & Ey);exists y;split;[apply List.in_or_app;now left|exact Ey].
- destruct(SameRow r _ _ _ _ Fs Tr In)as(y & Iy & Ey);exists y;split;[apply List.in_or_app;now right|exact Ey]. }
destruct Find as(y & Iy & Ey).
pose proof(proj1(proj1 Group y Iy))as Ry.
rewrite(reusable_address_unique p hp hp r y R Ry(eq_sym Ey));exact Iy. }
destruct Piece as[P|P];[exact(TablePiece(Sep r Member)P)|].
enough(Z:segment_apart c k b len)by(unfold segment_apart in *;tauto).
refine(Apart c k b len _ P);right;right;exists r;split;[exact Member|exact Seg].
+ destruct Piece as[P|P].
* apply TablePiece;[|exact P].
destruct Warm as(_ & warm & Wr & All).
destruct(SameRow r _ _ _ _ Wrs Wr In)as(y & Iy & Ey).
destruct(All y Iy)as(Ry & Sy).
rewrite(reusable_address_unique p hp hp r y R Ry(eq_sym Ey));exact Sy.
* exact(proj2(IndexMsg hp index H Name Ready b len P)wrs r c k Wrs In R Seg).
- intros b len (h1 & Ptr1 & Piece).
unfold heap_ptr_at in Ptr1,H;rewrite H in Ptr1;injection Ptr1 as <-.
destruct Piece as[P|P].
+ pose proof(directory_piece_bounds p hp dir parts rs zones Meet b len P).
pose proof(proj1(Pieces b len(Origin b len P))).
pose proof(catalog_read_piece_floor p hp dir parts rs zones floor(proj2(proj2(proj2(proj2(proj2 Meet)))))FloorR b len P).
lia.
+ assert(Wide:24<=len).
{ destruct ReadIx as(_ & _ & Wd & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)).
pose proof Lay as((TR & NR & OR) & KF & KN & _);clear -P Wd Min.
unfold instance_segments,array_segments,table_segment in P;destruct P as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold array_capacity,Qz9fd.table_stride in *;nia. }
pose proof(proj1(Idx index Name Ready b len P)).
pose proof(reusable_table_start p hp index b len ReadIx P).
lia.
Qed.
End Qz369b.

Module Qz369c.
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

Import HostMemory.
Import Qz18f8 Qzd57 Qz1550 Qz369a Qz151c Qz192c Qzd68 Qzd6b Qzf0b Qz1e1f Qzde9 Qz14e8.
Import Qz2b72 Qz14e7 Qz14e9 Qz1759 Qz14f3 Qz14f1 Qz15f7 Qz1444 Qzefa Qz175c Qz18b4.
Import Qz9fd.
Import Qz154f.
Import Qzd6c.
Import Qzc30.
Import Qz14be.
Import Qz9f7.
Import Qz680.
Import Qz18b3.
Import Qz6b5.
Import Qz889.


Import Qz369b Qz1852 Qzd77 Qzd66 Qz6b3 Qzd6a.
Import ListNotations.

Import Qz2b73 Qz2ba7.
Theorem creation_route_regions (s t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf ws dir floor msg fence first hp stop (owns:word 64->N->Prop) area:
wrapper_scan_seed s bs pl rows n bo arr tx log buf ws dir floor fence ->
warmed_message_tables s msg fence first ->
creation_journal_bounds bs tx log bo arr floor ->
message_tables_owning s bs tx msg fence first owns ->
table_heap_frame s t hp stop ->w2n hp+96<=w2n stop ->
(forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
history_reads_within t dir (bounded_reads area tx) ->
exists parts records zones index,history_frozen t dir (w2n tx) parts records zones index /\
let piece:=frozen_piece t dir parts records zones index in
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) /\
(forall b len,piece b len ->area b len) /\
message_tables_owning s bs tx msg fence first (fun b len=>owns b len \/piece b len) /\
runtime_tables_owning t bs tx msg fence first (add_interval (fun b len=>owns b len \/piece b len) hp stop).
Proof.
intros Seed Warmed Bounds0 Tables Frame Room Keys Limit.
pose proof Frame as[Ptr Stop Al Span BG TG Dom Byte Keep].
pose proof(reserve_message_buffer s t bs tx msg fence first hp stop owns Tables Ptr Stop Al ltac:(lia) BG TG Dom Byte Keep)as After.
destruct(Seed t hp stop msg first _ Warmed Frame Keys (seed_owned_runtime_tables _ _ _ _ _ _ _ After)
(or_intror(conj eq_refl eq_refl)))as(Scan & Index & _).
destruct(scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor hp _ msg fence first _ t area Bounds0 Scan Index Limit)
as(parts & records & zones & index & Frozen & Safe & Clear & SpanR).
exists parts,records,zones,index;split;[exact Frozen|intro piece].
split;[intros b len R;destruct(SpanR b len R)as((_ & _ & L) & E);auto|].
split;[exact Safe|].
assert(New:message_tables_owning s bs tx msg fence first(fun b len=>owns b len \/piece b len)).
{ destruct Tables as(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len [I|R];[exact(Bounds b len I)|destruct(SpanR b len R)as((L & W & E) & _);lia]]].
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(T:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(W:List.Forall2(represents_block_row t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
destruct(extend_ordered_tables s t hp stop stop owns ((old++fresh)++warm) [] Gr Unique (fun b n O=>proj2(proj2(Bounds b n O))) ltac:(lia) Dom Byte Keep ltac:(cbn;lia))as(G & _).
rewrite app_nil_r in G;split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(Ready & Away);split;[exact Ready|].
intros b len c k [O|R] Seg;[exact(Away b len c k O Seg)|].
exact(Clear stop old fresh warm Stop B T W r I (fresh_instance_is_reusable _ _ _ (proj1(proj1 G r I))) b len c k R Seg). }
split;[exact New|].
apply seed_owned_runtime_tables.
exact(reserve_message_buffer s t bs tx msg fence first hp stop _ New Ptr Stop Al ltac:(lia) BG TG Dom Byte Keep).
Qed.
End Qz369c.

Module Qz369d.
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

Import HostMemory.
Import Qz18f8 Qzd57 Qz1550 Qz369a Qz151c Qz192c Qzd68 Qzd6b Qzf0b Qz1e1f Qzde9 Qz14e8.
Import Qz2b72 Qz14e7 Qz14e9 Qz1759 Qz14f3 Qz14f1 Qz15f7 Qz1444 Qzefa Qz175c Qz18b4.
Import Qz9fd.
Import Qz154f.
Import Qzd6c.
Import Qzc30.
Import Qz14be.
Import Qz9f7.
Import Qz680.
Import Qz18b3.
Import Qz6b5.
Import Qz889.


Import Qz369b Qz1852 Qzd77 Qzd66 Qz6b3 Qzd6a.
Import ListNotations.


Import Qz3a5 Qz1c8 Qzdf8 Qz5 Qz2f5 Qz1717 Qz7e Qz3666.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition no_builder_init (f:mlstring):bool:=(no_fresh_tx f &&negb(bool_decide(f=strlit "bal_init")))%bool.
Example account_names_closed:List.forallb(Qz2f5.entry_ok (strlit "bal_accounts") no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_closed:List.forallb(Qz2f5.entry_ok (builder_index_name false) no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example account_names_route:keeps_key (strlit "bal_accounts") no_builder_init Qz3a5.route_site=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_route:keeps_key (builder_index_name false) no_builder_init Qz3a5.route_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_route_frozen (route t:S) q bs tx log msg fence first packet stop (owns:word 64->N->Prop) dir parts records zones index:
mapped route ->reached Qz3a5.route_site route q t ->
heap_ptr_at route stop ->w2n packet<=w2n stop ->
history_frozen route dir (w2n tx) parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->
runtime_tables_owning t bs tx msg fence first owns ->
(forall a,creation_band tx log owns a ->memory t a=memory route a) ->
history_frozen t dir (w2n tx) parts records zones index.
Proof.
intros M Path H Room Frozen piece Span Sub Packet (hp & os & fs & ws & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits) Keep.
refine(history_frozen_step route t dir _ _ _ _ _ stop hp Frozen M H P
ltac:(pose proof(Fits _ _ Packet);lia) (reached_domain _ _ _ _ Path)
(Qzdf8.reached_byte_order _ _ _ _ Path)
(proj2(reached_keeps_key _ _ account_names_closed _ _ _ _ (proj1 M) account_names_route Path))
(proj2(reached_keeps_key _ _ index_names_closed _ _ _ _ (proj1 M) index_names_route Path)) _).
intros b len Seg a W;apply Keep.
assert(R:piece b len)by(exists stop;auto).
destruct(Span b len R)as(Lo & Hi);unfold contained_word in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Qz369d.

Module Qz369e.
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

Import HostMemory.
Import Qz18f8 Qzd57 Qz1550 Qz369a Qz151c Qz192c Qzd68 Qzd6b Qzf0b Qz1e1f Qzde9 Qz14e8.
Import Qz2b72 Qz14e7 Qz14e9 Qz1759 Qz14f3 Qz14f1 Qz15f7 Qz1444 Qzefa Qz175c Qz18b4.
Import Qz9fd.
Import Qz154f.
Import Qzd6c.
Import Qzc30.
Import Qz14be.
Import Qz9f7.
Import Qz680.
Import Qz18b3.
Import Qz6b5.
Import Qz889.


Import Qz369b Qz1852 Qzd77 Qzd66 Qz6b3 Qzd6a.
Import ListNotations.


Import Qz3a5 Qz1c8 Qzdf8 Qz5 Qz2f5 Qz1717 Qz7e Qz3666.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz369d Qz2b8a Qz1cba Qz2640.

(* All read addresses at the driver were already present before deployment. *)
Theorem creation_cached_layout (route head:S) q (bs tx log msg fence first packet stop:word 64) (owns:word 64->N->Prop) dir parts records zones index:
mapped route ->reached Qz3a5.route_site route q head ->
heap_ptr_at route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->
history_frozen route dir (w2n tx) parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->
runtime_tables_owning head bs tx msg fence first owns ->
(forall b len,piece b len ->forall a,contained_word b len a ->memory head a=memory route a) ->
(forall ws item,live_cache head ws item ->forall b len,piece b len ->
forall c k,instance_segments item c k ->segment_apart b len c k) ->
history_read_limit head dir (w2n tx) /\cache_read_layout head dir.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet T Keep Away.
assert(AtHead:history_frozen head dir (w2n tx) parts records zones index).
{ refine(creation_route_frozen route head q bs tx log msg fence first packet stop (add_interval piece packet stop)
dir parts records zones index M Path H Room Frozen Span (fun b len R=>or_introl R)
(or_intror(conj eq_refl eq_refl)) (runtime_subset head bs tx msg fence first _ owns T _) _).
- intros b len [I|[-> ->]];[exact(Sub b len I)|exact Packet].
- intros a (_ & Hi & b & len & [I|[-> ->]] & W).
+ exact(Keep b len I a W).
+ unfold contained_word in W;lia. }
split;[exact(history_frozen_limit _ _ _ _ _ _ _ AtHead)|].
destruct AtHead as(top & New & _ & Key & Ready).
exists top,parts,records,zones,index;split;[exact New|split;[exact Key|split;[exact Ready|]]].
destruct Frozen as(hp & Old & _).
intros ws item Live b len P;apply(Away ws item Live b len).
exists hp;split;[exact(proj1 Old)|].
destruct P as[D|I];[left|now right].
refine(directory_read_piece_origin route head hp top dir parts parts records zones Old _ b len D).
intros c k C a W;refine(Keep c k _ a W);exists hp;exact(conj(proj1 Old)(or_introl C)).
Qed.
End Qz369e.

Module Qz369f.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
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


Import Qz367e Qz3647 Qz35f7 Qz367f Qz3238 Qz17 Qz19d Qz1e18 Qz3391 Qz3388 Qz3484 Qz2b72 Qz2b8a Qz35fa Qz329b Qzd8a Qzf0a Qz2cd Qz9ec Qz353f Qz189c Qz1502 Qz4b.


Import Qz3680 Qz4b9 Qz199a Qz199e Qz1e17 Qz1e1e Qze7a Qz38f Qz33ab.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz365b.
Import Qz3681 Qz3692 Qz3691 Qzd68 Qzd62 Qz18be Qz436 Qz1830 Qz368e.
Import Qz3698 Qz1e19 Qz366e Qz9e0 Qz17f9 Qze5 Qz1 Qz5.
Import Qz3699 Qz369e Qz369b Qz2b72 Qz3666 Qz1cba Qz3a5 Qzde9 Qz162 Qz1a3 Qz9f7 Qz67b Qzd57 Qz9fd.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Variable route:S.
Definition creation_directory_steps (piece:word 64->N->Prop):=

forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~settled_root_entry head ->~matched_empty_root head ->
(forall b len,piece b len ->forall a,contained_word b len a ->memory head a=memory post a) /\
(forall ws0 item,live_cache head ws0 item ->forall b len,piece b len ->
forall c k,instance_segments item c k ->segment_apart b len c k)).


Theorem creation_layout_from_steps parts records zones index:
mapped route ->reached Qz3a5.route_site route process_child_tail after ->
heap_ptr_at route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->
history_frozen route dir (w2n tx) parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->
(forall b len,piece b len ->forall a,contained_word b len a ->memory after a=memory route a) ->
creation_directory_steps piece ->
creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet Read Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM.
destruct(Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM)as(Keep & Away).
refine(creation_cached_layout route head driver bs tx log msg fence first packet stop wide dir parts records zones index
M (reached_trans _ _ _ _ _ _ Path (reached_trans _ _ _ _ _ _ Hit Visit)) H Before Room Frozen Span Sub Packet
(proj1(proj1 Live)) _ Away).
destruct Ready as(_ & _ & _ & _ & Bank).
intros b len R a W;rewrite(Keep b len R a W),<-(Read b len R a W).
apply Bank;destruct(Span b len R)as(Lo & Hi);unfold contained_word in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Replay.
End Qz369f.

Module Qz36a0.
(* Reads fixed before a preparation keep their words. They sit inside the
   protected regions, either between the journal and the transaction record or
   between the witness world and the block record. *)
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
Import alignment.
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
Import Qz2c75 Qz338a Qz3392 Qz3391 Qz329b Qz3385 Qz3388 Qz4b.
Import HostMemory.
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
Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.
Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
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
Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.
Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
Import Qz3395 Qz3600 Qzf76 Qz1f18 Qz17 Qz19d Qz1a3 Qz1 Qz39b Qz6af.
Import Qz1a7a Qz3601 Qz1a78 Qz66d Qzefd Qz1a52 Qz11fa Qz30dc Qz170c Qz9f7 Qz18ac Qz6b5.
Import Qz35fa Qz35fb Qz35fc Qz3606 Qz3602 Qz3625 Qz3626 Qz360e Qz3635.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz368e.
Import Qz1f46 Qz99b Qz12f9.
Import Qz1717.
Import Qz99a.
Import Qz1cb6.
Import Qz22.
Import Qz46b.
(* rb *)
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(function_body guestFn_jset).
Class ReadPieces:Type:={read_piece:word 64->N->Prop;read_value:word 64->word_lab 64->Prop;read_world:word 64;read_block:word 64}.
Section Reads.
Context {reads:ReadPieces}.
Definition read_names (s:S):=
FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord read_block).
Definition read_band (log b:word 64) len:=
w2n log+journal_bytes<=w2n b \/(w2n read_world<=w2n b /\w2n b+len<=w2n read_block).
Definition reads_kept (log:word 64)(owns:word 64->N->Prop)(tx:word 64)(s:S):=
(forall b len,read_piece b len ->owns b len /\read_band log b len /\w2n b+len<=w2n tx) /\
(forall b len a,read_piece b len ->contained_word b len a ->read_value a(memory s a)) /\read_names s.
Definition untouched_reads (log:word 64)(owns:word 64->N->Prop)(s:S) tx fence:=untouched_storage s tx fence /\reads_kept log owns tx s.
Lemma read_names_kept (s t:S):
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->read_names s ->read_names t.
Proof. intros W B (Ws & Bs);split;[now rewrite W|now rewrite B]. Qed.
Lemma reads_keep (s t:S) log owns tx:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall b len a,read_piece b len ->contained_word b len a ->owns b len ->read_band log a 8 ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
reads_kept log owns tx s ->reads_kept log owns tx t.
Proof.
intros W Bk K (B & V & N0);split;[exact B|split;[|exact(read_names_kept s t W Bk N0)]].
intros b len a P C;destruct(B b len P)as(O & Lo & Hi).
rewrite(K b len a P C O);[exact(V b len a P C)| |].
- unfold contained_word in C;destruct Lo as[Lo|(Lo & Up)];[left|right];lia.
- unfold contained_word in C;lia.
Qed.
Lemma block_run (p:prog 64)(s t:S) r:
code s=guest_table ->keeps_key(strlit "bs")no_fresh_tx p=true ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C K Run.
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "bs") ltac:(cbn;tauto))as Keys;apply andb_true_iff in Keys as[Closed _].
exact(run_keeps_key _ _ Closed(p,s) C K r t Run).
Qed.
(* The world pointer is set once, before any block runs. *)

Lemma world_run (p:prog 64)(s t:S) r:
code s=guest_table ->keeps_key(strlit "ws")after_init_name p=true ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K Run;exact(run_keeps_key _ _ (proj1 ws_pointer_after_init)(p,s) C K r t Run). Qed.
Lemma world_reach (p q:prog 64)(s t:S):
code s=guest_table ->keeps_key(strlit "ws")after_init_name p=true ->reached p s q t ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K At;exact(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) p s q t C K At)). Qed.
Lemma same_journal {guard:word 64->N->Prop} bs msg tx log fence first (owns:word 64->N->Prop) (Bound:w2n log+journal_bytes<=w2n tx) (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->(untouched_reads log guard) s tx fence ->
fee_links tx log t /\(untouched_reads log guard) t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee (St & Reads).
destruct(Qz360e.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F & U).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(conj F(conj U(reads_keep _ _ _ _ _ ltac:(now rewrite Gl) ltac:(now rewrite Gl) _ Reads)));intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
(forall i,List.In i message_offsets ->gas_cell site msg i=gas_cell e msg i) ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
fee_links tx log e ->(untouched_reads log guard) e tx fence ->
fee_links tx log site /\(untouched_reads log guard) site tx fence.
Proof.
intros A B C D E F G H I J K L W Wk Fee (St & Reads).
destruct(Qz35fc.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
destruct A as(h0 & _ & _ & _ & P0 & _ & _ & BT0 & TF0 & FM0 & MF0 & FH0 & Bg0 & _).
pose proof(warm_heap_unique e h0 hp P0 C);subst h0.
pose proof(proj2(proj2 Reads))as(Wn & Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk F _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply J;destruct Lo as[Lo|(Lo & Up)];rewrite ?Bg0 in *;lia.
Qed.
Lemma fee_links_scratch {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
(forall w a,FLOOKUP(globals e)(strlit "ws")=Some(ValWord w) ->w2n w<=w2n a ->w2n a+8<=w2n bs ->w2n a+8<=w2n hp ->memory site a=memory e a) ->
fee_links tx log e ->(untouched_reads log guard) e tx fence ->
fee_links tx log site /\(untouched_reads log guard) site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Wk LowW Fee (St & Reads).
destruct(Qz3606.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe & U).
destruct G as(h0 & _ & _ & _ & P0 & _ & _ & BT0 & TF0 & FM0 & MF0 & FH0 & Bg0 & _).
pose proof(warm_heap_unique e h0 hp P0 H);subst h0.
pose proof(proj2(proj2 Reads))as(Wn & Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk K _ Reads)));intros b len a Pc Cw Ow Lo Hi.
destruct Lo as[Lo|(Lo & Up)];rewrite ?Bg0 in *;[apply O;lia|apply(LowW _ a Wn);lia].
Qed.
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
fee_links tx log s ->(untouched_reads log owns) s tx fence ->
fee_links tx log t /\(untouched_reads log owns) t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee (St & Reads).
destruct(Qz3602.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe & U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _ (world_run (function_body guestFn_htab_set) _ _ _ (proj1 E) eq_refl I) (block_run (function_body guestFn_htab_set) _ _ _ (proj1 E) eq_refl I) _ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(mark_keeps_regions s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I)b len a Ow Cw).
Qed.
Theorem mutable_set_rollback (s t:S)bs tx msg fence first owns log row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
owns bs 80 ->owns tx 72 ->owns log journal_bytes ->
List.In row tx_rows ->record_offset row<>32 ->
gas_cell s tx(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_query (record_key_size row) owns key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->(untouched_reads log owns) s tx fence ->
fee_links tx log t /\(untouched_reads log owns) t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee (St & Reads).
destruct(Qz3625.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe & U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _ (world_run (function_body guestFn_htab_set) _ _ _ (proj1 H) eq_refl M) (block_run (function_body guestFn_htab_set) _ _ _ (proj1 H) eq_refl M) _ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(mark_keeps_regions s t bs tx msg fence first owns (Some false) row dst key value ret A E G H I J K M)b len a Ow Cw).
Qed.
Theorem mutable_jset_rollback (s t:state 64 HostMemory.HostMemory)bs tx log msg fence first (owns:word 64->N->Prop) spec dst key val rv:
mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log journal_bytes ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->runtime_tables_owning s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
fee_links tx log s ->(untouched_reads log owns) s tx fence ->
fee_links tx log t /\(untouched_reads log owns) t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown (J & Cap) Before After Member Off Slot Mut Query Tab K0 Value R Run (Links & J0) St.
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
{ destruct St as(St & _);refine(untouched_by_frame s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold gas_cell;apply Write;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:reads_kept log owns tx en).
{ pose proof(proj2(proj2(proj2(proj2 St))))as Bn;rewrite Bs in Bn;injection Bn as Bn.
refine(reads_keep s en _ _ _ _ _ _ (proj2 St)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- apply Nm;now left.
- intros b len a _ _ _ Lo Hi;apply Write;destruct Lo as[Lo|(Lo & Up)];rewrite <-?Bn in *;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia) Field (path_mapped _ _ _ _ Ms Visit) T K V Query Exec (conj L Je) (conj Se Words))
as((Lf & Jf) & Sf).
split;[exact(conj(caller_table_links_frame fin t End Lf)(admission_journal_frame fin t tx log End Jf))|].
change((untouched_reads log owns) (state_frame t) tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
lookup_kept e site bs tx msg owns ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
fee_links tx log e ->(untouched_reads log guard) e tx fence ->
fee_links tx log site /\(untouched_reads log guard) site tx fence.
Proof.
intros A B C D E F G H I J K L Wk Fee (St & Reads).
destruct(Qz3635.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
destruct A as(h0 & _ & _ & _ & P0 & _ & _ & BT0 & TF0 & FM0 & MF0 & FH0 & Bg0 & _).
pose proof(warm_heap_unique e h0 hp P0 B);subst h0.
pose proof(proj2(proj2 Reads))as(Wn & Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk E _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply I;lia.
Qed.
Lemma reads_wider (s:S) log (owns more:word 64->N->Prop) tx fence:
(forall b len,owns b len ->more b len) ->untouched_reads log owns s tx fence ->untouched_reads log more s tx fence.
Proof. intros Sub (St & B & V);refine(conj St(conj _ V));intros b len P;destruct(B b len P)as(O & X);exact(conj(Sub b len O)X). Qed.
Lemma reads_narrow (s t:S) log (owns more:word 64->N->Prop) tx fence last:
untouched_reads log owns s tx last ->untouched_reads log more t tx fence ->untouched_reads log owns t tx fence.
Proof. intros (_ & B & _) (St & _ & V);exact(conj St(conj B V)). Qed.
Lemma reads_return (s t:S) log (owns more:word 64->N->Prop) tx fence (A:Prop):
untouched_reads log owns s tx fence ->A /\untouched_reads log more t tx fence ->A /\untouched_reads log owns t tx fence.
Proof. intros Old (L & New);exact(conj L(reads_narrow s t log owns more tx fence fence Old New)). Qed.
End Reads.

(* Any site that runs after initialization sees the world above every workspace. *)
Lemma world_order input ctxt s0 k p (x:S) w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
before_cut tail_marker ProofBatch0086.Qz1db0.journal_entry_mark ProofBatch0086.Qz1db0.before_journal_name p=false ->
reached Qz1d.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->witness_cache_after_workspaces start w.
Proof.
intros D start Cut At W.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Cut At)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)as(h & v & b & it & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Init) (proj2 ws_pointer_after_init)Path)),Name in W.
injection W as <-;exact Work.
Qed.

Ltac world_code := first
[assumption |match goal with M:mapped ?s |- code ?s=_ =>exact(proj1 M) end |match goal with M:mapped _ |- _ =>exact(proj1 M) end].
Ltac world_kept := first
[reflexivity
|match goal with G:globals ?t=_ |- FLOOKUP(globals ?t)_=_ =>rewrite G,?FLOOKUP_UPDATE;reflexivity end
|match goal with R:evaluate(?p,?s)=(_,?t) |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_ =>
exact(world_run p s t _ ltac:(world_code) ltac:(vm_compute;reflexivity) R) end
|match goal with R:reached ?p ?s ?q ?t |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_ =>
exact(world_reach p q s t ltac:(world_code) ltac:(vm_compute;reflexivity) R) end
|match goal with G:state_frame ?t=state_frame ?s |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_ =>
change(FLOOKUP(globals(state_frame t))(strlit "ws")=FLOOKUP(globals(state_frame s))(strlit "ws"));now rewrite G end].
End Qz36a0.

Module Qz36a1.
(* TransferJournal, for the reads fixed before the preparation. *)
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
Import Qz368e Qz36a0.
Import Qz3674 Qz3675 Qz3676 Qz3677 Qz3678.
Import Qz942.
Import Qz1830.
Import Qz9ec.
Import Qz2d7d.
Import Qz12f9.
(* zi *)
Section Reads.
Context {reads:ReadPieces}.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Definition fee_rows (msg:word 64)(owns:word 64->N->Prop)(tx log fence:word 64)(s:T):=fee_links tx log s /\(untouched_reads log owns) s tx fence.
Definition with_count rn (s:T):T:=set_globals ((globals s |+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn)) s.

Lemma with_count_same rn (s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) ->with_count rn s=s.
Proof.
intros H V;unfold with_count.
assert(E:(globals s |+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|].
rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ws"=key))as[<-|N1];[now rewrite V|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.

Lemma with_count_key rn (s:T) key:key<>journal_key ->key<>strlit "ws" ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intros N N1;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|].
rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ws"=key));[congruence|reflexivity]. Qed.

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
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros G Own [H E A Span B U D By W] Below Count Wk (Fee & St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E (proj1 Span) B U D By
(fun a Bound _=>W a Bound) Below Count (message_words_low s t bs tx msg fence first owns hp G H (fun a Fit _=>W a Fit)) Wk Fee St).
Qed.

Lemma counted_growth rn (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
fee_rows msg owns tx log fence(with_count rn s) ->fee_rows msg owns tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top (with_count_tables rn s _ _ _ _ _ _ G) Own (with_count_heap_frame rn s t hp top F) Below _ _);
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.

Lemma fee_rows_same (s t:T) bs tx log msg fence first owns:
w2n log+journal_bytes<=w2n tx ->runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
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
(forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->witness_cache_after_workspaces start w) ->
fee_rows msg owns tx log fence en ->fee_rows msg owns tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time WorkEn Rows.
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
pose proof(proj1(proj2(proj2(proj2(proj2 Rows)))))as WorldEn.
assert(Worlds:forall q x,reached getter en q x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord read_world)).
{ intros q x At;rewrite(world_reach getter q en x (proj1 Me) ltac:(vm_compute;reflexivity) At);exact WorldEn. }
assert(WorldMid:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run getter en mid _ (proj1 Me) ltac:(vm_compute;reflexivity) Run);exact WorldEn. }
rewrite <-(with_count_same rn mid End WorldMid).
refine(proj1(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter nonce_getter_checked (fun s=>fee_rows msg owns tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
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
rewrite(with_count_same rn call (Counts _ _ Inside)(Worlds _ _ Inside))in Q;destruct Q as(Fee & St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qz2f5.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)Inside)as(Kb & _).
rewrite(Qz2f5.run_keeps_key _ _ (proj1 read_count_check)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk (eq_trans(world_run setter call z _ (proj1 Mx) ltac:(vm_compute;reflexivity) Body)(Worlds _ _ Inside))).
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
rewrite(with_count_same rn x (Counts _ _ At)(Worlds _ _ At))in Q;destruct Q as(Fee & St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qz2f5.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At)as(Kb & _).
exact(Qz2f5.run_keeps_key _ _ (proj1 read_count_check)(child,x)(proj1 Mx) Kb _ _ Ev). }
rewrite(with_count_same rn z (eq_trans Zk (Counts _ _ At)) (eq_trans(world_run child x z _ (proj1 Mx) ltac:(destruct Kind as[->| ->];vm_compute;reflexivity) Ev)(Worlds _ _ At))).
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
(fun a Low Top _=>Old a Low Top) Below Zk
(world_run child x z _ (proj1 Mx) ltac:(destruct Kind as[->| ->];vm_compute;reflexivity) Ev)
ltac:(intros wx a Nwx Lox _ Top;
destruct(WorkEn wx (eq_trans(eq_sym(world_reach getter child en x (proj1 Me) ltac:(vm_compute;reflexivity) At))Nwx))as(Fr0 & _ & _ & nb & Nb & Nr);
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x wx D Origin At
ltac:(intros z0 Nz;pose proof(eq_trans(eq_sym Nb)Nz)as Eqn;injection Eqn as <-;exact Nr))as(nib0 & Bound0 & Gap0);
rewrite Bound in Bound0;injection Bound0 as <-;
destruct Kind as[->| ->];
[apply(witness_word_kept x z a v (proj1 Mx));[|exact Ev];
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia
|apply(witness_word_kept_sr x z a v (proj1 Mx));[|exact Ev];
apply(initialized_witness_word_sr input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia]) Fee St).
- rewrite(with_count_same rn en Count WorldEn);exact Rows.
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
fee_rows msg owns tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows msg owns tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo (J & Cap) Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows msg owns tx log fence s).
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
exact(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec tab key val value Mu Region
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
(forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->witness_cache_after_workspaces start w) ->
fee_rows msg owns tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows msg owns tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut WorkEn Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL & LB & BA & AT & AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(Below:w2n log+journal_bytes<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows msg owns tx log fence s).
set(R:=fun x:T=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Strong v).
{ intros u v h top Mu (Rows & Ru & Fu) Frame A I0 J W0.
split;[exact(commit_rows_heap_frame u v bs tx msg fence first _ h top (proj1 Ru) Area Frame Rows)|split].
- exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1 Ru) Region Frame Below J W0 Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G|now rewrite G]. }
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
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)
(fun w Nw=>WorkEn w(eq_trans(eq_sym(world_reach move getter en u (proj1 M) ltac:(vm_compute;reflexivity) At))Nw)) Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia) ltac:(lia) (Names u At) Reg Rows Ex Fu). }
apply(Extract t);refine(transfer_journal_workspace en t R ret M (Intro en M(conj InitialRows(conj Init Fee))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J W)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.

End Reads.
End Qz36a1.

Module Qz36a2.
(* The fee links and the untouched storage row at the driver head of an ordinary message. *)
Import Qz1e30 Qz5e6.
Import Qz18c6 Qz1e39.
Import Qz3399 Qz1e20.
Import Qz1e2a Qz339b Qz972 Qz67e.

Import Qz18c5.

Import Qzd6b Qzd62 Qz9ec.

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
Import Qz3674.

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
Import Qz3674.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz338e Qz33a8 Qz3385 Qz329b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3387 Qz33a9 Qz45b Qz2ee Qz33aa Qz67b Qze5.

Import alignment.
Import Qz469.
Import Qz33ab Qz3677.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4b.
Import Qz4d.
Import Qzec9.
Import Qz7f.
Import Qz4c.
Import Qz2f0.

Import Qzd57.
Import Qz3388 Qz353f Qz35fa Qz35fb Qz35fc Qz3606 Qzebd Qzdf9 Qz25ff Qz260e Qz3679 Qz368d.
Import Qz368e Qz36a0 Qz36a1.

Import Qz19d.
Import Qzd8b.
Import Qz4b3.
Import Qz1b65.
Import Qz945.
Import Qz3691 Qz3681 Qz365b Qz1e17.
Import Qz3674.
Section Reads.
Context {reads:ReadPieces}.
(* A precompile call at the root keeps every word from the witness cache up. *)
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->calls_here site(strlit "run_precompile")args ->
Qz7e.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init (Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(wd & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & End & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(world_dispatch_word input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns (block_key_address bs) (w2n wd) Le BsKey KeyLog
(Sub _ _ (or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _ (message_prefix_region _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End (proj1 Span) (All(strlit "bs") ltac:(cbn;tauto)) (All(strlit "ts") ltac:(cbn;tauto)) Dom Byte
(fun a Low High _=>Mem a Low High) Below (All journal_key (or_introl eq_refl)) (All (strlit "ws") ltac:(cbn;tauto)) ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as <-;apply Mem;lia) Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(function_body guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::startup_catalog_keys)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz1830 Qz436.
Theorem creation_started_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (post x en mid head:state 64 HostMemory.HostMemory) child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
unpaired_releases_from Qz1d.entry_call start cut ->saved_pair_words Qz1d.entry_call start cut ->payment_seeds start cut ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Qz18be.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post (function_body guestFn_modify_state_commit) q ->creation_journal_names q log) ->
reached Qz1d.entry_call start prepared post ->
reached prepared post process_launch_tail x ->cut<=clock x ->state_frame en=state_frame x ->
reached prepared post (function_body guestFn_frame_start)en ->
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->state_frame head=state_frame mid ->startup_geometry en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg owns tx log fence en ->
Live head /\fee_rows msg owns tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn & Fr & Empty & rec & Name & Low & Gap) Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & ? & ? & ? & _);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below (proj1(proj1 Lu)) Region
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J W0 Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1(proj1 Lu)) Region F Below J W0 Fu). }
assert(RX:reached Qz1d.entry_call start process_launch_tail x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(reached_trans _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal (@globals 64 _) In:globals en=globals x)as Gen.
assert(ActiveX:active_child x child)by(unfold active_child in *;now rewrite <-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gen.
enough(Live mid /\Rows mid)as(Lm & Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(quiet_system_message en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1 & os1 & fs1 & ws1 & Ptr1 & Align1 & High1 & _).
destruct(quiet_start_heap_frame en mid child rec rv hp1 (strlit "journal_n"::strlit "ws"::startup_catalog_keys)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _ (or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed (K _ (or_introl eq_refl)) (K _ (or_intror(or_introl eq_refl))) FeeEn)].
split;[|exact(conj Cm Pm)].
refine(registered_table_heap_frame en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me (proj1 Initial) Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u /\Rows u).
refine(journal_start_from_prologue Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E (Lu & Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words (Lu & Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q (or_intror I0)) Words Lu)|].
pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _ (Keys _ (or_introl eq_refl)) (Keys (strlit "ws") ltac:(cbn;tauto)) Fu).
constructor;[exact Ph|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(reached_return_time _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:active_child u child).
{ unfold active_child;rewrite(f_equal (@globals 64 _) SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal memory_globals SameU) (f_equal memaddrs SameU) (f_equal be SameU) Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut (path_mapped _ _ _ _ Me Site) ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:Qz18be.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qz3390.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P (reached_trans _ _ _ _ _ _ RootEn Site) O
(fun q R=>Names q (reached_trans _ _ _ _ _ _ FromP R))
Geo (path_mapped _ _ _ _ Me Site) Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D (reached_trans _ _ _ _ _ _ RootEn Site) ActiveU Fr ltac:(lia) ArrLo)as Dispatch.
assert(Emit:forall rn,cache_prologue_writer(fun q=>Live q /\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(launched_cache_emitter input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia) RX Evx Cur
(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In) Body Finished ltac:(lia) _ _).
- intros y0 (((Group & _) & _) & _).
destruct Group as(hp2 & os2 & fs2 & ws2 & Ptr2 & Align2 & High2 & _);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys (Lx & Fx);pose proof Lx as(Registered & ColdX & CacheX).
split.
+ split.
* refine(registered_table_heap_frame x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
* exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _ (or_introl eq_refl)) ColdX CacheX).
+ exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top (proj1 Registered) Region Framed Below Fx). }
refine(cache_prologue_from_writers Step u z0 r cut _ (path_mapped _ _ _ _ Me Site)
(conj LiveU (FrameRows en u SameU Initial FeeEn)) Body Finished ltac:(lia) (conj _(conj _ _))).
+ intros x0 y0 Mx0 (Gl0 & Dom & Byte & Words) (Lu & Fu).
split.
* refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
* pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0) ltac:(now rewrite Gl0) Fu).
constructor;[exact Ph|unfold heap_ptr_at;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(path_code _ _ (proj1 Mu) _ _ At0)as C.
assert(B0:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x0 y0 (strlit "move_ether") args _ ls rt v C ltac:(vm_compute;reflexivity) Enter Run0 Flow)as(value & ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr & sender & recipient & Sn & Rc & QS & QR).
assert(O0:Qz3674.wrapper_packet_origin start cut (function_body guestFn_move_ether) (set_locals ls(dec_clock x0)) msg packet).
{ destruct O as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj (N.le_trans _ _ _ C0 (N.le_trans _ _ _ Bound (N.le_sub_l _ _)))(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia) ltac:(lia) ltac:(lia) O0 (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ RootEn Site) Visit) Room Cover BsKey KeyLog
Sn Rc QS QR (fun q R=>Names q (reached_trans _ _ _ _ _ _ FromP (reached_trans _ _ _ _ _ _ Visit R))) Geo Cr (proj1 Lx) Run0 Time0
ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1 & it & ow & by0 & _ & _ & _ & _ & Wk1 & _ & (h1 & _ & _ & _ & _ & Nm1 & _) & _);
pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as <-;exact Wk1) Fx))).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(reached_trans _ _ _ _ _ _ RootEn Site) ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
pose proof(proj2(proj1 Fx))as(_ & rn & Count & _).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(path_code _ _ (proj1 Mu) _ _ At0)as C.
assert(B0:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1247.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as World0.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx (eq_rect_r Rows Fx (with_count_same rn _ Count World0))))as(Ly & Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key (or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(run_keeps_key _ _ Cl (function_body guestFn_emit_transfer_log,set_locals ls(dec_clock x0)) C Em _ _ Run0);exact Count. }
assert(World1:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite (world_run (function_body guestFn_emit_transfer_log) (set_locals ls(dec_clock x0)) y0 _ C ltac:(vm_compute;reflexivity) Run0);exact World0. }
rewrite(with_count_same rn y0 End World1)in Fy;exact Fy.
Qed.

End Reads.
End Qz36a2.

Module Qz36a3.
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
Import Qz1cba Qz21b1 Qz268e Qz13e7 Qzdb Qz50 Qzefa Qz2b8b Qzf0b Qz5 Qz67b Qz9fd Qz1a40 Qz162 Qz9f7 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f40 Qz1f3c Qz46 Qz183 Qzc31 Qz2ba8.

Lemma cache_low_range (s:S) w bs item:
live_cache s w item ->cache_placed s w bs ->
w2n w+40<=w2n(table_address item) /\w2n(table_address item)+88<=w2n bs.
Proof.
intros(h & _ & _ & _ & _ & _ & (_ & Slot) & _ & Low & _)
(lo & hi & _ & tab & bound & kinds & live & child & Cell & End & _).
unfold gas_cell in Slot;rewrite Slot in Cell;injection Cell as <-;auto.
Qed.

Lemma cache_low_identity (s t:S) w bs item:
live_cache s w item ->cache_placed s w bs ->
FLOOKUP(globals t)(strlit "ws")=Some(ValWord w) ->
(forall a,w2n w<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
forall v q,live_cache t v q ->v=w /\q=item.
Proof.
intros L P Key Keep v q T.
destruct(cache_low_range s w bs item L P)as(Low & High).
destruct L as(h & _ & _ & _ & _ & _ & (_ & Slot) & _ & _ & R).
destruct T as(k & _ & _ & _ & _ & K & (_ & Q) & _ & _ & Ready).
rewrite Key in K;injection K as <-;split;[reflexivity|].
assert(E:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
gas_cell t b i=gas_cell s b i).
{ intros b i A B;unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
rewrite E,Slot in Q by lia;injection Q as Addr.
rewrite <-(read_reusable_instance t k q (fresh_instance_is_reusable t k q Ready)),
<-(read_reusable_instance s h item (fresh_instance_is_reusable s h item R)).
unfold read_table_instance,read_table_word.
rewrite <-Addr;now rewrite !E by lia.
Qed.
End Qz36a3.

Module Qz36a4.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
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


Import Qz367e Qz3647 Qz35f7 Qz367f Qz3238 Qz17 Qz19d Qz1e18 Qz3391 Qz3388 Qz3484 Qz2b72 Qz2b8a Qz35fa Qz329b Qzd8a Qzf0a Qz2cd Qz9ec Qz353f Qz189c Qz1502 Qz4b.


Import Qz3680 Qz4b9 Qz199a Qz199e Qz1e17 Qz1e1e Qze7a Qz38f Qz33ab.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz365b.
Import Qz3681 Qz3692 Qz3691 Qzd68 Qzd62 Qz18be Qz436 Qz1830 Qz368e.
Import Qz3698 Qz1e19 Qz366e Qz9e0 Qz17f9 Qze5 Qz1 Qz5.
Import Qz3699 Qz369e Qz369b Qz2b72 Qz3666 Qz1cba Qz3a5 Qzde9 Qz162 Qz1a3 Qz9f7 Qz67b Qzd57 Qz9fd.
Import Qz369f Qz36a0 Qz36a2.

Import Qz36a3 Qz2ba8 Qz1f40 Qz21b1 Qz50 Qz338e.
Lemma cache_zone_tables (s:S) bs tx msg fence first (wide:word 64->N->Prop) world item:
runtime_tables_owning s bs tx msg fence first wide ->
wide(n2w 88)(w2n bs+80-88) ->live_cache s world item ->cache_placed s world bs ->
runtime_tables_owning s bs tx msg fence first
(fun b len=>wide b len \/ (b=world /\len=w2n bs-w2n world)).
Proof.
intros(h & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & B & T & O & F & M & (Rows & Pairs) & ND & Size) Prefix L P.
destruct(cache_low_range s world bs item L P)as(Low & High).
destruct L as(_ & _ & _ & _ & W & _).
assert(Min:88<=w2n world)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
exists h,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj O(conj F(conj M(conj (conj _ Pairs)(conj ND _))))))))))))))).
- intros r I;destruct(Rows r I)as(R & Q);split;[exact R|].
intros b len c k [X|[-> ->]] Seg;[exact(Q b len c k X Seg)|].
specialize(Q _ _ c k Prefix Seg);unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Q;lia.
- intros b len [X|[-> ->]];[exact(Size b len X)|lia].
Qed.

Lemma transfer_fields_extend (s:S) msg tx fence frame (wide ext:word 64->N->Prop):
(forall b len,wide b len ->ext b len) ->
transfer_fields s msg tx fence frame wide ->transfer_fields s msg tx fence frame ext.
Proof.
intros Sub (Rows & Slot & Src & Dst).
assert(G:forall addr,owned_query 20 wide addr ->owned_query 20 ext addr).
{ intros addr (B & K);split;[exact B|];intros a W;destruct(K a W)as(b & len & O & C);exists b,len;exact(conj(Sub b len O)C). }
split;[exact Rows|split;[exact Slot|]];destruct Src as(x & X & LX);destruct Dst as(y & Y & LY).
split;[exists x;exact(conj X(G x LX))|exists y;exact(conj Y(G y LY))].
Qed.
End Qz36a4.

Module Qz36a5.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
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


Import Qz367e Qz3647 Qz35f7 Qz367f Qz3238 Qz17 Qz19d Qz1e18 Qz3391 Qz3388 Qz3484 Qz2b72 Qz2b8a Qz35fa Qz329b Qzd8a Qzf0a Qz2cd Qz9ec Qz353f Qz189c Qz1502 Qz4b.


Import Qz3680 Qz4b9 Qz199a Qz199e Qz1e17 Qz1e1e Qze7a Qz38f Qz33ab.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz365b.
Import Qz3681 Qz3692 Qz3691 Qzd68 Qzd62 Qz18be Qz436 Qz1830 Qz368e.
Import Qz3698 Qz1e19 Qz366e Qz9e0 Qz17f9 Qze5 Qz1 Qz5.
Import Qz3699 Qz369e Qz369b Qz2b72 Qz3666 Qz1cba Qz3a5 Qzde9 Qz162 Qz1a3 Qz9f7 Qz67b Qzd57 Qz9fd.
Import Qz369f Qz36a0 Qz36a2.
Import Qz3690 Qz36a4 Qz36a3 Qz2ba8.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Theorem creation_directory_from_cache input ctxt s0 k (piece:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall p q,reached process_child_tail after p q ->creation_journal_names q log) ->
reached Qz1d.entry_call start process_child_tail after ->lower<=clock last ->
(forall b len,piece b len ->wide b len) ->
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->outside_cache after b len) ->
creation_directory_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame piece.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Sub Span Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM.

pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto) ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_ & ? & ? & ? & _);lia) Run Live Ready Visit)
as(x & en & mid & rv & PX & Tx & In & At & Ev & T & H & Geometry & Initial & (Fee & St) & Fields & Words & Same & Saved).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o & l & ret & V & E & Ex & C & N & Hp & Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(proj1(proj1 Initial))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
pose proof(proj1(proj2 Initial))as(world & item & _ & Place & Cache & _).
pose proof Cache as(_ & _ & _ & _ & _ & W & _).
destruct(cache_low_range en world bs item Cache Place)as(Low & High).
set(zone:=fun (b:word 64)(len:N)=>b=world /\len=w2n bs-w2n world).
set(ext:=fun b len=>wide b len \/zone b len).
set(R:=Build_ReadPieces (fun b len=>piece b len \/zone b len) (fun a v=>v=memory en a) world bs).
assert(K:@reads_kept R log ext tx en).
{ split;[|exact(conj(fun b len a _ _=>eq_refl)(conj W Bs))].
intros b len [I|[-> ->]].
- destruct(Span b len I)as(Lo & Hi);exact(conj(or_introl(Sub b len I))(conj(or_introl Lo)Hi)).
- pose proof(proj1(proj1 Initial))as(_ & _ & _ & _ & _ & _ & _ & BT & _).
split;[right;split;reflexivity|split;[right;cbn;split;lia|lia]]. }
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(cache_zone_tables en bs tx msg fence first wide world item (proj1(proj1 Initial)) Prefix Cache Place)as Large.
pose proof(@creation_started_reads R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop ext post x en mid head frame rv D)as Step.
rewrite <-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room (fun b len I=>or_introl(Cover b len I)) Origin
(fun q R0=>Names _ q (reached_trans _ _ _ _ _ _ To R0)) Rp PX Tx In At Ev T H Geometry
(conj(conj Large(proj2(proj1 Initial)))(proj2 Initial))
(transfer_fields_extend en msg tx fence frame wide ext (fun b len I=>or_introl I) Fields)
(conj Fee(conj St K)))as(_ & _ & _ & _ & Final & Key & _).
split.
- intros b len I a A;destruct Ready as(_ & _ & _ & _ & Kept).
destruct(Span b len I)as(Lo & Hi);unfold contained_word in A.
assert(Band:creation_band tx log wide a)by(split;[lia|split;[lia|exists b,len;exact(conj(Sub b len I)A)]]).
exact(eq_trans(Final b len a (or_introl I) A)(eq_trans(Saved a Band)(eq_sym(Kept a Band)))).
- intros v q L b len I.
assert(LowKeep:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory head a=memory en a).
{ intros a A B;apply(Final world (w2n bs-w2n world) a (or_intror(conj eq_refl eq_refl)));unfold contained_word;lia. }
destruct(cache_low_identity en head world bs item Cache Place Key LowKeep v q L)as(-> & ->).
exact(Layout b len I world item (Same world item Cache)).
Qed.
End Replay.
End Qz36a5.

Module Qz36a6.
Import panLang.
Import Qz35f7.
Import Qz30d3.
Import Qz3482 Qz347f Qz342e Qz199e Qz199a.
Import Qz360d.
Import Qz6b7.
Import Qz3609 Qz173e Qz1502 Qzd5c Qzd57.
Import Qz31f Qz4b5 Qz35fd Qz360e Qz18bf Qz45b Qz7e Qz51 Qz4b9.
Import Qz360f Qz26e9.
Import Qz3543 Qz18a0.
Import Qz3577.
Import Qz35fb.
Import Qz35fa Qz353f Qz18bb Qzd6c.
Import Qz3610 Qz3428 Qz191e Qz1e1c Qze01 Qz38f Qz2a3 Qz189c Qz3388 Qzd8a Qzd62.
Import Qz3611.
Import Qz1915.
Import Qzd2f.
Import Qz3646.
Import Qz3640.
Import Qz1830 Qz436 Qz9ec.
Import Qz18c6 Qz1e20 Qz360c Qz3393.
Import Qz156d.
Import Qz1e1f.
Import Qz33a8.
Import Qz339f Qz3391.
Import Qz18f8.
Import Qz3238.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz19d Qz7e Qz50 Qz1a3 Qz17 Qz4b9 Qz9df Qz9e0 Qz19b Qz2a3 Qz1573 Qz18be Qz18a9 Qzf0b Qz1757 Qz1552 Qzd6b Qzd68 Qzd62 Qz1822 Qz162 Qz1793 Qz18a3 Qzdb Qz2ff Qz46 Qzde9 Qz1599 Qz4b Qz60f Qz1e18 Qz22 Qz3 Qz5 Qz1.
Import Qz6b0 Qz9fd Qzd66 Qzd6c Qzdea Qze89 Qz18a4.
Open Scope N_scope.


Import HostMemory.
Import Qz1e19 Qz338e Qz329b Qz3385 Qz35f6 Qz2f5 Qz9ae Qz2f4 Qz14f7.
Local Opaque evaluate guest_table guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init process_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem process_cache_from_tail (Post:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1d.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
(forall after last hp,reached process_body en process_child_tail after ->table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
creation_cache after bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start after bs arr tx msg fence first packet ->
Post last) ->
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->Post mid.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base owns registered
Origin Root Run Cut Name MsgEnd Span (Group & Catalog) Seed Live Tail PostFrame.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(process_heap_after_open_jstor input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia) Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower process_child_tail after msg packet).
{ destruct Origin as(site & ls & ret & R & E & V & T & Local & Heap & To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(registered_table_heap_frame en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog) PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ (proj1 M) _ _ Root) open_process_keeps_cache_pointer Visit))as WsAfter.
destruct(packet_cache_open start en after hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame WsAfter Seed Live)
as(Cold & Current).
apply(PostFrame last mid Exit).
exact(Tail after last hp Visit Frame Keys OriginAfter
(reached_trans _ _ _ _ _ _ Root Visit) Exec Time Cur Child Named Layout Saved Link
(Handles(runtime_access_handles en bs tx msg fence first owns Group)) MsgEnd Span After Cold Current).
Qed.

Import Qz357a Qz32a3 Qz13e7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz33ab.
Import Qz3257 Qz3253 Qz34eb.
Import Qz3456.
Import Qz3457.
Import Qz3647.
Import Qz3648 Qz2d70 Qz1fe9.
Import Qz3659 Qz3471 Qz365c Qz364d Qz2f0 Qz437 Qz365f Qz3299 Qz3168 Qz2d73 Qz2d72 Qz3140 Qz329a Qz3115 Qz3295 Qz3154 Qz3a5 Qz260e Qz1559 Qz6d6 Qz4be Qz18b1 Qz18a0 Qz18f8.
Import Qz3663 Qz12c7 Qz4d0 Qz3664 Qz2dac Qz189c Qz18bb Qz18f6 Qz2a3.
Import Qz3665 Qz3682 Qz3391 Qz1a74.

Import Qz2d75 Qz1741 Qz191 Qzd95 Qz4d1 Qz2640.
Import Qz365b Qz368c Qz367c.
Import Qz3681 Qz3699 Qz3484 Qz19a2.
Import Qz369b Qz2b72 Qz369a Qz369c.
Import Qz369d Qz3666.
Import Qz369f.
Import Qz2b73 Qz2ba7 Qz36a5 Qz3690 Qz2ba8.
Section Children.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_tail (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1d.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
forall after last hp,reached process_body en process_child_tail after ->table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
creation_cache after bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start after bs arr tx msg fence first packet ->
fee_links tx log after ->untouched_storage after tx fence ->
(depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after last frame).

Definition wrapper_tail_children site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->fee_links tx log entry ->
(sourceBase<=w2n ptr ->process_cache_tail entry msg tx log buf dir floor fence first owns) /\
(ptr=n2w 0 ->history_reads_within entry dir (bounded_reads (outside_cache entry) tx) /\message_warm_order entry msg /\
ordinary_range_roots start (lower+1) /\ordinary_range_debits start (lower+1))).


End Children.

Theorem prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop (more:word 64->N->Prop) (after last:S) frame (ready:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->input_nibble_order start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
creation_journal_bounds bs tx log bo arr floor ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->more b len) ->
replay_sites_for start lower bo arr pl rows n bs ws ready msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->
Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->
process_cache_exit start finish bs arr tx msg fence first packet /\
((settled_root_entry head \/matched_empty_root head ->
Qz3658.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->
Qz3658.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect Drive.
intros post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ AtAfter (reached_trans _ _ _ _ _ _ AtPost VisitHead)))as HeadMap.
destruct(wrapper_under_output input ctxt s0 k lower process_child_tail after msg packet D AfterOrigin)
as(output & InitOut & FromOut).
pose proof(reached_trans _ _ _ _ _ _ AtPost VisitHead)as DriverAt.
assert(Sites:forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qz34d.finish_body en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower history_setter_cells).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (Rx & Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(history_publication_high input ctxt s0 k lower Qz34d.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit) _
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit)))
(reached_trans _ _ _ _ _ _ AtAfter Hit) Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qz34d.finish_body en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower (history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (Rx & Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(history_publication_heap input ctxt s0 k lower Qz34d.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit) _
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit)))
(reached_trans _ _ _ _ _ _ AtAfter Hit) Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qz34d.finish_body en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower (ordinary_setter_low start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (Rx & Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(ordinary_setter_from_inputs input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit)))
(reached_trans _ _ _ _ _ _ AtAfter Hit) Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia)
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))
(fun p st Hit=>JournalAt p st (reached_trans _ _ _ _ _ _ DriverAt Hit)) M Seeds
(reached_trans _ _ _ _ _ _ AtAfter (reached_trans _ _ _ _ _ _ AtPost VisitHead)) DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_ & LBound & _);lia) (Geo)
(ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap (Geo)
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Before Publish HeapPublish LowPublish
(fun b len R=>Protect b len (or_introl R)) ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia)
HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M (reached_trans _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia) NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st (reached_trans _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead) Sites).
refine(Qz3689.reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M (reached_trans _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia) NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st (reached_trans _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead) Sites).
Qed.

Theorem prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop (more:word 64->N->Prop) (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->input_nibble_order start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
creation_journal_bounds bs tx log bo arr floor ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->more b len) ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->
Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->
prepared_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more post frame.
Proof.
intros D start M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live head finish out Visit Body Cut Current.
exact(proj1(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame (fun _=>True)
D M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live Logic.I head finish out Visit Body Cut Current)).
Qed.




Import Qz46 Qz18a4.
Lemma matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop
(base wide:word 64->N->Prop) frame (x h t:S) hp:
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,base b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Qz3388.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start x ->
transfer_fields x msg tx fence frame wide ->
caller_table_links x ->payment_bag x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->state_frame h=state_frame x ->table_heap_frame h t hp hp ->
(forall k,List.In k Qz3668.reservoir_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Qz3658.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base t.
Proof.
intros Geo Inc Own Room Live (_ & _ & _ & key & Field & Query) Links Bag M Eq Heap Names.
pose proof(proj1(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x h Eq Live))as R.
pose proof(registered_table_heap_frame h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M R Own Room Heap
(Names _ ltac:(right;right;right;left;reflexivity))
(Names _ ltac:(right;right;right;right;left;reflexivity)))as(Tables & Reg).
split.
- refine(Qz3653.restore_input_heap _ _ _ _ _ _ _ _ _ _ _ _ _ Geo h t hp hp Heap _
(Qz3653.restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x h Eq (conj Links Bag))).
intros k K;apply Names;do 5 right;exact K.
- split;[exact(conj(runtime_subset t bs tx msg fence first base wide Tables Inc)Reg)|].
exists key,wide;split;[|exact(conj Tables Query)].
pose proof(proj1 R)as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fit & EndHeap & _).
pose proof(table_heap_before _ _ _ _ Heap)as H;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
unfold gas_cell;rewrite(table_older_words _ _ _ _ Heap)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
now rewrite(f_equal (@memory _ _) Eq:memory h=memory x).
Qed.

Theorem tail_cache_children input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site ->
invocation_fee_links site ->wrapper_tail_children start lower bo arr pl rows n bs ws site ls ret val ->
wrapper_cache_children start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros D start U P Seeds DigBefore NibOrder Sponge PlBs KeyBo Inv FeeSite Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
assert(FeeStart:fee_links tx log s).
{ pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj2 Journal)as(BsLog & LogBo & BoArr & ArrTx & _).
destruct(FeeSite bs tx log Bs Ts (proj1(proj1 Journal)) ltac:(lia) ltac:(lia))as(Ln & OwnJ).
exact(conj(caller_table_links_frame site s eq_refl Ln)(admission_journal_frame site s tx log eq_refl OwnJ)). }
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache FeeStart)as(Process & Create).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof Layout as(_ & _ & _ & _ & _ & Sk0 & Log0 & _).
assert(KeyLog:w2n(block_key_address bs)+64<=w2n log).
{ pose proof Inv as(_ & All).
destruct(All ws eq_refl)as(_ & idxJ & _).
destruct idxJ as(idx & heap0 & sk & j & owner & tab & _ & SK & J & Cap & _ & After & _).
change(FLOOKUP(globals site)sk_key=Some(ValWord(block_key_address bs)))in Sk0.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Log0.
rewrite Sk0 in SK;injection SK as <-;rewrite Log0 in J;injection J as <-;exact After. }
split.
2:{ intro Zero;pose proof(proj2 Journal)as(BL0 & LB0 & BA0 & AX0 & _).
destruct(Create Zero)as(Limit & Order & Roots & Debits).
intros route last packet stop small reg0 Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init0 Cold0 Live.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & TxFit & Fence & _).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & EntryCatalog).
assert(RouteLimit:history_reads_within route dir(bounded_reads (outside_cache s) tx)).
{ refine(creation_route_limit s route bs pl rows n bo arr tx log buf ws dir floor (w2n fence) packet stop (outside_cache s)
(path_mapped _ _ _ _ M At) EntryCatalog Limit ltac:(lia) Prefix _ _);apply Keys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
destruct(creation_route_regions site route bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (outside_cache s)
Seed Warm (proj2 Journal) Tables SiteFrame Span (fun k I=>Keys k (or_intror(or_intror I))) RouteLimit)
as(parts & records & zones & index & Frozen & PieceBounds & Protected & Big & Group0).
assert(ApartRoute:forall b len,frozen_piece route dir parts records zones index b len ->outside_cache route b len).
{ intros b len I w q Z;apply(Protected b len I w q).
destruct Owned as(world & item & _ & Place & L0 & _).
refine(open_cache_back s route bs packet stop world item Prefix ltac:(lia) _ L0 Place w q Z).
apply GKeep;unfold storage_globals;cbn;tauto. }
set(extended:=fun b len=>owns b len \/frozen_piece route dir parts records zones index b len)in *.
set(base:=add_interval extended packet stop)in *.
pose proof(conj Group0(proj2 Init0))as Init.
clear Tables Create;rename Big into Tables.
refine(creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first extended D M BL0 ltac:(lia)
route last packet stop Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init Cold0 Live _).
intros cold exit.
assert(Outer:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Named Null Body)). }
split.
2:{ intros en mid v To Ex T Name Reg Prior Before DeployBack (FeeCreation & J0 & DeployKeep) Ln Bag.
pose proof(reached_trans _ _ _ _ _ _ Outer To)as Path.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Root.
assert(Src:wrapper_packet_origin start lower (function_body guestFn_process_create_message) en msg packet).
{ destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J Path))))))). }
assert(Nm:creation_journal_names en log).
{ assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M At).
exact(creation_journal_reached message_wrapper s _ en log (proj1 Ms)
ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ ToRoute Path) (proj1 Journal)). }
pose proof(proj2 Journal)as(BL & LB & BA & AX & AF).
assert(Writers:creation_exit_steps start en lower bs arr tx msg fence first packet).
{ refine(root_exit_steps start en lower bs arr tx msg fence first packet pl rows n bo log buf ws dir floor stop base
M (declaration_base _ _ _ D) U P Root (proj2 Journal) (or_intror(conj eq_refl eq_refl)) Room _ _).
2:{ intros st ls0 rt0 fr z AtBind Rst Ent call LocalMsg Eval Tz.
pose proof(entry_reached _ en _ st (strlit "process_message") _ process_body ls0 rt0 Rst
ltac:(split;reflexivity) Ent)as VisitCall.
assert(OriginCall:wrapper_packet_origin start lower process_body call msg packet).
{ destruct Src as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J VisitCall))))))). }
assert(SiteTime:lower<=clock st).
{ pose proof(evaluate_clock _ _ _ _ Eval)as Ct;change(clock z<=clock st-1)in Ct;lia. }
assert(ProtectBase:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->base b len).
{ intros p l [R|R];[left;left;left;left;exact R|right;exact R]. }
destruct(creation_prefix_registered input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ProtectBase (proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(TablesCall & LinksCall).
destruct(creation_prefix_caches input ctxt s0 k lower en st call msg packet bs pl rows n bo arr tx log buf fence first base stop
D U P Src Name J0 Ln BL ltac:(lia) ltac:(lia) ltac:(lia) AtBind SiteTime eq_refl Bag (proj1 TablesCall)
(or_intror(conj eq_refl eq_refl)) Span Before)as(BagCall & CC & PC & PrefixBack).
set(Post:=fun x:S=>process_cache_exit start x bs arr tx msg fence first packet /\
Qz3658.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base x).
assert(FrPost:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Eq (Q & R).
exact(conj(process_exit_frame start x y bs arr tx msg fence first packet Eq Q)
(Qz3687.root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base (proj2 Journal) x y Eq R)). }
refine(process_cache_from_tail Post input ctxt s0 k lower bo arr pl rows n bs ws D U P
call z fr msg tx log buf dir floor fence first packet stop extended OriginCall
(reached_trans _ _ _ _ _ _ Root VisitCall) Eval Tz LocalMsg Room Span TablesCall CC PC
_ FrPost).
intros after last0 hp Visit0 HF Keys0 Orig0 At0 Run0 Cut0 Cur Child Named0 Layout0 Captured Link Handles Before0 Size Reg0 Cold1 Current.
destruct(creation_transfer_origin input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ProtectBase (proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg after hp fr HF Link)
as(wide & Inc & Group & Env & Empty0 & Zero0 & Placement & Transfer & MsgKeep & ReadKeep).
assert(WrapperKeep:forall a,Qz67b.contained_word msg 176 a ->memory after a=memory s a).
{ intros a W;rewrite(MsgKeep a W),(DeployKeep a (or_introl W)).
destruct Prefix as[_ _ _ _ _ _ _ _ Older];apply Older;unfold Qz67b.contained_word in W;lia. }
assert(BK:w2n bs+80<=w2n(block_key_address bs)).
{ apply block_key_above_record;destruct(proj1 Reg)as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _);lia. }
pose proof(creation_prefix_fee input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ProtectBase (proj2 Journal)
BK KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeCreation)as FeeCall.
assert(FeeOpened:nonce_fee tx log fence after).
{ refine(Qz3679.fee_rows_growth call after bs tx log msg fence first base hp hp
(proj1 TablesCall) _ HF ltac:(lia) _ FeeCall).
- apply ProtectBase;left;right;auto.
- apply Keys0;unfold opening_catalog_names_jstor;cbn;tauto. }
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len H;apply Inc,ProtectBase,H).
assert(Names0:forall p a,reached process_child_tail after p a ->creation_journal_names a log).
{ intros p a Hit;refine(creation_journal_reached Qz4d0.creation_body en p a log (path_code _ _ (proj1 M) _ _ Root)
ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ VisitCall (reached_trans _ _ _ _ _ _ Visit0 Hit)) Nm). }
assert(ApartHead:forall b len,frozen_piece route dir parts records zones index b len ->outside_cache after b len).
{ intros b len I w q Z.
apply(ApartRoute b len I w q),DeployBack,PrefixBack.
destruct CC as(world & item & _ & Place & L0 & _).
pose proof(proj1 TablesCall)as(g & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ HF)as P0.
unfold heap_ptr_at in Ptr,P0;rewrite P0 in Ptr;injection Ptr as <-.
refine(open_cache_back call after bs hp hp world item HF ltac:(lia) _ L0 Place w q Z).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0)). }
pose proof(creation_directory_from_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k (frozen_piece route dir parts records zones index) D eq_refl U P Seeds NibOrder Sponge PlBs
(proj2 Journal) BK KeyLog Room Protect Orig0 Names0 At0 Cut0
(fun b len W=>Inc b len (or_introl(or_intror W))) PieceBounds ApartHead)as LayoutSteps.
assert(LayoutLaunch:creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr).
{ refine(creation_layout_from_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
route parts records zones index (path_mapped _ _ _ _ M Visit)
(reached_trans _ _ _ _ _ _ Path (reached_trans _ _ _ _ _ _ VisitCall Visit0)) (table_heap_after _ _ _ _ Prefix)
ltac:(lia) ltac:(lia) Frozen PieceBounds (fun b len W=>Inc b len (or_introl(or_intror W)))
(Inc _ _ (or_intror(conj eq_refl eq_refl))) _ LayoutSteps).
intros b len W a A0.
destruct(PieceBounds b len W)as(Lo & Hi);unfold Qz67b.contained_word in A0.
assert(R:base b len)by(left;right;exact W).
rewrite(ReadKeep b len a R A0 ltac:(lia) ltac:(lia)).
apply DeployKeep;right;split;[lia|split;[lia|exists b,len;exact(conj R A0)]]. }
assert(SrcBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (N.le_trans _ _ (w2n bs) Sponge ltac:(lia))).
pose proof(creation_launch_with_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k D eq_refl U P Seeds NibOrder Sponge PlBs (proj2 Journal) BK KeyLog Room Protect Orig0 Names0 At0 Cut0 Layout0 Child Named0 Link Group LayoutLaunch)as Launch.
pose proof(creation_replay_from_heads start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k s D eq_refl At0 U P Seeds Roots Debits Room SrcBs BL ltac:(lia) Names0 Order WrapperKeep Placement Transfer Launch)
as(Drive & Inactive).
assert(Bundle:payment_bag after bs pl rows n bo arr tx log buf msg fence first).
{ destruct BagCall as(world & kb & X & Old);exists world,kb,X.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0))as WsAfter.
destruct HF as[Ptr0 Ptr1 Align0 Span0 _ _ Dom Byte Older].
refine(ordinary_world_bundle call after hp hp bs pl rows n bo arr tx log buf msg fence first world kb X
Ptr0 Ptr1 Align0 Span0 Dom Byte _ BL ltac:(lia) (fun a _=>Older a) Old).
intros g [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try exact WsAfter;apply Keys0;cbn;tauto. }
refine(creation_child_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide Post
input ctxt s0 k after last0 fr D eq_refl U P Seeds (proj2 Journal) Orig0 (Names0 _) At0 Layout0 Link
(path_mapped _ _ _ _ M At0) Named0 (proj1(proj2 Layout0)) Run0 Cut0 (Inc _ _ (or_intror(conj eq_refl eq_refl)))
Before0 (conj(conj Group(proj2 Reg0))(conj Cold1 Current)) Transfer Size NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
Protect Env Empty0 Zero0 Placement (payment_runtime_frame call after bs tx msg fence first base hp hp (proj1 TablesCall) HF LinksCall)
Bundle BK KeyLog FeeOpened _ FrPost _).
- intros post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead.
destruct(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
(creation_prepared after msg tx log fence fr wide) D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog (proj2 Journal) Names0 Orig0 At0 Before0 Protect Drive
post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead)as(Exit & Result).
assert(Early:settled_root_entry head \/matched_empty_root head ->
Qz3658.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide head).
{ intro Short.
destruct(Inactive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead Short)
as((Caller & JournalH) & Untouched & SameTarget).
pose proof(Names0 _ head (reached_trans _ _ _ _ _ _ ToPost VisitHead))as NamesH.
pose proof(proj1(proj1 LiveHead))as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _).
assert(SB:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
split.
- exact(conj Caller(untouched_payment_bag head bs pl rows n bo arr tx log buf msg fence first ltac:(lia)
(block_key_above_record bs ltac:(lia)) ltac:(lia) NamesH Untouched JournalH (proj1(proj2 LiveHead)))).
- split;[exact(proj1 LiveHead)|].
destruct Transfer as(_ & _ & _ & dst & WordAt & Read).
exists dst,wide;exact(conj(eq_trans SameTarget WordAt)(conj(proj1(proj1 LiveHead))Read)). }
destruct(Result Early)as(Pre & (Rt & Ct) & Key).
exact(conj Exit(conj Pre(conj(conj(runtime_subset finish bs tx msg fence first base wide Rt Inc)Ct)Key))).
- intros x h t top Lx Fields Links BagX Mh Eq Frame Names CacheEnd.
exact(conj CacheEnd(matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base wide fr
x h t top (proj2 Journal) Inc (Inc _ _ (or_intror(conj eq_refl eq_refl))) Before0 Lx Fields Links BagX Mh Eq Frame Names)). }
intros call Hit.
destruct(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Src)as(output & Out0 & Sub).
assert(J:creation_journal_names call log).
{ refine(creation_journal_reached Qz4d0.creation_body en _ call log (path_code _ _ (proj1 M) _ _ Root) _ Hit Nm).
split;vm_compute;reflexivity. }
refine(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) _ ltac:(lia) (proj2 Journal) J
(ex_intro _ output(conj Out0(reached_trans _ _ _ _ _ _ Sub Hit)))
(reached_trans _ _ _ _ _ _ Root Hit) Room).
intros p l [R|R];[left;left;left;left;exact R|right;exact R]. }
exact(creation_packet_exit start lower en mid v bs arr tx msg fence first packet
M (declaration_base _ _ _ D) (installed_frame_words input ctxt s0 k _ _ en _ D Root (or_introl eq_refl))
U P Root Ex ltac:(lia) Name
Writers). }
intros lc rt mid v en Call To Ex T Reg _ Prior.
destruct Journal as(Jnames & Geometry).
destruct Layout as(_ & _ & Target & _ & Geo & _);destruct Geo as[? [KeyStart KeyEnd] KeyArray Buf ? Fit Floor].
assert(Path:reached route_site route (function_body guestFn_account_deployable) en)
by exact(reached_trans _ _ _ _ _ _ Outer To).
split.
{ pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & Mf & _).
assert(Saved:forall a,creation_watch msg log packet base a ->exists b len,extended b len /\Qz67b.contained_word b len a).
{ intros a [W|(_ & Hi & b & len & R & W)].
- exists fence,(w2n first-w2n fence);split;[left;left;left;right;auto|unfold Qz67b.contained_word in *;lia].
- destruct R as[R|[-> _]];[now exists b,len|unfold Qz67b.contained_word in W;lia]. }
split.
1:{ pose proof(creation_key_from_wrapper site route ls ptr bs tx msg fence first packet stop extended (path_code _ _ (proj1 M) _ _ Visit)
ltac:(left;left;left;left;left;left;auto) Cold Tables Target (proj2 Dest) Prefix Room ltac:(lia) Named Null lc rt Call)as Operand.
destruct Geometry as(BL & LB & BA & AX & _).
refine(creation_read_region_fee (function_body guestFn_account_deployable) (or_introl eq_refl)
input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base en mid v
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) _ (reached_trans _ _ _ _ _ _ Visit Path) Room _
KeyStart KeyLog ltac:(lia) (proj1 Operand) Reg Ex ltac:(lia) _).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J Path))))))).
- intros p l [R|R];[left;left;left;left;exact R|right;exact R].
- destruct Owned as(world & item & _ & _ & _ & _ & G).
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
refine(nonce_fee_frame _ _ _ route en eq_refl _).
refine(Qz3679.fee_rows_growth site route bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia) _ _).
+ left;right;auto.
+ apply GKeep;unfold storage_globals;cbn;tauto.
+ exact(nonce_fee_frame _ _ _ s site eq_refl (conj FeeStart (initial_untouched_storage s bs tx fence Cold Storage))). }
refine(deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended
(creation_watch msg log packet base) D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros a [[L H]|[L [H _]]];lia)
(fun b len R=>or_introl(or_introl(or_introl R))) Saved en mid v packet stop
_ _ _ _ Null _ _ _ (reached_trans _ _ _ _ _ _ Visit Path) Ex ltac:(lia) Room Span ltac:(intros a [[L H]|[L [H _]]];lia) Reg).
- exact(creation_key_from_wrapper site route ls ptr bs tx msg fence first packet stop extended (path_code _ _ (proj1 M) _ _ Visit)
ltac:(left;left;left;left;left;left;auto) Cold Tables Target (proj2 Dest) Prefix Room ltac:(lia) Named Null lc rt Call).
- exact(creation_cold_at_route site route ls tx msg bs fence first packet stop extended Storage Cold Tables
ltac:(left;left;left;left;left;right;right;right;right;right;auto) Prefix Room).
- unfold creation_journal_names;change(creation_journal_names route log).
destruct Jnames as(J & Cap);unfold creation_journal_names;rewrite !GKeep by(unfold storage_globals;cbn;tauto);exact(conj J Cap).
- exact(creation_packet_seed site route ls ptr msg fence packet stop Target (proj2 Dest) Empty Prefix Room Null).
- exact(creation_placement_at_route site route ls ptr msg packet stop Target (proj2 Dest) Prefix Room Null).
- assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
exact(message_sender_same_frame route en _ _ _ _ _ eq_refl (message_sender_older site route bs tx msg fence first packet stop SenderRegion SFrame Room)).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J Path))))))).
}
refine(deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended en mid v packet stop
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) (fun b len R=>or_introl(or_introl(or_introl R)))
_ _ _ _ (reached_trans _ _ _ _ _ _ Visit Path) Ex ltac:(lia) Room Span Reg _ _ Prior).
- exact(creation_key_from_wrapper site route ls ptr bs tx msg fence first packet stop extended (path_code _ _ (proj1 M) _ _ Visit)
ltac:(left;left;left;left;left;left;auto) Cold Tables Target (proj2 Dest) Prefix Room ltac:(lia) Named Null lc rt Call).
- unfold creation_journal_names;change(creation_journal_names route log).
destruct Jnames as(J & Cap);unfold creation_journal_names;rewrite !GKeep by(unfold storage_globals;cbn;tauto);exact(conj J Cap).
- exact(creation_placement_at_route site route ls ptr msg packet stop Target (proj2 Dest) Prefix Room Null).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J Path))))))).
- exact(caller_table_links_frame route en eq_refl (payment_prefix_links s route bs tx msg fence first packet stop extended Tables Prefix (proj1 FeeStart))).
- assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (N.le_trans _ _ (w2n bs) Sponge ltac:(lia))).
destruct(cold_payment_bag s bs pl rows n bo arr tx log buf msg fence first extended Tables
(fun b len R=>or_introl(or_introl(or_introl R))) LowBs KeyStart ltac:(destruct Geometry as(_ & LB & BA & AX & _);lia)
Jnames Storage (proj2 FeeStart) (creation_cache_frame site s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world & kb & X & Old).
exists world,kb,X.
destruct Prefix as[Hp New Align Span0 _ _ Dom Byte Older].
destruct Geometry as(BL & LB & BA & AX & _).
exact(ordinary_world_bundle s en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X
Hp New Align Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a) Old). }
intros Low en mid frame packet stop more registered Count JournalAt Origin Root Body Time Name Room Span Heap Keys Init Prior Live.
refine(process_cache_from_tail (fun x=>process_cache_exit start x bs arr tx msg fence first packet) input ctxt s0 k lower bo arr pl rows n bs ws D U P
en mid frame msg tx log buf dir floor fence first packet stop owns Origin Root Body Time Name Room Span Init Prior Live _ (fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)).
intros after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current.
pose proof(Process Low en mid frame packet stop Origin Root Body Time Name Room Span Heap Keys Init Prior Live
after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current)as Sites.


assert(NZ:ptr<>n2w 0).
{ intros E;rewrite E in Low;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia. }
destruct Safe as[Bad|(PtrLow & PtrEnd)];[contradiction|].
assert(Fields:transfer_fields after msg tx fence frame more).
{ refine(transfer_fields_first s en after bs pl rows n bo arr tx log buf msg fence first packet stop hp frame key ptr more
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cold Storage SendCell Al (or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)
PtrLow PtrEnd _ Heap (proj1 Init) HF Link).
intros b len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names:forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals after)k=FLOOKUP(globals en)k).
{ intros name [<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Heap;constructor;assumption).
destruct(wrapper_scan_after_open site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp more
Seed Warm SiteFrame HF (fun name I=>Keys name (or_intror(or_intror I))) Names (proj1 Reg)
(or_intror(conj eq_refl eq_refl)))as(Scan0 & _).
pose proof Layout as(_ & _ & Ptr24 & _ & Geom & SkSite & LogSite & _).
assert(BSKey:w2n bs+80<=w2n(block_key_address bs)).
{ apply block_key_above_record;destruct(proj1 Init)as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _);lia. }
assert(Recipient:ordinary_recipient_cells site msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Ptr24(proj1 Dest NZ))))).
pose proof(ordinary_recipient_cells_frame site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ HF)as HpBefore.
unfold heap_ptr_at in HpStop,HpBefore;rewrite HpStop in HpBefore;injection HpBefore as <-.
pose proof(ordinary_recipient_cells_frame en after msg bs stop stop InEn HF ltac:(lia))as InAfter.
pose proof(warmed_free_head site msg fence first packet Warm (table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(bounded_warm_target_frame site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(bounded_warm_target_frame en after msg stop stop EntryHead HF)as AfterHead.
assert(Limit:w2n stop<=scratchStart).
{ destruct(proj1 Init)as(h & _ & _ & _ & PtrH & _ & Max & _).
unfold heap_ptr_at in PtrH;rewrite HpStop in PtrH;injection PtrH as <-;exact Max. }
pose proof(proj2 Journal)as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
pose proof(dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame
D eq_refl U P NibOrder DigBefore Sponge (or_introl(or_introl(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _))))
ltac:(lia) ltac:(lia) FloorBound KeyBo (system_builder_storage_key_bound _ _ _ _ _ _ Geom) ArrTx AfterOrigin
ltac:(intros b len [I|I];[left;left;now left|now right]) M AtAfter Layout0 InAfter AfterHead (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl)) PlBs ltac:(pose proof(proj2 Journal)as(_ & _ & _ & BoundTx & _);lia) Scan0 Current
(proj2 Journal) Before (fun p z R=>JournalAt p z (reached_trans _ _ _ _ _ _ Visit R)) (wrapper_tx_rows s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint.
destruct(split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_ & LB & BA & AT & _);lia) Joint)as(Loop & ReplayLoop).
pose proof(dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter (proj1 Layout0) InAfter AfterHead Handles (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl)) PlBs ltac:(pose proof(proj2 Journal)as(_ & _ & _ & BoundTx & _);lia) Loop)as Dispatch.
pose proof(initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame
D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom) FloorBound
AfterOrigin AtAfter Layout0 (fun b len I=>or_introl(or_introl(or_introl I)))
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl))
(path_mapped _ _ _ _ M AtAfter)(proj1 Layout0) Link Handles InAfter AfterHead Limit Exec T
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0 Current)Fields)) Dispatch)as Depth.
assert(InitialStorage:untouched_storage after tx fence).
{ refine(untouched_at_open s en after bs tx fence packet stop stop Cold Storage _ Heap HF).
pose proof Tables as(h0 & _ & _ & _ & Ph & _ & _ & _ & _ & Fm & Mf & End0 & _).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ Heap))as E0;injection E0 as ->;lia. }
assert(FeeAfter:fee_links tx log after).
{ destruct Owned as(world & item & _ & _ & _ & _ & G).
pose proof(fee_links_allocation site en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia) Count
(conj(caller_table_links_frame s site eq_refl (proj1 FeeStart))(admission_journal_frame s site tx log eq_refl (proj2 FeeStart))))as FeeEn.
refine(fee_links_allocation en after bs tx log msg fence first stop stop more (proj1 Init) HF ltac:(lia) _ FeeEn).
apply OpenKeys;unfold opening_catalog_names_jstor;cbn;tauto. }
pose proof(Sites FeeAfter InitialStorage Depth)as Drive.
pose proof(delegation_from_journal_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter (proj1 Layout0) InAfter AfterHead Handles (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl)) ltac:(lia) ReplayLoop)as Replay.
assert(Children:child_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame).
{ split;[exact Depth|split].
1:{ refine(prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame
D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog (proj2 Journal)
(fun p st Hit=>JournalAt p st (reached_trans _ _ _ _ _ _ Visit Hit)) AfterOrigin AtAfter Before _ Drive).
intros b len [Region|Packet];[left;left;left;exact Region|right;exact Packet]. }
intros handler done To Eval TimeH MsgH EvH Saved Changed Nonempty RegH.
intros depth finish v Hit Same Md Active Rec Cells Data DepthBody DepthCut DepthFr Order.
pose proof(proj2 Journal)as(_ & LogEnd & BoEnd & ArrEnd & _).
destruct(depth_replay start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more frame more
ltac:(lia) after depth finish handler v (proj1 Reg) FeeAfter InitialStorage Hit Same Md Active Rec Cells Data
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) DepthBody DepthCut DepthFr
(journal_helpers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after depth frame
D eq_refl AtAfter AfterOrigin ltac:(intros b len [I|I];[left;left;now left|now right])
(system_builder_storage_key_bound _ _ _ _ _ _ Geom) ArrTx U P ltac:(lia) FloorBound
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)
Layout0 (proj1(proj2 Layout0)) Md Hit Same BSKey KeyLog ltac:(lia)
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) Order Depth Replay Nonempty))as((Links & Owner) & StH).
pose proof(owner_cache_clear handler bs arr tx log Owner)as Clear.
assert(ActiveH:runtime_message_tables handler bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ exact(runtime_table_restriction handler bs tx msg fence first more _
(fun b len I=>or_introl(or_introl(or_introl I))) (proj1(proj1 RegH))). }
destruct(untouched_storage_rows handler bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
ActiveH ltac:(lia) ltac:(lia) (JournalAt _ _ (reached_trans _ _ _ _ _ _ Visit To)) StH Owner)as(address & LiveH).
destruct Saved as(bank & Bank & _).
exact(replay_handler_cache start handler done frame msg bank _ bs pl rows n bo arr tx log buf address fence first floor packet
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M AtAfter) To) (proj1 Layout0) EvH MsgH Bank Links (proj2 Journal)
LiveH Clear Eval (proj2(proj2 RegH))). }
refine(child_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P Seeds (proj2 Journal) AfterOrigin (fun z R=>JournalAt _ z (reached_trans _ _ _ _ _ _ Visit R)) AtAfter Layout0 Link
(path_mapped _ _ _ _ M AtAfter) Named (proj1(proj2 Layout0)) Exec T
(or_intror(conj eq_refl eq_refl)) Before (conj Reg(conj Cold0 Current)) Fields (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) Scan0 _ (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom) Children).
intros b len [I|I];[left;left;now left|now right].
Qed.
End Qz36a6.

Module Qz36a7.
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
Import Qz2a0 Qz3 Qzddd Qz1 Qz109b Qz109c Qz46 Qz4d Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz70 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Import HostMemory.
Import Qz109d Qz3384 Qz32a3 Qz109a Qzd55 Qz9b5 Qzd5c Qz14f7 Qz5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Clear.
Context (root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).
Local Abbreviation Found:=(after_receipt_lookup start bs arr).



End Clear.
End Qz36a7.

Module Qz36a8.
Import Qz31f.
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
Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz109c Qz3383 Qz32a3 Qz3382 Qz109a Qzd55 Qz9b5 Qzd5c Qz14f7 Qz5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3384 Qz36a7 Qz1848 Qzfe3 Qz461 Qz45f Qz4b2.
End Qz36a8.

Module Qz36a9.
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
Import Qz72 Qz3 Qz109c Qz357 Qz356 Qz39b Qz17 Qz2ff Qz19d Qz50 Qz40a Qzc2c Qz65a Qz5 Qz954 Qz1a2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation empty_body:=(function_body guestFn_acct_empty).
Local Abbreviation get_body:=(function_body guestFn_get_account).

Import HostMemory.
Import Qz10a0 Qz3384 Qz32a3 Qz3382 Qz14f7 Qz9c4 Qzd55 Qz9b5 Qzd5c ProtectedGlobal Qz2a5 Qz2f5 Qz4d Qz4c.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Section Lookup.
Context (start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).
Local Abbreviation Found:=(after_receipt_lookup start bs arr).









End Lookup.
End Qz36a9.

Module Qz36aa.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz39b Qz659 Qz65a Qz464 Qz52 Qz50 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfdf Qz17 Qz51.
(* Reflect the call bodies with no permission for arbitrary global
   assignments. Thus the same proof works for a cache including its
   global pointer. *)
Section Effects.
Variable writer:funname->bool.
Fixpoint pure_callee (fuel:nat)(f:funname):bool:=
writer f || bool_decide(f=strlit "trap_with") || arithmetic_reader 8 f ||
match fuel with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (b,_))=>checked_frame_control (fun _=>false)(pure_callee d)b|None=>false end end.



End Effects.
End Qz36aa.

Module Qz36ab.
Import Qz31f.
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
Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz109c Qz3383 Qz32a3 Qz3382 Qz109a Qzd55 Qz9b5 Qzd5c Qz14f7 Qz5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3384 Qz36a7 Qz1848 Qzfe3 Qz461 Qz45f Qz4b2.


Import Qz36a8 Qz36a9 Qz36aa Qzfdf Qz65a Qz51.
Section Mutations.
Context (start caller:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).








End Mutations.
End Qz36ab.

Module Qz36ac.
Import SourceSemantics.
Import Qzd54.
Import Qz6b3.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2a0 Qz3382 Qz19ad Qz3ad Qz1a2 Qz19a3 Qz1a3.

Import Qz184f Qz184e Qz1822 Qzd66 Qz1444 Qzc30 Qzd60 Qz67b Qz6b5 Qzc2d Qz39b Qz1443 Qz1433 Qzd63.
Import ListNotations.

Import Qz17e1 Qz194 Qzfea Qzfe3 Qz4b2 Qz46 Qzd55 Qzd5c.

Import Qzcf3 Qz9ec Qz6b7 Qz17e Qz19b.
(* The block table group reserves the full 64-byte storage key buffer.
   Construction writes the 52-byte address and storage key pair. *)
End Qz36ac.

Module Qz36ad.
Import Qz1553.
Import Qzfe2 Qzefa Qz9fd Qz1444 Qz11fa.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz212b Qz20fd Qz2335 Qz9b7 Qzdb Qz3 Qz2f5 Qz1 Qz2e60 Qz436 Qz1bf Qz22 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Import Qz891 Qz9e3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz3155 Qz10b4 Qz32a3 Qz19b Qzced Qz99a Qz99b Qz46b Qz320 Qz109f Qzfe3 Qzc97 Qzea4 Qzaea Qz890 Qzea5 Qz9e2 Qz8c Qz191.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Theorem receipt_optional_cache input ctxt initial k caller s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start message_continuation caller ->
reached receipt_prefix caller(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.

Proof.
intros D start Root At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst initial D).
destruct system_tail_dominance_checked as(Closed & Safe & _).
assert(Bad:before_cut tail_marker system_packet_site safe_before_init message_continuation=false)by(vm_compute;reflexivity).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
refine(root_optional_cache input ctxt initial k initialized_attempt_tail st s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first D _ Visit _).
- intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt initial k st D Visit).
- destruct optional_query_origin as(Decl & Parents & Mark & Good & Off).
pose proof(path_code _ _ C _ _ Root)as Cc.
destruct(reached_incoming optional_query_entry (fun _=>false)optional_query_name Decl Parents receipt_prefix caller s query Cc Good Off At Mark)
as(p & u & Seen & _ & [No|(f & args & ls & rt & _ & Here & Enter & ->)]);[discriminate No|].
exact(reached_trans _ _ _ _ _ _ From (before_mark_call_origins tx_merge_marker message_continuation caller p u f args query ls rt Seen Here Enter)).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36ad.

Module Qz36ae.
Import Qz1553.
Import Qzfe2 Qzefa Qz9fd Qz1444 Qz11fa.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz212b Qz20fd Qz2335 Qz9b7 Qzdb Qz3 Qz2f5 Qz1 Qz2e60 Qz436 Qz1bf Qz22 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Import Qz891 Qz9e3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz3155 Qz10b4 Qz32a3 Qz19b Qzced Qz99a Qz99b Qz46b Qz320 Qz109f Qzfe3 Qzc97 Qzea4 Qzaea Qz890 Qzea5 Qz9e2 Qz8c Qz191.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36ad Qz3384 Qz20dc Qz6b0 Qzd60 Qzd66 Qz6b5 Qzc30 Qzd6b Qz6b3 Qz9f7 Qz39b Qzdea Qzc2d Qz4b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36ae.

Module Qz36af.
Import Qz1553.
Import Qzfe2 Qzefa Qz9fd Qz1444 Qz11fa.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz212b Qz20fd Qz2335 Qz9b7 Qzdb Qz3 Qz2f5 Qz1 Qz2e60 Qz436 Qz1bf Qz22 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Import Qz891 Qz9e3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz3155 Qz10b4 Qz32a3 Qz19b Qzced Qz99a Qz99b Qz46b Qz320 Qz109f Qzfe3 Qzc97 Qzea4 Qzaea Qz890 Qzea5 Qz9e2 Qz8c Qz191.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36ad Qz3384 Qz36ae Qz109c Qzc31 Qz184f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36af.

Module Qz36b0.
Import Qz1553.
Import Qzfe2 Qzefa Qz9fd Qz1444 Qz11fa.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz212b Qz20fd Qz2335 Qz9b7 Qzdb Qz3 Qz2f5 Qz1 Qz2e60 Qz436 Qz1bf Qz22 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Import Qz891 Qz9e3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz3155 Qz10b4 Qz32a3 Qz19b Qzced Qz99a Qz99b Qz46b Qz320 Qz109f Qzfe3 Qzc97 Qzea4 Qzaea Qz890 Qzea5 Qz9e2 Qz8c Qz191.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36ad Qz3384 Qz20dc Qz6b0 Qzd60 Qzd66 Qz6b5 Qzc30 Qzd6b Qz6b3 Qz9f7 Qz39b Qzdea Qzc2d Qz4b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz36ae Qz1a4c Qzded Qze15 Qz9ae Qzf19.


Import Qzf80 Qz679 Qz15fe Qz1aa7 Qze1d Qze20.

Definition receipt_set_key r hp key:=
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
supported_set_key tab(array_order a)(array_capacity a)key hp size \/
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key size.
End Qz36b0.

Module Qz36b1.
Import Qz1553.
Import Qzfe2 Qzefa Qz9fd Qz1444 Qz11fa.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz212b Qz20fd Qz2335 Qz9b7 Qzdb Qz3 Qz2f5 Qz1 Qz2e60 Qz436 Qz1bf Qz22 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Import Qz891 Qz9e3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz3155 Qz10b4 Qz32a3 Qz19b Qzced Qz99a Qz99b Qz46b Qz320 Qz109f Qzfe3 Qzc97 Qzea4 Qzaea Qz890 Qzea5 Qz9e2 Qz8c Qz191.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36ad Qz3384 Qz20dc Qz6b0 Qzd60 Qzd66 Qz6b5 Qzc30 Qzd6b Qz6b3 Qz9f7 Qz39b Qzdea Qzc2d Qz4b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz36ae Qz1a4c Qzded Qze15 Qz9ae Qzf19.
End Qz36b1.

Module Qz36b2.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import Qz10aa Qz5d9 Qz5db Qzd57 Qzd59.
Import Qz50 Qz10ba Qz10ab Qzfdf Qz65a.
Local Opaque guestAst receipt_prefix.
Import Qz21f9 Qz10b8.

Import HostMemory.
Import Qz32a3 Qz3383 Qz65a Qzdd7 Qz1418.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition journal_increment (p:prog 64):bool:=
match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
End Qz36b2.

Module Qz36b3.
Import SourceSemantics.
Import Qzd54.
Import Qz6b3.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2a0 Qz3382 Qz19ad Qz3ad Qz1a2 Qz19a3 Qz1a3.

Import Qz184f Qz184e Qz1822 Qzd66 Qz1444 Qzc30 Qzd60 Qz67b Qz6b5 Qzc2d Qz39b Qz1443 Qz1433 Qzd63.
Import ListNotations.

Import Qz17e1 Qz194 Qzfea Qzfe3 Qz4b2 Qz46 Qzd55 Qzd5c.

Import Qzcf3 Qz9ec Qz6b7 Qz17e Qz19b.
Import Qzdd9 Qzd57 Qzdd7.
End Qz36b3.

Module Qz36b4.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import Qz10aa Qz5d9 Qz5db Qzd57 Qzd59.
Import Qz50 Qz10ba Qz10ab Qzfdf Qz65a.
Local Opaque guestAst receipt_prefix.
Import Qz21f9 Qz10b8.

Import HostMemory.
Import Qz32a3 Qz3383 Qz65a Qzdd7 Qz1418.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz36b2 Qz36b3 Qz3384 Qz1443 Qzdde Qz162d Qzdd9.
End Qz36b4.

Module Qz36b5.
Import Qz1553.
Import Qzfe2 Qzefa Qz9fd Qz1444 Qz11fa.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz212b Qz20fd Qz2335 Qz9b7 Qzdb Qz3 Qz2f5 Qz1 Qz2e60 Qz436 Qz1bf Qz22 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Import Qz891 Qz9e3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz3155 Qz10b4 Qz32a3 Qz19b Qzced Qz99a Qz99b Qz46b Qz320 Qz109f Qzfe3 Qzc97 Qzea4 Qzaea Qz890 Qzea5 Qz9e2 Qz8c Qz191.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36ad Qz3384 Qz20dc Qz6b0 Qzd60 Qzd66 Qz6b5 Qzc30 Qzd6b Qz6b3 Qz9f7 Qz39b Qzdea Qzc2d Qz4b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz36ae Qz1a4c Qzded Qze15 Qz9ae Qzf19.


Import Qzf80 Qz679 Qz15fe Qz1aa7 Qze1d Qze20.


Import Qz36b0 Qz36b1 Qz21f9 Qz36b4 Qz3384 Qz65a Qz50 Qzc31 Qz184f Qz36af Qz14f7.
End Qz36b5.

Module Qz36b6.
Import Qz31f.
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
Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz109c Qz3383 Qz32a3 Qz3382 Qz109a Qzd55 Qz9b5 Qzd5c Qz14f7 Qz5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3384 Qz36a7 Qz1848 Qzfe3 Qz461 Qz45f Qz4b2.


Import Qz36a8 Qz36a9 Qz36aa Qzfdf Qz65a Qz51.

Import SourceSemantics.
Import Qz36ab Qz36ac Qz19b Qz1d.

Import Qz36af Qz60f Qz8c Qz191.
Import Qz36b5 Qz36b4 Qz21f9 Qz10ba Qz5d9 Qz5db.
End Qz36b6.

Module Qz36b7.
Import Qz6b3.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2a0 Qz3382 Qz19ad Qz3ad Qz1a2 Qz19a3 Qz1a3.

Import Qz184f Qz184e Qz1822 Qzd66 Qz1444 Qzc30 Qzd60 Qz67b Qz6b5 Qzc2d Qz39b Qz1443 Qz1433 Qzd63.
Import ListNotations.

(* A descriptor store may edit the interval between the output header
   and the request array, but cannot touch a table segment. *)
Lemma descriptor_rows_frame {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
block_receipt_rows s bs bo arr ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo+88 \/ w2n arr<=w2n a) ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros(_ & _ & Ix & _) H Sep Before Bound D B Keep Previous.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Bm:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a [L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->instance_ready s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
specialize(Sep hp items Bl R).
assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) D B _).
intros item base len a I Seg [Left Right].
destruct(instance_span s hp item base len (R item I) Seg).
pose proof(Sep item I base len Seg)as Apart.
unfold segment_apart,receipt_region_size in Apart;apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Theorem descriptor_cache_frame (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
block_receipt_rows s bs bo arr ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo+88 \/ w2n arr<=w2n a) ->memory t a=memory s a) ->
entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Cat H T Grow Rows Before Bound D B Name Keep (h & world & item & Ptr & Work & Cache & Place & Gap).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache Grow Name D B _).
intros b len a Reg [L R];specialize(Fit b len Reg).
apply Keep;[lia|destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
pose proof(Fit (table_address item) 88 (or_intror (or_introl (conj eq_refl eq_refl))))as Span.
intros;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|exact(descriptor_rows_frame s t bs pl rows n bo arr c hp _ Cat H Rows Before Bound D B Keep R)].
Qed.
End Qz36b7.

Module Qz36b8.
Import Qzc7e.
Import Qz2ff Qz4b Qz50.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2a0 Qz3382 Qz19ad Qz3ad Qz1a2 Qz19a3 Qz1a3.

Import Qz5f Qz1737 Qz181f Qzbe7 Qzbe8 Qzc2c Qz1565 Qz9ae.
Import ListNotations.

Import Qz46 Qz36b7 Qzbe9 Qz65 Qz184d Qz184e Qzd24.

Import Qzfe3 Qz1094 Qz2db0 Qz1098 Qz2db2 Qz181d Qz461 Qzd5c Qz249 Qz1740 Qz3a5 Qz19b Qzd55.

(* The installed descriptor and receipt pointers come from the same
   allocation. Matching the receipt index avoids a bound on arbitrary
   arithmetic expressions in the guest. *)
End Qz36b8.

Module Qz36b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Import Qz2baa Qz32a3 Qz2f5 Qz2631 Qz9ae Qz5f4 Qz5f5 Qz1 Qz3 Qz7e Qz14fd Qz5f6 Qz19d Qzdb Qz20dc Qz9f7 Qz1a3.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz2f4.

(* A transaction does not mark a system output packet after the merge.
   Project the cache component of merge_cache_post using the reserved
   request buffer as a disjoint interval of 96 bytes. *)
Theorem settlement_incorporation_cache (start before mark:state 64 HostMemory.HostMemory)bs arr:
code before=guest_table ->evaluate(system_incorporate_call,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
entry_cache start before bs arr ->
(forall world, FLOOKUP(globals before)(strlit "ws")=Some(ValWord world) ->
witness_cache_after_workspaces start world ->
forall build mid,reached system_incorporate_call before builder_incorporation_call build ->
state_frame build=state_frame before ->evaluate(builder_incorporation_call,build)=(None,mid) ->
exists next,scan_cache_data mid world bs (n2w 88) (n2w(w2n arr-48))
(scan_high_arrays (n2w(w2n arr-48)) next) next /\
forall en z ret,reached system_incorporate_call before (function_body guestFn_merge_tx_into_block) en ->
state_frame en=state_frame mid ->
evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
state_frame mark=state_frame z ->clock mark=clock z ->
exists w hp old others region tx,
region (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (n2w(w2n arr-48)) next c k ->region c k) /\
owns_kept region en z /\state_frame w=state_frame z /\top_state w hp region bs tx arr old others) ->
entry_cache start mark bs arr.
Proof.
intros M Inc Low BA Fit (_ & world & q & _ & Work & (Name & _) & _) Merge.
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(run_keeps_key _ _ (proj1 decoder_keeps_ws)(system_incorporate_call,before) M
(eq_refl:keeps_key(strlit "ws")outside_state_init system_incorporate_call=true) _ _ Inc);exact Name. }
destruct(returning_merge_stages before mark M Inc)
as(build & mid & en & z & ret & Br & Run & Fb & Er & Fe & Done & Fz & Time).
destruct(Merge world Name Work build mid Br Fb Run)as(next & Data & Finish).
destruct(Finish en z ret Er Fe Done Fz Time)as(w & hp & old & others & region & tx & Early & Late & Keep & Fw & Top).
assert(Frame:owns_kept region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Done)as(D & _ & E & _).
assert(Dom:memaddrs mark=memaddrs mid)by
exact(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory) Fz)(eq_trans D(f_equal (@memaddrs 64 HostMemory.HostMemory) Fe))).
assert(Byte:be mark=be mid)by
exact(eq_trans(f_equal (@be 64 HostMemory.HostMemory) Fz)(eq_trans E(f_equal (@be 64 HostMemory.HostMemory) Fe))).
assert(Bound:w2n(n2w(w2n arr-48):word 64)+176=w2n arr+128).
{ rewrite w2n_n2w,N.mod_small by lia;lia. }
refine(proj1(merge_cache_post start mid mark w bs (n2w 88) (n2w(w2n arr-48)) tx arr hp old others region world next arr
(N.le_refl 88) ltac:(lia) BA ltac:(lia) Work W Data _ Early Late Dom Byte Frame (eq_trans Fw(eq_sym Fz)) Top)).
intros c k (_ & L);unfold segment_apart;lia.
Qed.
End Qz36b9.

Module Qz36ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f40 Qz2692 Qz25eb Qz184f Qz46 Qz19b1 Qz12f9 Qz50 Qzefa Qz1553 Qz5 Qz67b Qz9fd Qz1654 Qz19ae Qz162 Qz1444 Qzc31.
Import Qz2baa Qz32a3 Qz2f5 Qz2631 Qz9ae Qz5f4 Qz5f5 Qz1 Qz3 Qz7e Qz14fd Qz5f6 Qz19d Qzdb Qz20dc Qz9f7 Qz1a3.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz2f4.

Import Qzc2d Qz436 Qz36b9 Qz14f7 Qzfe3 Qz19b Qz17 Qz1d Qz1a2 Qz10a4 Qz1843.

(* Retain the identity and separation of the caller's cache as the
   builder starts.  Only the builder can change the array witness. *)
Definition scan_seed (s:state 64 HostMemory.HostMemory) world bs (arr:word 64) item :=
scan_cache_data s world bs (n2w 88) (n2w(w2n arr-48))
(scan_high_arrays (n2w(w2n arr-48)) item) item /\
forall p k,scan_high_arrays (n2w(w2n arr-48)) item p k ->
represented_rows s bs (fun old=>forall r,List.In r old ->
forall c n,instance_segments r c n ->segment_apart p k c n).

Lemma entry_scan_seed (start s:state 64 HostMemory.HostMemory) world bs arr:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
entry_cache start s bs arr ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
exists hp item,heap_ptr_at s hp /\witness_storage_cache s hp world item /\scan_seed s world bs arr item.
Proof.
intros Low BA Fit (hp & w & item & Ptr & (Floor & _) & Cache & Place & Gap) Name.
pose proof Cache as(W & Slot & Size & Older & Ready).
rewrite Name in W;injection W as <-.
assert(Cut:w2n(n2w(w2n arr-48):word 64)+176=w2n arr+128).
{ rewrite w2n_n2w,N.mod_small by lia;lia. }
change(2701132496<=w2n world)in Floor.
exists hp,item;refine(conj Ptr(conj Cache(conj _ _))).
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ hp Ready)(conj _ _))))))).
+ change(w2n(n2w 88:word 64))with 88;lia.
+ intros c k Seg;pose proof(instance_span s hp item c k Ready Seg).
specialize(Gap c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+ exact(fun _ _ J=>J).
- intros p k (Seg & High);destruct(Gap p k Seg)as[Early|[_ Rows]];[lia|exact Rows].
Qed.

Definition builder_cache_steps (start before mark:state 64 HostMemory.HostMemory) bs arr :=
forall world,FLOOKUP(globals before)(strlit "ws")=Some(ValWord world) ->
witness_cache_after_workspaces start world ->
forall build mid,reached system_incorporate_call before builder_incorporation_call build ->
state_frame build=state_frame before ->evaluate(builder_incorporation_call,build)=(None,mid) ->
forall hp item,heap_ptr_at build hp ->witness_storage_cache build hp world item ->
scan_seed build world bs arr item ->
exists next,scan_cache_data mid world bs (n2w 88) (n2w(w2n arr-48))
(scan_high_arrays (n2w(w2n arr-48)) next) next /\
forall en z ret,reached system_incorporate_call before (function_body guestFn_merge_tx_into_block) en ->
state_frame en=state_frame mid ->
evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
state_frame mark=state_frame z ->clock mark=clock z ->
exists w hp old others region tx,
region (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (n2w(w2n arr-48)) next c k ->region c k) /\
owns_kept region en z /\state_frame w=state_frame z /\top_state w hp region bs tx arr old others.

Theorem builder_cache_from_entry (start before mark:state 64 HostMemory.HostMemory) bs arr:
code before=guest_table ->evaluate(system_incorporate_call,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
builder_cache_steps start before mark bs arr ->
entry_cache start before bs arr ->entry_cache start mark bs arr.
Proof.
intros M Inc Low BA Fit Steps Cache.
refine(settlement_incorporation_cache start before mark bs arr M Inc Low BA Fit Cache _).
intros world Key Work build mid Br Fb Run.
destruct(entry_scan_seed start before world bs arr Low BA Fit Cache Key)as(hp & item & H & Ready & Seed).
refine(Steps world Key Work build mid Br Fb Run hp item _ _ _).
- change(heap_ptr_at(state_frame build)hp);rewrite Fb;exact H.
- change(witness_storage_cache(state_frame build)hp world item);rewrite Fb;exact Ready.
- change(scan_seed(state_frame build)world bs arr item);rewrite Fb;exact Seed.
Qed.
End Qz36ba.

Module Qz36bb.
Import Qz356a.
Import Qz19d.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz2a0 Qzc7e Qzdb Qz10c6 Qz191 Qz17 Qz946 Qz3a5 Qz2ff Qz10f3 Qz7e Qz10e8 Qz3551 Qzc2c Qz19b Qz5 Qz1d Qzbe8 Qz3ad Qz1a2 Qzfe2 Qz10f0.
Open Scope N_scope.

Local Example receipt_invoke_path:
prefix_target process_message_binding [] tx_body=Some invoke_message.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst message_wrapper descriptor_tail.

Import HostMemory.
Import Qzd95 Qz32a3 Qz50 Qz19a3 Qz1a3.

Local Example wrapper_lookup:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz36bb.

Module Qz36bc.
Import Qz6b3.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2a0 Qz3382 Qz19ad Qz3ad Qz1a2 Qz19a3 Qz1a3.

Import Qz184f Qz184e Qz1822 Qzd66 Qz1444 Qzc30 Qzd60 Qz67b Qz6b5 Qzc2d Qz39b Qz1443 Qz1433 Qzd63.
Import ListNotations.

Import Qz14f4.
(* Cache and block reads lie above the sponge workspace. *)
Lemma sponge_rows_frame {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
w2n sponge_frontier<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros(_ & _ & Ix & _) H Before D B Keep Previous.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(Bm:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a [L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->instance_ready s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).

assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) D B _).
intros item base len a I Seg [Left Right].
destruct(instance_span s hp item base len (R item I) Seg).
assert(Apart:segment_apart(n2w 88)(w2n bs+80-88)base len).
{ apply(proj2(proj1 Gr item I));[unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
assert(88<=w2n sponge_frontier)by(vm_compute;discriminate).
pose proof(proj1(R item I))as Min;unfold sourceBase in Min.
apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Lemma sponge_entry_cache (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->w2n sponge_frontier<=w2n bs ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep (h & world & item & Ptr & Work & Cache & Place & Gap).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg [L R];specialize(Fit b len Reg).
apply Keep;[|lia].
destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_ & _ & (h & log & buf & items & r & H0 & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(sponge_rows_frame s t bs pl rows n bo arr c hp _ Cat H Before Dom Byte Keep Sep).
Qed.
End Qz36bc.

Module Qz36bd.
Import Qzd54.
Import Qz6b3.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2a0 Qz3382 Qz19ad Qz3ad Qz1a2 Qz19a3 Qz1a3.

Import Qz184f Qz184e Qz1822 Qzd66 Qz1444 Qzc30 Qzd60 Qz67b Qz6b5 Qzc2d Qz39b Qz1443 Qz1433 Qzd63.
Import ListNotations.

Import Qz17e1 Qz194 Qzfea Qzfe3 Qz4b2 Qz46 Qzd55 Qzd5c.

(* A write inside bo[0..72) misses the older workspace and relocated
   cache arrays. The table group reserves this header at every site. *)
Lemma counter_rows_frame {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo \/ w2n bo+72<=w2n a) ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros(_ & _ & Ix & _) H Before Bound D B Keep Previous.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Bm:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a [L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->instance_ready s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
assert(BoR:buffer_block_regions bs pl rows n journal bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) D B _).
intros item base len a I Seg [Left Right].
destruct(instance_span s hp item base len (R item I) Seg).
pose proof(proj2(proj1 Gr item I) bo 72 base len BoR Seg)as Apart.
unfold segment_apart in Apart;apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Theorem counter_cache_frame (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo \/ w2n bo+72<=w2n a) ->memory t a=memory s a) ->
entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Cat H T Grow Before Bound D B Name Keep (h & world & item & Ptr & Work & Cache & Place & Gap).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache Grow Name D B _).
intros b len a Reg [L R];specialize(Fit b len Reg).
apply Keep;[lia|destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
pose proof(Fit (table_address item) 88 (or_intror (or_introl (conj eq_refl eq_refl))))as Span.
intros;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|exact(counter_rows_frame s t bs pl rows n bo arr c hp _ Cat H Before Bound D B Keep R)].
Qed.

Theorem receipt_counter_cache (start s t:state 64 HostMemory.HostMemory) bo arr pl rows n bs c p r:
List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_block_store p=true ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
evaluate(p,s)=(r,t) ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros In Site Cat Before Bound Run.
assert(Member:List.In p(filter receipt_block_store(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([off name] & <- & Choice).
assert(Small:off<=48)by(cbn[receipt_counters List.In]in Choice;destruct Choice as[E|[E|[E|[E|[]]]]];injection E as <- <-;lia).
pose proof Cat as(_ & (idx & Journal) & (hp & log & buf & items & tab & H & _) & _).
destruct Journal as(h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & Fields & _).
destruct(receipt_counter_write s t bo off name r (proj1 Fields) Run)as(G & Word).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(counter_cache_frame start s t bs pl rows n bo arr c hp hp Cat H _ (N.le_refl _) Before Bound D B _ _).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
- intros a High Away;apply Word;intro Eq;subst a;rewrite frame_slot_offset in Away by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qz36bd.

Module Qz36be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.
Local Abbreviation body:=(function_body guestFn_encode_receipt).
Import HostMemory.
Import Qz1845 Qz36bc Qz3383 Qz32a3 Qz3382 Qz36bd Qz436.

Example encoder_cache_key:forallb(Qz2f5.entry_ok (strlit "ws") encode_calls)(functions guestAst) &&
keeps_key (strlit "ws") encode_calls body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz36be.

Module Qz36bf.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qz172.
Import Qz7f Qz29f Qz1b Qz387 Qz9a Qz12.
Import Qzfe9 Qz2f5 Qz1093.
Import Qzfe8 Qz1092 Qzfe6 Qzfe4 Qz1842 Qz173e Qz17e3 Qz14f7 Qzfe7 Qz4d Qz46 Qz60 Qz4b8 Qz195.
Import Qz392 Qz1843 Qzd95 Qz8cb Qz30c Qz1096 Qz1740 Qz249 Qz248 Qz194.
Definition stable_push:=match find_binding(strlit "rl")receipt_prefix with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark stable_alloc_site receipt_prefix.




Import HostMemory.
Import Qz1b5d Qz3382 Qz32a3 Qz3384 Qz9ae Qzdf8 Qz10f0 Qz1a3 Qzfe2 Qz2f4 Qz461 Qz45f.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36bf.

Module Qz36c0.
Import Qz2f4.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz3382 Qz19ad Qz3ad Qz19a3.

Import Qz184e Qzc30 Qz183 Qz9fd Qz9f7 Qz67b Qzdb Qz39b Qz191 Qz248 Qzd95 Qz9ff Qz5f6 Qz1a3 Qz7e Qz50 Qz19b Qz5f5 Qzfe3.
Import Qz17 Qz2ff Qz1a2 Qz4b Qz630.
Import Qz2a0 Qz1740.

Import Qz1843 Qz10a4.

Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz466.

Import Qz1844 Qzfe7 Qzfe9 Qz1092 Qz3383 Qz36bf.
Definition allocation_leaf p:=stable_alloc_site p ||receipt_leaf p.
Definition outside_copy p:=negb(stable_write_mark p ||stable_element_mark p).
End Qz36c0.

Module Qz36c1.
Import Qz2db6.
Import Qz7f Qz14f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.

Import Qz1844 Qz1845 Qz1094 Qz10a2 Qzfe3 Qz461 Qzfe7 Qzfe9.
Import Qz194 Qz466 Qz435.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz1846 Qz17f7 Qz1569 Qz248 Qz1093 Qz1844 Qz1092.
Import Qz1847 Qz1097 Qz1098 Qz1095 Qzfe4 Qz109e Qz1096.
Import Qz10a8 Qz1848.
Import Qz1849 Qz180 Qz7f Qz17e7 Qz1094.

Import HostMemory.
Import Qz4bd Qz1740 Qz3384 Qz32a3 Qz2db9.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36c1.

Module Qz36c2.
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
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.
Import Qz4bf.
Import Qz1b5c Qz2db7 Qz2db6 Qz1b05 Qz39b.
Import Qz2db9 Qz1846 Qz2dbc Qz2dbd Qz17dc.
Import Qz2dbe Qz1b5e Qz2dbf Qz2db8 Qz1844 Qzfe3 Qz248 ProtectedGlobal Qz2a5 Qz3a5 Qz1b5d Qz1b5b Qzdf8 Qz14f7.
Import Qz2dc0 Qz10a7.
Import HostMemory.
Import Qz32a3 Qz1b59 Qz2f5.

Import Qz2dc5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).













Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
End Qz36c2.

Module Qz36c3.
Import Qzc31.
Import Qz6b3.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2a0 Qz3382 Qz19ad Qz3ad Qz1a2 Qz19a3 Qz1a3.

Import Qz184f Qz184e Qz1822 Qzd66 Qz1444 Qzc30 Qzd60 Qz67b Qz6b5 Qzc2d Qz39b Qz1443 Qz1433 Qzd63.
Import ListNotations.

Import Qz14f4.
Import Qz17e7.

(* The cache observes block bindings and the segments of the represented
   block rows. The contents of the builder directory are irrelevant. *)
Inductive cache_row_read {F}(s:state 64 F)hp bs pl rows n bo arr :word 64 ->Prop:=
| cache_block a:contained_word bs 80 a ->cache_row_read s hp bs pl rows n bo arr a
| cache_segment log buf items tab b len a:
instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.In tab items ->instance_segments tab b len ->contained_word b len a ->
cache_row_read s hp bs pl rows n bo arr a.



Lemma catalog_rows_keep {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,cache_row_read s hp bs pl rows n bo arr a ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros(_ & _ & Ix & _) H D B Keep Previous.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(Bm:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a R;apply Keep;now apply cache_block]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->instance_ready s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).

assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) D B _).
intros item base len a I Seg [Left Right].
apply Keep;exact(cache_segment s hp bs pl rows n bo arr journal buf items item base len a Gr Bl I Seg (conj Left Right)). }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.
End Qz36c3.

Module Qz36c4.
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
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.
Import Qz4bf.
Import Qz1b5c Qz2db7 Qz2db6 Qz1b05 Qz39b.
Import Qz2db9 Qz1846 Qz2dbc Qz2dbd Qz17dc.
Import Qz2dbe Qz1b5e Qz2dbf Qz2db8 Qz1844 Qzfe3 Qz248 ProtectedGlobal Qz2a5 Qz3a5 Qz1b5d Qz1b5b Qzdf8 Qz14f7.
Import Qz2dc0 Qz10a7.
Import HostMemory.
Import Qz32a3 Qz1b59 Qz2f5.

Import Qz2dc5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz36c2 Qz36c3 Qz67b Qz9fd Qz32a3 Qzc31 Qz17e7.
Definition cache_loop_word (s:S)hp bs pl rows n bo arr a:=
cache_row_read s hp bs pl rows n bo arr a \/ w2n a+8<=w2n bs \/
exists world item b len,witness_storage_cache s hp world item /\instance_segments item b len /\
w2n arr+128<=w2n b /\contained_word b len a.

Definition loop_cache_layout (start caller:S)bo arr pl rows n bs:=
forall s,caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop)s(receipt_part false)caller ->
exists c raw stable read hp,receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\
heap_ptr_at s hp /\entry_cache start s bs arr /\
forall a,cache_loop_word s hp bs pl rows n bo arr a ->read a.
End Qz36c4.

Module Qz36c5.
Import Qz2f4.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz3382 Qz19ad Qz3ad Qz19a3.

Import Qz184e Qzc30 Qz183 Qz9fd Qz9f7 Qz67b Qzdb Qz39b Qz191 Qz248 Qzd95 Qz9ff Qz5f6 Qz1a3 Qz7e Qz50 Qz19b Qz5f5 Qzfe3.
Import Qz17 Qz2ff Qz1a2 Qz4b Qz630.
Import Qz2a0 Qz1740.

Import Qz1843 Qz10a4.

Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz466.

Import Qz1844 Qzfe7 Qzfe9 Qz1092 Qz3383 Qz36bf.

Import Qz2db9 Qz36c1 Qz36c0 Qz1096 Qz1094 Qz1846.
Definition before_leaf p:=push_command p ||allocation_leaf p.

Import Qz2dc0 Qz1741 Qz3384 Qz2dbe Qz36c4 Qz36c2 Qz2dbf Qz1b58.
Definition no_push f:=receipt_callee f && negb(bool_decide(f=strlit "lst_push")).
Definition simple_site p:=negb(before_leaf p) || receipt_leaf p.
Fixpoint before_loop_check(p:prog 64):bool:=
if raw_loop_parent p then true else
negb(before_leaf p) &&
match p with
|Seq a b=>invariant_check before_leaf no_push a &&
forallb simple_site(invariant_sites before_leaf a) && before_loop_check b
|Dec _ _ _ b=>before_loop_check b
|DecCall _ _ f _ b=>no_push f &&before_loop_check b
|_=>false end.

Example checked_loop_prefix:before_loop_check receipt_prefix=true /\
replace_spine raw_loop_parent (Seq raw_log_loop after_receipt_rows)(receipt_part false)=Some receipt_prefix.
Proof. vm_compute;split;reflexivity. Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition loop_geometry (start caller:S)bo arr pl rows n bs:=
forall s,caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop)s(receipt_part false)caller ->
entry_cache start s bs arr ->
exists c raw stable read hp,Qz2db8.receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\
heap_ptr_at s hp /\forall a,cache_loop_word s hp bs pl rows n bo arr a ->read a.
End Qz36c5.

Module Qz36c6.
Import Qz2f4.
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
Import Qz12f1 Qz1cba Qz20dc Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a2 Qz32a3 Qz5 Qz9fd Qz1d Qz9b5 Qzcff Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz3382 Qz19ad Qz3ad Qz19a3.

Import Qz184e Qzc30 Qz183 Qz9fd Qz9f7 Qz67b Qzdb Qz39b Qz191 Qz248 Qzd95 Qz9ff Qz5f6 Qz1a3 Qz7e Qz50 Qz19b Qz5f5 Qzfe3.
Import Qz17 Qz2ff Qz1a2 Qz4b Qz630.
Import Qz2a0 Qz1740.

Import Qz1843 Qz10a4.

Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz466.

Import Qz1844 Qzfe7 Qzfe9 Qz1092 Qz3383 Qz36bf.

Import Qz2db9 Qz36c1 Qz36c0 Qz1096 Qz1094 Qz1846.
Import Qz36c5.


Definition tail_sites b:=invariant_sites receipt_leaf (vector_tail b).
End Qz36c6.

Module Qz36c7.
Import Qz31f.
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
Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz109c Qz3383 Qz32a3 Qz3382 Qz109a Qzd55 Qz9b5 Qzd5c Qz14f7 Qz5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3384 Qz36a7 Qz1848 Qzfe3 Qz461 Qz45f Qz4b2.


Import Qz36a8 Qz36a9 Qz36aa Qzfdf Qz65a Qz51.

Import SourceSemantics.
Import Qz36ab Qz36ac Qz19b Qz1d.

Import Qz36af Qz60f Qz8c Qz191.
Import Qz36b5 Qz36b4 Qz21f9 Qz10ba Qz5d9 Qz5db.

Import Qz36b6 Qzdb Qz9ec Qzd57.
(* The three writers share the same catalog requirement. The block
   pointer and storage scratch key at the reached site identify the
   journal's lower bound, even inside the marked receipt prefix. *)
End Qz36c7.

Module Qz36c8.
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
Import Qzcdb Qz1427 Qz13e5 Qz3 Qz2f5 Qzcda Qz13e7 Qzd5e Qzce5 Qz60f Qz19d Qz7e Qz50 Qz10dc Qz5 Qz1d Qz1f54 Qz112e.
Open Scope N_scope.

Import Qz19a6 Qzc7f Qz1a2 Qz10de Qzcd3 Qz4be Qz191 Qz4da Qz1c8 Qz1c7 Qz17 Qzd4b Qz5f Qz4b Qz162 Qz46 Qz22 Qz19b Qz51 Qz2ff Qz1a3 Qz437 Qz14f7 Qz14be Qz1443 Qz516 Qz40a Qz31c.

Local Example setup_route:unique_route [seq_second;seq_second] beacon_site_mark bal_initialization_site first_system_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example keys_ok:
forallb(fun k=>forallb(Qz2f5.entry_ok k after_builder_name)(functions guestAst) &&
keeps_key k after_builder_name first_system_site)
[strlit "bal_accounts";builder_key;builder_index_name true;builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma transaction_setup_origin {F}(start en:state 64 F):
mapped start ->reached Qz1d.entry_call start tx_body en ->
exists s b,reached Qz1d.entry_call start bal_initialization_site s /\
evaluate(bal_call,s)=(None,b) /\reached first_system_site b tx_body en.
Proof.
intros M At.
destruct(reached_transaction_history_path start en M At)as(init & head & ordinal & ls & val & last & Seen & ToEn & _).
destruct(systems_before_loop start init M Seen)as(call & Root & ToInit).
destruct(recover_route _ _ _ _ start call setup_route (proj1 M) Root)as(s & Visit & Path).
exists s,call;split;[exact Visit|split].
- rewrite bal_site_shape in Path.
cbn[Qz4be.follows_route descend]in Path.
destruct Path as(p & u & Eq & First & Rest);injection Eq as <-.
cbn[Qz4be.follows_route descend]in Rest.
destruct Rest as(q & v & Eq & Second & _ & ->);injection Eq as <-.
inversion First;subst;inversion Second;subst.
match goal with H:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end;assumption.
- exact(reached_trans _ _ _ _ _ _ (route_reaches _ _ _ _ _ ToInit) ToEn).
Qed.
Lemma transaction_setup_tables {F}(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
exists b floor,installed_builder_regions b floor /\reached first_system_site b tx_body en /\code b=guest_table.
Proof.
intros M Base U P R Time.
destruct(transaction_setup_origin start en M R)as(s & b & Visit & Run & To).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as T.
pose proof(bal_site_arenas start s lower M Base U P Visit
ltac:(pose proof(path_clock_bound _ _ _ _ To);lia))as A.
pose proof A as(h & fp & sp & (H & _) & _ & Hi & _).
exists b,(w2n h);refine(conj _ (conj To (proj1(mapped_preserved _ _ _ _ Run Ms)))).
exact(proj1(returning_builder_regions s b (w2n h) Ms A (ex_intro _ h(conj H(conj(N.le_refl _)Hi))) Run)).
Qed.

Definition setup_keys:=[strlit "bal_accounts";builder_key;builder_index_name true;builder_index_name false].
Lemma setup_key_frame {F}(s t:state 64 F)p:
code s=guest_table ->reached first_system_site s p t ->
forall key,List.In key setup_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C To key I.
pose proof keys_ok as K;apply forallb_forall with(x:=key)in K;[|exact I].
apply andb_true_iff in K;exact(proj2(reached_keeps_key _ _ (proj1 K) _ _ _ _ C (proj2 K) To)).
Qed.

Lemma transaction_setup_order {F}(start en:state 64 F) lower p (t:state 64 F) dir buf:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
reached tx_body en p t ->
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n dir<=w2n buf /\
(forall ix,FLOOKUP(globals en)(builder_index_name true)=Some(ValWord ix) ->
w2n dir+176<=w2n ix /\w2n ix+88<=w2n buf) /\
forall key,List.In key setup_keys ->FLOOKUP(globals t)key=FLOOKUP(globals en)key.
Proof.
intros M B U P R Time To Name Key.
destruct(transaction_setup_tables start en lower M B U P R Time)
as(b & floor & (tab & key & hp & _ & _ & _ & _ & Buf & Init) & Path & Code).
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(next & Tab & T & _ & stor & _ & Nxt & _ & last & Stor & Len & _ & High).
pose proof(setup_key_frame _ _ _ Code Path)as Keep.
rewrite(Keep _ (or_introl eq_refl))in Name.
rewrite(Keep _ (or_intror(or_introl eq_refl)))in Key.
change(FLOOKUP(globals b)builder_key=Some(ValWord key))in Buf.
change(FLOOKUP(globals b)(builder_index_name true)=Some(ValWord stor))in Stor.
rewrite Name in Tab;injection Tab as <-;rewrite Key in Buf;injection Buf as <-.
split;[lia|split].
- intros ix Ix;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))))in Ix.
rewrite Ix in Stor;injection Stor as <-;lia.
- intros k I;rewrite(Keep k I);exact(setup_key_frame _ _ _ Code (reached_trans _ _ _ _ _ _ Path To) k I).
Qed.
End Qz36c8.

Module Qz36c9.
Import Qz2b8b Qz268e.
Import Qz1a20.
Import Qz50.
Import Qz1a38.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzd6b Qzc2d Qz1cba Qz268e Qz13e7 Qz13e5 Qzd62 Qz266e Qzdb Qz3 Qz2f5 Qz161 Qzd68 Qz46 Qz2671 Qz17 Qz2b89 Qz19d Qz7e Qz2b8c Qz2b8b Qz1a27 Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz1a40 Qz26ba Qz211a Qz19ae Qz5f4 Qz1175.
Import Qz35da Qz35d5 Qz35ce.
Import Qz164f.
Import Qz19d5.
Import Qz3497.
Import Qz314f.
Import Qz2b68.
Import Qz2ff.
Import Qz14e7.
Import Qz35d9.
Import Qz26f8.
Import Qz2ba6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2b8e Qz2b77 Qz2692 Qz164a Qz164e Qz1a29 Qz1a3f Qz162.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2b8f Qz2b90 Qz19b1 Qz9f7 Qz2b8b.

Import Qz2b91 Qz35ce Qz35d3 Qz35d4 Qzd6b Qz4b Qz19d1 Qz2a54 Qz26b7 Qz1654.


(* The private memory of a finished scan together with its packet. *)
Definition scan_reserved {F}(s:state 64 F) hp tab rows R X (packet p:word 64) len :=
scan_private s hp tab rows R X p len \/(p=packet /\len=96).

Lemma scan_reserved_span {F} X (origin s:state 64 F) hp rows R out tab:
xgroup_inv X origin s hp rows R out ->accounts_inv s hp tab rows R X ->
forall p len,scan_reserved s hp tab rows R X out p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->segment_apart c k p len.
Proof.
intros G A p len [P|(-> & ->)];[exact(scan_private_span X origin s hp rows R out tab G A p len P)|].
destruct G as((_ & Sep & _) & (Below & _ & _ & _ & Out & _)).
destruct(Below out 96 Out)as(B1 & B2 & B3);do 3(split;[lia|]).
intros c k I;exact(proj1(proj2(proj2(proj2(Sep c k I))))out 96 Out).
Qed.

Lemma reserved_clear_private {F} X (s:state 64 F) hp rows R out tab(sys:state 64 HostMemory.HostMemory) bs tx arr:
accounts_inv s hp tab rows R X ->
clear_scan sys bs tx arr(scan_reserved s hp tab rows R X out) ->clear_scan sys bs tx arr(scan_private s hp tab rows R X).
Proof.
intros A(C1 & _ & (w & q & Live & C3) & C4).
split;[intros c l J;exact(C1 c l(or_introl J))|split;[|split]].
- destruct(accounts_at_intro _ _ _ _ _ (proj2(proj2 A)))as(ks & ns & ord & half & AT).
exists ns,((2*half+1)*32);split.
+ right;exact(accounts_at_table_piece _ _ _ _ _ _ _ _ _ _ _ AT (or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
+ destruct AT as[(_ & _ & _ & Min & _)|(pos & next & _ & _ & _ & _ & Min & _)];lia.
- exists w,q;split;[exact Live|intros b k c l Seg J;exact(C3 b k c l Seg(or_introl J))].
- intros u Q h old Rows Ready r I b k c l Seg J;exact(C4 u Q h old Rows Ready r I b k c l Seg(or_introl J)).
Qed.

Theorem reserved_scan_clear (last origin z sys:S) bs arr tx packet hp dir registry regions X ws pl msg item
h0 previous prior oldOwn oldTx world:
xgroup_inv X origin last hp registry regions packet ->
accounts_inv last hp dir registry regions X ->
scan_cache_data last ws bs pl msg X item ->
X (n2w 88)(w2n arr+128-88) ->w2n bs+80<=w2n arr+128 ->88<=w2n bs ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
top_state z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,scan_private last hp dir registry regions X b k ->oldOwn b k) ->
live_cache sys world item ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
clear_scan sys bs tx arr (scan_reserved last hp dir registry regions X packet).
Proof.
intros Group0 Accounts Data Prefix Order Low Floor Age Upper Top Packet Inc0 Live Write.
assert(Inc:forall c len,scan_reserved last hp dir registry regions X packet c len ->oldOwn c len)
by(intros c len [J|(-> & ->)];[exact(Inc0 c len J)|exact Packet]).
assert(Span:forall c len,scan_reserved last hp dir registry regions X packet c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(scan_reserved_span X origin last hp registry regions packet dir Group0 Accounts c len Part)as(A & B & C & Away).
specialize(Away _ _ Prefix);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia. }
split;[exact Span|split].
- destruct(accounts_at_intro _ _ _ _ _ (proj2(proj2 Accounts)))as(ks & ns & ord & half & AT).
exists ns,((2*half+1)*32);split.
+ left;right;exact(accounts_at_table_piece _ _ _ _ _ _ _ _ _ _ _ AT (or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
+ destruct AT as[(_ & _ & _ & Min & _)|(pos & next & _ & _ & _ & _ & Min & _)];lia.
- split.
+ exists world,item;split;[exact Live|].
intros b k c len Seg Part;destruct Data as(_ & _ & _ & _ & _ & _ & Loc & High).
destruct(Loc b k Seg)as[(_ & End)|Late].
* left;specialize(Span c len Part);lia.
* exact(proj2(proj2(proj2(scan_reserved_span X origin last hp registry regions packet dir Group0 Accounts c len Part))) b k (High b k(conj Seg Late))).
+ intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & (Group & _) & _ & Gap & Bounds & _ & Key & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->gas_cell sys bs i=gas_cell z bs i).
{ intros i Bound;unfold gas_cell;apply Write.
- rewrite frame_slot_offset by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->instance_ready z h0 q ->owns_kept(instance_segments q)z sys).
{ intros q In R p width a Piece0 Cell.
pose proof(proj2(instance_span z h0 q p width R Piece0))as Fit.
pose proof(proj2(Group q In) packet 96 p width Packet Piece0)as Away.
unfold contained_word in Cell;unfold segment_apart in Away.
apply Write;[lia|]. intros ->;rewrite frame_slot_offset in Cell by lia;lia. }
pose proof(saved_account_snapshot z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases (w2n b) (w2n tx))as[Early|Late].
* destruct(account_snapshot_segments z build bs tx h0 previous Rows Ready
(account_snapshot_trans z sys build bs tx Seed FromSys) ht old Table Fresh r I b k Seg Early)
as(q & Q & Piece).
destruct(proj2(Group q (in_or_app _ _ _(or_introl Q))) c len b k (Inc c len Part) Piece);[now right|now left].
* right;specialize(Span c len Part);lia.
Qed.

Theorem recorded_reserved_scan (sys:S) bs arr buf item world txNow:
live_cache sys world item ->heap_ptr_at sys txNow ->w2n bs+80<=w2n arr+128 ->
recorded_beacon_merge sys bs arr buf item ->
exists last hp dir origin packet registry regions records zones X,
saved_scan sys bs arr item last hp dir origin packet registry regions records zones X /\
saved_scan_sources last sys hp dir packet bs arr buf records zones X /\
clear_scan sys bs txNow arr (scan_reserved last hp dir registry regions X packet).
Proof.
intros Live Current FrontNow (initial & last & en & z & finish & ret & pl & rows & n & bo & tx & log & cell & dir & floor & packet & stop & msg & fence & first & hp0 & outer & sources & X & ws0 & h & Facts).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
cbv zeta in Facts.
destruct Facts as(M & At & E & Run & Loop & W & Data & R & D & St & Peer & Protected & Rows & FieldsE & Room & Size & Order & Front & Low & Before & Fit & K & L & T & Floor & Pair & Late & Empty & S0 & Ptr & IxFinish & StoreLayout & Header & SameFinish & Key & Grow & High & Dom & Byte & Mark).
pose proof Loop as((Runtime & hp & parts & records & zones & old & fresh & index & A & Directory & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (origin & registry & regions & Group & Accounts & Private) & Named) & IX) & Covered & _).
pose proof(indexed_storage_loop_frame last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp1 & os & fs & ws & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,gas_cell en bs 32=panSem.Word bw ->root_known_empty en bw).
{ change(forall bw,gas_cell(state_frame en)bs 32=panSem.Word bw ->root_known_empty(state_frame en)bw);now rewrite E. }
assert(Ac:accounts_inv en hp dir registry regions X)by(change(accounts_inv(state_frame en)hp dir registry regions X);now rewrite E).
pose proof(proj1 En)as(Reg & _).
pose proof(scan_private_runtime X origin en hp registry regions packet dir bs tx msg fence first owns
(xinv_frame X origin last en hp registry regions packet E Group) Ac Reg
(proj2(proj2(proj2(proj2(account_workspace_frame last en bs tx buf arr msg owns X E W))))))as Scan.
assert(Away:forall r,List.In r sources ->table_bytes r=32 ->apart_from(scan_private en hp dir registry regions X)r).
{ intros r I Width c k p len PrivatePart Part.
change(scan_private (state_frame en) hp dir registry regions X c k)in PrivatePart;rewrite E in PrivatePart.
destruct(scan_private_span X origin last hp registry regions packet dir Group Accounts c k PrivatePart)as(_ & _ & _ & Apart).
pose proof(Apart p len (proj2(R r I Width) p len Part));unfold segment_apart in *;tauto. }
destruct(merge_registered_catalog initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (scan_private en hp dir registry regions X)
Room M At (proj1 En) (account_workspace_frame last en bs tx buf arr msg owns X E W)
(stable_source_frame last en bs tx sources E St)(builder_storage_peer_frame last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame last en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot last en tx hp0 outer sources D(storage_outer_snapshot_frame last last en tx E(storage_outer_snapshot_start last tx))Ts)
(storage_iterator_rows_frame last en hp0 sources X E R) Floor Pair EmptyEn Run
Scan Away)as(_ & (region & Inc & Keep & _) & _ & _ & _ & (_ & Catalog) & Carry & _).
assert(Kept:owns_kept (scan_private en hp dir registry regions X) en z).
{ intros b k a Part Word;exact(Keep b k a (Inc b k(or_intror(or_intror Part))) Word). }
assert(Final:carries_residents last sys dir).
{ destruct Catalog as(top & ps & rs & zs & os1 & fs1 & ix & Pt & Cat & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gap & _).
unfold heap_ptr_at in Pt;rewrite Ptr in Pt;injection Pt as <-.
assert(Pfinish:heap_ptr_at finish txNow).
{ change(heap_ptr_at(state_frame sys)txNow)in Current;now rewrite S0 in Current. }
assert(G:w2n h<=w2n txNow)by exact(High txNow Pfinish).
intros area Resident.
apply(carries_frame finish sys dir S0 area).
refine(carries_step z finish h txNow dir ps rs zs Cat
(mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M At)) Dom Byte Pfinish G _ _ area
(Carry area (carries_frame last en dir E area Resident))).
- rewrite Key;exact(eq_sym(proj1(proj2 Cat))).
- intros p n0 P a0 C;apply Mark.
+ pose proof(directory_piece_bounds z h dir ps rs zs Cat p n0 P)as(_ & _ & U);unfold contained_word in C;lia.
+ specialize(Gap p n0 P);unfold segment_apart in Gap;unfold contained_word in C;intros ->.
rewrite frame_slot_offset in C by(pose proof(w2n_lt stop);lia);lia. }
change(owns_kept (scan_private (state_frame en) hp dir registry regions X) en z)in Kept.
rewrite E in Kept.
destruct(Grow hp A)as(Dir & Bound).
exists last,hp,dir,origin,packet,registry,regions,records,zones,X.
split.
2:{ split.
{ assert(IxOrigin:builder_index_origin last sys)by
exact(builder_index_origin_trans last finish sys IxFinish (builder_index_origin_frame finish sys S0)).
pose proof(same_storage_trans last finish sys SameFinish (same_storage_frame finish sys S0))as Same.
exists pl,rows,n,bo,tx,log,cell,floor,stop,msg,fence,first,parts.
refine(conj Loop(conj W(conj Directory (conj Protected (conj Final (conj IxOrigin(conj StoreLayout(conj Header(conj Same (conj Named _)))))))))).
intros bound HBound Cache.
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ & _ & ByteZ & _).
pose proof Reg as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _).
refine(merge_storage_reentry initial en z sys ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item
Room M At (proj1 En) (account_workspace_frame last en bs tx buf arr msg owns X E W)
(stable_source_frame last en bs tx sources E St)(builder_storage_peer_frame last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame last en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot last en tx hp0 outer sources D(storage_outer_snapshot_frame last last en tx E(storage_outer_snapshot_start last tx))Ts)
(storage_iterator_rows_frame last en hp0 sources X E R) Floor Pair EmptyEn Run
(storage_index_protected_frame last en bs tx buf arr E Protected)
(scan_headers_frame last en msg E Header) (proj1(proj2 En)) Size Late FrontNow ltac:(lia)
Ptr _ _ _ _ Cache Live _).
- apply High;change(heap_ptr_at(state_frame sys)bound)in HBound;now rewrite S0 in HBound.
- change(memaddrs(state_frame sys)=memaddrs en);rewrite S0;change(memaddrs finish=memaddrs en);now rewrite Dom,DomZ.
- change(be(state_frame sys)=be en);rewrite S0;change(be finish=be en);now rewrite Byte,ByteZ.
- rewrite (f_equal (@globals 64 HostMemory.HostMemory)E:globals en=globals last);exact(proj1 Same).
- intros a End AwayWord;exact(eq_trans(f_equal(fun x=>memory x a)S0)(Mark a End AwayWord)). }
destruct(beacon_packet_registry initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (scan_private en hp dir registry regions X)
Room M At (proj1 En) (account_workspace_frame last en bs tx buf arr msg owns X E W)
(stable_source_frame last en bs tx sources E St)(builder_storage_peer_frame last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame last en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot last en tx hp0 outer sources D(storage_outer_snapshot_frame last last en tx E(storage_outer_snapshot_start last tx))Ts)
(storage_iterator_rows_frame last en hp0 sources X E R) Floor Pair EmptyEn Run Scan Away Size Late)
as(top & previous & prior & oldOwn & Top & _ & Packet & More & _).
assert(top=h)by(pose proof(proj1 Top)as H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;now injection H);subst top.
pose proof Reg as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _).
refine(reserved_scan_clear last origin z sys bs arr txNow packet hp dir registry regions X ws0 pl msg item h previous prior oldOwn tx world
Group Accounts Data (proj1(proj2(proj2 W))) FrontNow Low ltac:(lia) Bound _ Top Packet _ Live _).
- apply High;change(heap_ptr_at(state_frame sys)txNow)in Current;now rewrite S0 in Current.
- intros b k J;apply More;change(scan_private (state_frame en) hp dir registry regions X b k);now rewrite E.
- intros a End AwayWord;exact(eq_trans(f_equal(fun x=>memory x a)S0)(Mark a End AwayWord)). }
exists ws0,pl,msg.
refine(conj Group(conj Accounts(conj Private(conj Data(conj (proj1(proj2(proj2 W))) _))))).
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ & _ & ByteZ & _).
split;[change(FLOOKUP(globals(state_frame sys))(strlit "bal_accounts")=Some(ValWord dir));now rewrite S0|].
split;[change(directory_floor(state_frame sys)bs hp);now rewrite S0|].
split.
- intros top H;apply(N.le_trans _ _ _ Bound);apply High;change(heap_ptr_at(state_frame sys)top)in H;now rewrite S0 in H.
- split;[change(memaddrs(state_frame sys)=memaddrs(state_frame last));rewrite S0,<-E;change(memaddrs finish=memaddrs en);now rewrite Dom,DomZ|].
split;[change(be(state_frame sys)=be(state_frame last));rewrite S0,<-E;change(be finish=be en);now rewrite Byte,ByteZ|].
exact(registry_through_mark X origin last en z finish sys hp registry regions packet dir h Group Accounts E Kept S0 Bound Mark).
Qed.
End Qz36c9.

Module Qz36ca.
Import Base.
Import words.
Import panSem.
Import Qz1a22 Qz1a2d Qz843 Qzf0b Qzdb Qz9fd Qzd66 Qzefa Qz1444 Qzd63 Qz6b0 Qz889 Qz9ec Qzc30 Qz67b Qz162 Qz183 Qz6b5 Qz1175 Qz1a38 Qz1a27 Qz1a21 Qz1a01 Qz1a33 Qz19b6.
Open Scope N_scope.

Import finite_map.
Import Qzd6c Qz3148 Qz1a40 Qz1a34 Qz13e7 Qz1a29 Qz9f7 Qz1edc Qz1a2c.


Import Qz3145 Qz314f Qz3498 Qz175c Qz1714 Qz2a19 Qz18b3 Qz1441.

(* The read-mark table may grow. Restrict its old-address obligation to
   the heap at transaction entry, where the archived index was saved. *)
Lemma scan_snapshot_lower {F}(s t:state 64 F)bs tx h:
account_snapshot s t bs tx ->w2n h<=w2n tx ->account_snapshot s t bs h.
Proof.
intros(S & Mark) L;split;[exact S|].
intros X Old hp r R Name b len Seg Early.
refine(Mark (fun c k=>w2n c<w2n h ->X c k) _ hp r R Name b len Seg ltac:(lia) Early).
intros top q Ready Field c k Piece _ H;exact(Old top q Ready Field c k Piece H).
Qed.

Definition archived_index (s:state 64 HostMemory.HostMemory) bs arr buf :=
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->target_clear s bs h arr ix /\w2n arr+128<=w2n(table_address ix) /\
apart_from(fun b len=>b=buf /\len=64)ix.

Lemma scan_storage_protected (s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
transaction_fields_after_record t tx ->archived_index s bs arr buf ->
storage_index_origin s t ->(forall h,heap_ptr_at s h ->w2n h<=w2n tx) ->
account_snapshot s t bs tx ->storage_index_protected t bs tx buf arr.
Proof.
intros(_ & top & ps & rs & zs & os & fs & index & Top & _ & Bl & _ & Group & Fresh & _)
Fields Archive Origin Limit Snap hp old fresh ix Ptr Block Tr Members Name Ready.
destruct(Origin hp ix Ptr Name Ready)as(h & H & N & R).
destruct(Archive h ix H N R)as((Bounds & _ & _ & Old) & Low & Gap).
specialize(Limit h H).
refine(conj Low(conj _ Gap)).
intros b k c len J Seg;destruct(Bounds c len Seg)as(B & _ & U).
destruct J as[(-> & ->)|[(-> & ->)|(r & I & Part)]].
- pose proof(reusable_table_start t hp ix c len (fresh_instance_is_reusable t hp ix Ready) Seg).
left;change(w2n(n2w 88:word 64))with 88;lia.
- right;lia.
- destruct(in_app_or _ _ _ I)as[A|A].
+ assert(E:old=os).
{ apply(rows_unique t bs _ hp top old os Block Bl).
- intros q K;exact(Members q(in_or_app _ _ _(or_introl K))).
- intros q K;exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl K)))). }
subst old.
exact(Old t (scan_snapshot_lower s t bs tx h Snap Limit) top os Bl
(fun q K=>Fresh q (in_or_app _ _ _(or_introl K))(or_introl K)) r A b k c len Part Seg).
+ destruct(forall2_in_right _ _ _ _ Tr A)as(spec & J & (_ & Field) & _).
pose proof(Fields spec _ J Field).
pose proof(reusable_table_start t hp r b k (Members r I) Part).
right;lia.
Qed.
End Qz36ca.

Module Qz36cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qz14a5 Qz150d Qz13e7.
Import Qz50.
Import Qz1431 Qz14f2 Qz151b Qz14d5 Qz14f1 Qz14ef Qz1430 Qz14be Qz151e Qz151c.

(* A region X that nothing may overlap, written as a catalog: one record in the
   low memory every table already avoids, whose list zones are X.  Lemmas that
   keep the tables and the index apart from the catalog then keep them apart
   from X. *)
Definition any_region (b:word 64)(n:N):=True.
Definition low_record (a:word 64):=a=(n2w 88:word 64).
Definition region_zones (X:word 64->N->Prop):list_zones:=fun _ _ b n=>X b n.
Lemma region_separates X r:
catalog_separates_table any_region low_record(region_zones X)r ->apart_from X r.
Proof.
intros Sep b n c k In Seg;destruct(Sep c k Seg)as(_ & _ & Zone).
exact(Zone _ BalanceList b n eq_refl In).
Qed.
Definition region_words {F}(X:word 64->N->Prop)(m0:word 64->word_lab 64)(s:state 64 F):=
forall b n a,X b n ->contained_word b n a ->memory s a=m0 a.
Definition region_beside {F}(X:word 64->N->Prop)m0(s:state 64 F)bs pl rows n bo arr tx log buf:=
region_words X m0 s /\(forall b k,X b k ->segment_apart b k buf 64) /\
separated_builder_index s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf any_region low_record(region_zones X) /\
exists hp,heap_ptr_at s hp /\(forall b k,X b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp) /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)any_region low_record(region_zones X).

(* Writing the lookup key into the builder's own buffer. *)
Theorem region_key_piece {F}X m0(s t:state 64 F)p buf bs pl rows n bo arr tx log:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
evaluate(p,s)=(None,t) ->region_beside X m0 s bs pl rows n bo arr tx log buf ->
region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros Piece M K Low Hi Group Run (Words & Away & Index & hp & H & Fits & Snap).
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(_ & Around).
split;[|split;[exact Away|split;[exact(separated_index_key_piece s t p buf bs pl rows n bo arr tx log _ _ _ Piece M K Low Hi Group Index Run)|]]].
- intros b k a In Cell;rewrite Around;[exact(Words b k a In Cell)|].
pose proof(Away b k In);unfold segment_apart,contained_word in *;lia.
- pose proof Group as(front & xs & ys & Ph & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr (BuilderKeyBuffer buf) tx buf eq_refl Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exists hp;split;[unfold heap_ptr_at;rewrite Same;exact H|split;[exact Fits|]].
refine(proj1(catalog_snapshot_after_growth s t hp hp bs pl rows n bo arr tx log _ _ _ _ _ _ _ Snap (directory_growth_refl hp _ _ _)
(N.le_refl _) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D Byte _ _ _)).
+ split;[exact D|intros a Cell;apply Around;unfold contained_word in Cell;lia].
+ split;[exact D|intros a Cell;apply Around;unfold contained_word in Cell;lia].
+ intros old fresh B T Gr q b len a In Seg Cell;apply Around.
pose proof(proj2(proj1 Gr q In) _ _ _ _ Region Seg);unfold segment_apart in *;unfold contained_word in Cell;lia.
Qed.
End Qz36cb.

Module Qz36cc.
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
Import SourceSemantics.
Import Qzd62 Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992 Qzde7 Qzd60 Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51 Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3 Qz1441 Qz14a0 Qz63d Qz634 Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz14a4 Qz1517 Qz1518 Qz1519 Qzd5f Qz43b Qz5d5 Qz654 Qz151a Qz14a5 Qz150d Qz14e8 Qz14e7 Qz14be Qz1430 Qz1429 Qz14d5 Qz14ef Qz14f1 Qz1514 Qz14f0 Qz66d Qzd75 Qzd82 Qz993 Qzd74 Qz14eb Qzdfa Qz994 Qz150f Qz1515 Qz14e3 Qz9ff Qza15 Qz60f Qzb33 Qzb34 Qzb1e Qz191 Qz5da Qz5fa Qz5f8 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz7f Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz22 Qz43a Qz9cc Qz6af Qz6b1 Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz437 Qz63 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e Qzced Qzcda Qzd54 Qzd57 Qz5c4 Qz66e Qz9fc Qzde6 Qz9e3 Qz9b7 Qzd18 Qz1544 Qz14f8 Qze63 Qz14fa Qz1543 Qz14e9 Qz149f Qz14fb Qz14fc Qz13e5 Qz153e Qz153f Qz1540 Qz1541 Qz14f3 Qz13e2 Qz70 Qz151c Qz1542 Qz1545 Qz1546 Qz1547 Qz151e Qz14ee Qz151f Qzd19 Qzd0d Qz1444 Qzcfa Qz151b Qz14f2 Qz36cb.
Open Scope N_scope.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

Lemma region_beside_same {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf:
state_frame t=state_frame s ->region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof. intros E R;change(region_beside X m0(state_frame t)bs pl rows n bo arr tx log buf);rewrite E;exact R. Qed.
Lemma apart_separates (X:word 64->N->Prop) r (owns:word 64->N->Prop) k:
40<=k ->owns(n2w 88)k ->apart_from owns r ->apart_from X r ->catalog_separates_table any_region low_record(region_zones X)r.
Proof.
intros Wide Own Away Beside b len Seg;split;[exists b,len;split;[exact Logic.I|lia]|split].
- intros ad ->;pose proof(Away _ _ b len Own Seg);unfold segment_apart in *;lia.
- intros ad kind p m _ In;exact(Beside p m b len In Seg).
Qed.

(* Inserting into one of the block or transaction tables. *)
Theorem region_table_set {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in 88<=w2n bs ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros owns Low G Member Slot M T K V Fit Query Run (Words & Away & Index & hp & H & Fits & Snap).
destruct Snap as(os & fs & B & Y & Group & Sep).
destruct(framed_owned_record_set_origin s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret X G Member Slot M T K V Fit)
as(top & old & fresh & P & _ & _ & Bl & Tx & New & Grow & Keep & _).
- intros h xs ys X1 Y1 Gr a Q;destruct(Query h xs ys X1 Y1 Gr a Q)as(b & len & In & C);exists b,len;split;[tauto|exact C].
- intros h Ph b len In;unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-;exact(Fits b len In).
- intros h xs ys _ X1 Y1 Gr q In.
destruct(record_groups_agree s hp h bs tx _ _ os fs xs ys _ _ B Y Group X1 Y1 Gr)as(<- & <-).
exact(region_separates X q(Sep q In)).
- exact Run.
- split;[|split;[exact Away|split]].
+ intros b len a In C;rewrite(Keep b len a(or_intror In)C);exact(Words b len a In C).
+ exact(catalog_index_peer_set s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret buf any_region any_region low_record(region_zones X)
G Member Slot M T K V Fit Query Index(fun _ _ I=>I)Run).
+ exists top;split;[exact P|split;[intros b len In;pose proof(Fits b len In);pose proof(Grow hp H);lia|]].
exists old,fresh;split;[exact Bl|split;[exact Tx|split]].
* split;[|exact(proj2 New)];intros q In;destruct(proj1 New q In)as(Rd & Ap);split;[exact Rd|intros b len c k O Sg;exact(Ap b len c k(or_introl O)Sg)].
* intros q In;pose proof(proj2(proj1 New q In))as Ap.
apply(apart_separates X q owns(w2n bs+80-88));[lia|left;unfold withdrawal_block_regions;auto 12| |];intros b len c k O Sg;[exact(Ap b len c k(or_introl O)Sg)|exact(Ap b len c k(or_intror O)Sg)].
Qed.

(* Marking an account as read by the block. *)
Theorem region_block_mark {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf addr ret:
let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M G Addr Fit Query Run Beside.
pose proof Beside as(_ & _ & _ & hp & Hp & _).
pose proof G as(front & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(Cover:forall h xs ys,List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row en tx)tx_rows ys ->instance_group en h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall x,query_words addr (record_key_size row)x ->exists b len,
(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\table_address q<>table_address item /\instance_segments q b len) /\contained_word b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q & b & len & InQ & Seg & Cell).
assert(Gr0:instance_group en hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh))
by(change(instance_group(state_frame en)hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old)
by(change(List.Forall2(represents_block_row(state_frame en)bs)(block_rows++[account_index_table]) old);rewrite Entry;exact Block).
assert(T0:List.Forall2(represents_block_row en tx)tx_rows fresh)
by(change(List.Forall2(represents_block_row(state_frame en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(record_groups_agree en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique).
apply in_or_app;right;rewrite <-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
apply(region_beside_same X m0 fin t);[exact Exit|].
exact(region_table_set X m0 en fin bs pl rows n bo arr tx log buf true row(table_address item)addr(n2w 1)rv Low Ge Member Se Me T K V Fit Cover Body
(region_beside_same X m0 s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.

(* Looking an account up in the witness. *)
Theorem region_witness X m0 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n sponge_frontier<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
region_beside X m0 en bs pl rows n bo arr tx log buf ->region_beside X m0 last bs pl rows n bo arr tx log buf.
Proof.
intros D start At Nib Nlo U P G Floor High Run Time (Words & Away & Index & hp & Hp & Fits & Snap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(front & _ & _ & Ph & _ & Hi & BsFit & TxFit & _).
unfold heap_ptr_at in Ph;rewrite Hp in Ph;injection Ph as <-.
assert(Low:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
assert(Old:forall x,w2n nib+64<=w2n x ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L L' H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|split;[exact Away|split;[exact(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf _ _ _ D At Nib Nlo U P G Index Floor Run Time)|]]].
- intros b len a In Cell;pose proof(High b len In);pose proof(Fits b len In);unfold contained_word in Cell.
rewrite Old;[exact(Words b len a In Cell)|lia|lia|lia].
- exists next;split;[exact H|split;[intros b len In;pose proof(Fits b len In);lia|]].
refine(proj1(catalog_snapshot_after_growth en last hp next bs pl rows n bo arr tx log _ _ _ _ _ _ _ Snap(directory_growth_refl hp _ _ _)
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
+ split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Old;lia].
+ split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Old;lia].
+ intros old fresh B T Gr q b len a In Seg Cell.
destruct(proj1 Gr q In)as(Ready & Ap);pose proof(instance_span en hp q b len Ready Seg)as Sp.
destruct Ready as(Base & Wd & Wide & Content);pose proof(table_contents_segments en hp _ _ _ _ Content Base Wide b len Seg)as Sz.
pose proof(Ap(n2w 88)(w2n bs+80-88)b len ltac:(left;unfold withdrawal_block_regions;auto 12)Seg)as Aw.
unfold segment_apart in Aw;change(w2n(n2w 88:word 64))with 88 in Aw;unfold contained_word in Cell;apply Old;lia.
Qed.

(* Allocating the index entry of an account. *)
Theorem region_index_alloc {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial alloc_body s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
active_block_transaction_tables s bs pl rows n bo arr tx log region ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros region M Base Root Low Before Hi Align KB Group Run (Words0 & Gap & Index & hp & Hp & Fits & Snapshot).
destruct Group as(h & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(Index hp old fresh Hp B T Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(pinned:=builder_protected_segments bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/X b len).
assert(Sep:apart_from(with_builder_buffer owns buf)r).
{ intros b k c len [[O|Piece]|O] Seg.
- exact(Apart b k c len O Seg).
- exact(region_separates X r SeparatedRanges b k c len Piece Seg).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,with_builder_buffer owns buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L & W & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b k Seg).
- exact(Fits b k Piece).
- unfold sourceBase in Low;lia. }
destruct(index_allocation_updates_row_origin initial s t hp r buf rv owns M Base Root Hp A ltac:(lia) Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia) KB Global Run)
as(top & arrays & Ptr & Al & Span & New & Away & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x [Bcell|[Tcell|(q & b & k & In & Seg & Cell)]].
- apply(Words (n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold contained_word in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold contained_word in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold withdrawal_block_regions,region;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold segment_apart in *;unfold contained_word in Cell;lia. }
split;[|split;[exact Gap|split]].
- intros b len a In Cell;rewrite(Words b len a(or_intror In)Cell);[exact(Words0 b len a In Cell)|].
pose proof(Gap b len In);unfold segment_apart,contained_word in *;lia.
- intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(sparse_frame_row_lists s t bs tx hp top _ old fresh xs ys ltac:(lia) TL (proj1 Span) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists(replace_arrays r arrays);split.
{ rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_builder_index) _ _ Run);exact Global. }
split;[exact Width|split;[exact Order|split;[exact New|split;[|split]]]].
+ intros b len c k O Seg;exact(Away b len c k (or_introl(or_introl O)) Seg).
+ intros b len c k O Seg;exact(Away b len c k (or_intror O) Seg).
+ apply(apart_separates X _ pinned(w2n bs+80-88));[unfold sourceBase in Low;lia|left;split;reflexivity| |].
* intros b len c k O Seg;exact(Away b len c k (or_introl(or_introl O)) Seg).
* intros b len c k O Seg;exact(Away b len c k (or_introl(or_intror O)) Seg).
- exists top;split;[exact Ptr|split;[intros b len In;pose proof(Fits b len In);lia|]].
refine(proj1(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log region _ _ _ _ _ _ Snapshot(directory_growth_refl hp _ _ _)
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D Byte _ _ _)).
+ split;[exact D|intros a C;apply Keep;left;exact C].
+ split;[exact D|intros a C;apply Keep;right;left;exact C].
+ intros xs ys X1 Y1 All q b len a In Seg Cell.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;right;right;exists q,b,len;auto.
Qed.
End Qz36cc.

Module Qz36cd.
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
Import SourceSemantics.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992 Qzde7 Qzd60 Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51 Qz5f5 Qz148f Qz14a5 Qz150d Qzdeb Qz13e7 Qz1440 Qzd62 Qz1531 Qz14f3 Qz153c Qz14d5 Qz14be Qz14f1 Qz153b Qz1525 Qz152b Qz1530 Qz1523 Qz14bb Qz14bc Qz14eb Qz14f0 Qz993 Qz6af Qz681 Qz52c Qz67d Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz186 Qz64b Qz649 Qz5c4 Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz562 Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz994 Qz66d Qz974 Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz17e Qzae6 Qz4d0 Qz196 Qza12 Qzcfe Qz9f2 Qza4 Qzd0a Qzd04 Qze6d Qze6e Qzdf9 Qze6f Qz9ec Qz150c Qz150e Qz1510 Qze70 Qz14ef Qz14e3 Qz1425 Qz1430 Qzc2c Qz1516 Qz9ff Qza15 Qz60f Qzb33 Qzb34 Qzb1e Qz191 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz7 Qz7f Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz19b Qz22 Qz43a Qz9cc Qz6b1 Qz431 Qz9b5 Qz9c4 Qz437 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzced Qzcda Qzd5f Qzd54 Qzd57 Qz66e Qz9fc Qzd75 Qzd82 Qz1515 Qz149f Qz13e2 Qz70 Qz1499 Qzde6 Qz9e3 Qzd18 Qz1532 Qz149e Qz13e6 Qz1458 Qz1227 Qzd6c Qz1457 Qz13e3 Qz1441 Qz14a0 Qz63d Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz14a4 Qz1517 Qz1518 Qz1519 Qz43b Qz5d5 Qz654 Qz151a Qz14e8 Qz14e7 Qz1429 Qz1514 Qzd74 Qzdfa Qz150f Qz1544 Qz14f8 Qze63 Qz14fa Qz1543 Qz14e9 Qz14fb Qz14fc Qz13e5 Qz153e Qz153f Qz1540 Qz1541 Qz151c Qz1542 Qz1545 Qz1546 Qz1547 Qz151e Qz14ee Qz151f Qzd19 Qzd0d Qz1444 Qzcfa Qz151b Qz14f2 Qz36cb Qz153d Qz1521 Qz1520 Qz151d Qz1533 Qz1513 Qz135a Qz36cc.
Open Scope N_scope.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation getcode:=(function_body guestFn_get_code).

(* Writing the storage key of the block. *)
Theorem region_storage_key {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log kb:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->(forall b k,X b k ->segment_apart b k buf 52) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer kb) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
region_beside X m0 s bs pl rows n bo arr tx log kb ->region_beside X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros buf Lo End Early Apart G Gl Dom Byte W (Words & Away & Index & hp & Hp & Fits & Snap).
pose proof G as(front & _ & _ & Ph & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ph;rewrite Hp in Ph;injection Ph as <-.
split;[|split;[exact Away|split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log(BuilderKeyBuffer kb)kb _ _ _ Lo End Early G Index Gl Dom Byte W)|]]].
- intros b k a In Cell;rewrite W;[exact(Words b k a In Cell)|].
pose proof(Apart b k In);unfold segment_apart,contained_word in *;lia.
- exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact Hp|split;[exact Fits|]].
exact(proj1(catalog_snapshot_frame_with_write s t hp bs pl rows n bo arr tx log(BuilderKeyBuffer kb)_ _ _ Snap Lo End TxFit Dom Byte W)).
Qed.
(* Marking the code of an account as read by the transaction. *)
Theorem region_code_mark {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log kb:
let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
region_beside X m0 s bs pl rows n bo arr tx log kb ->region_beside X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros builder Low M G addr FitKey Addr Run Beside.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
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
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Qzdf9.active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(region_beside_same X m0 fin t);[exact Exit|].
refine(region_table_set X m0 en fin bs pl rows n bo arr tx log kb false row(table_address item)addr(n2w 1)rv Low Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia) _ Body(region_beside_same X m0 s en bs pl rows n bo arr tx log kb Entry Beside)).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
Theorem region_get_code {F}X m0(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log kb rv:
let buf:=block_key_address bs in let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->(forall b k,X b k ->segment_apart b k buf 52) ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
region_beside X m0 s bs pl rows n bo arr tx log kb ->region_beside X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros buf builder Low M Dir G Snapshot Sk Lo End Early Covered Away Apart Run Beside.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
destruct(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>active_block_transaction_tables x bs pl rows n bo arr tx log builder /\region_beside X m0 x bs pl rows n bo arr tx log kb)
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj G Beside))as(_ & _ & _ & _ & _ & _ & Out).
- intros x y stop more Grow Data Dom Byte (Gr & Be).
assert(Keep:unchanged_around_bytes x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
split;[exact(active_storage_key_frame x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep)|].
exact(region_storage_key X m0 x y bs pl rows n bo arr tx log kb Lo End Early Apart Gr Gl Dom Byte Keep Be).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(catalog_snapshot_frame_with_write s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(catalog_code_mark u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
+ exact(proj1(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ refine(region_code_mark X m0 u mid bs pl rows n bo arr tx log kb Low Me Gu Fit Key Mark _).
exact(region_storage_key X m0 s u bs pl rows n bo arr tx log kb Lo End Early Apart G Gl Dom Byte W Beside).
- exact Run.
- exact Out.
Qed.

(* Appending to or removing from the lists of an account. *)
Theorem region_vector {F}X m0(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_incorporate_call en ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->
separated_builder_index u bs pl rows n bo arr tx log builder buf segments records zones ->pinned_sources u tx pins ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones bs 80 ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
(forall b len,X b len ->catalog_protected_region segments records zones b len) ->
region_beside X m0 u bs pl rows n bo arr tx log buf ->region_beside X m0 z bs pl rows n bo arr tx log buf.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand Guard (Words0 & Gap & IndexX & front0 & Hp0 & Fits & SnapX).
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f Qz148f.withdrawal_account_changes)by(cbn[Qz148f.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:check_marks [] cmd=true /\writes_other_heap cmd=true /\excludes_site mem_init_mark after_memory_init cmd=true /\
keeps_key(strlit "bs")after_init_name cmd=true /\keeps_key(strlit "ts")preserves_transaction_pointer cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first [lookup_merge_table_body Look (function_body guestFn_add_balance_change)
|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)
|lookup_merge_table_body Look (function_body guestFn_add_code_change)
|lookup_merge_table_body Look (function_body guestFn_add_storage_write)
|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)
|lookup_merge_table_body Look (function_body guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks & Pure & NoInit & Block & Tx).
pose proof Group as(front & old & fresh & H & A & Hi & BL & TL & _ & _ & B & T & _ & Gr & _).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-;pose proof(proj1 Dir)as H.
destruct(returning_marked_heap_floor cmd u z (w2n hp) rv C Marks Pure NoInit
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Run)as(stop & Ptr & Grow).
assert(Range:heap_in_range u).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(cmd,u)
(reached_trans _ _ _ _ _ _ ToB At) Pure _ _ Run Logic.I (N.le_0_l _) Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
destruct(IndexX hp old fresh H B T Gr)as(r' & Name' & _ & _ & Ready' & Apart' & Scratch' & SepX).
assert(Er:r=r').
{ apply(ready_instance_unique u hp hp);[exact(fresh_instance_is_reusable u hp r Ready)|exact(fresh_instance_is_reusable u hp r' Ready')|].
rewrite Name in Name';injection Name' as E;exact E. }
subst r'.
unfold heap_ptr_at in Hp0;rewrite H in Hp0;injection Hp0 as <-.
set(held:=fun a=>active_record_cells bs tx(old++fresh)a \/instance_cell r a \/exists b len,X b len /\contained_word b len a).
set(frame:=sender_snapshot held(memory u)).
pose proof Snapshot as(os & fs & O & Fs & Both & SepC).
destruct(record_groups_agree u hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B T Gr)as(-> & ->).
assert(SafeWord:owned_below frame hp).
{ intros a [Inside|[(q & len & Seg & Cell)|(q & len & In & Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer & base & len & R & Seg & _ & Bound)]];try lia.
pose proof(instance_span u hp peer base len (proj1(proj1 Gr peer R))Seg);lia.
- pose proof(instance_span u hp r q len Ready Seg);unfold contained_word in Cell;lia.
- pose proof(Fits q len In);unfold contained_word in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
assert(Bound:96<=w2n hp<=w2n heap_limit)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
assert(Geometry:forall a,cells frame a ->exists b len,catalog_protected_region segments records zones b len /\contained_word b len a).
{ intros a [[Bcell|[Tcell|(q & b' & len & R & Seg & Cw)]]|[(b' & len & Seg & Cw)|(b' & len & In & Cw)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b',len;exact(conj(SepC q R b' len Seg) Cw).
- exists b',len;exact(conj(SeparatedRanges b' len Seg) Cw).
- exists b',len;exact(conj(Guard b' len In) Cw). }
assert(EntryDir:framed_directory_entry u frame).
{ refine(directory_from_iterator_key u hp directory key segments (catalog_regions records zones) frame bs pl rows n bo arr tx log builder old fresh
(catalog_directory_resident u hp directory segments records zones Dir) A Bound K Fit Words B T Gr _ _ _).
- intros peer b' len In Sg;assert(R:List.In peer(old++fresh))by(apply in_or_app;right;exact In);exact(proj1(SepC peer R b' len Sg)).
- intros a Ac;destruct(Geometry a Ac)as(b' & len & Pr & C0);exact(proj1(catalog_protected_word segments records zones b' len a Pr C0)).
- intros a Ac;destruct(Geometry a Ac)as(b' & len & Pr & C0);exact(proj2(catalog_protected_word segments records zones b' len a Pr C0)). }
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here). }
split;[|split;[exact Gap|split]].
- intros q len a In Cell;rewrite Keep;[exact(Words0 q len a In Cell)|right;right;exists q,len;auto].
- intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(sparse_frame_row_lists u z bs tx hp stop _ old fresh xs ys ltac:(lia) TL (proj1 Grow) B T Gr Dom Byte (fun a Ow=>Keep a(or_introl Ow)) B' T' Gr')as(<- & <-).
exists r;split.
+ assert(KeyI:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];reflexivity. }
rewrite(run_keeps_key _ _ vector_index_closed (cmd,u) C KeyI _ _ Run);exact Name.
+ split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|exact SepX]]]]].
destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame u z hp stop _ _ _ (table_lanes r) _ Content (proj1 Grow) W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;left;exists base,len;auto.
- exists stop;split;[exact Ptr|split;[intros q len In;pose proof(Fits q len In);lia|]].
refine(proj1(catalog_snapshot_after_growth u z hp stop bs pl rows n bo arr tx log builder _ _ _ _ _ _ SnapX(directory_growth_refl hp _ _ _)
(proj1 Grow) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
+ split;[exact Dom|intros a Own;apply Keep;left;left;exact Own].
+ split;[exact Dom|intros a Own;apply Keep;left;right;left;exact Own].
+ intros xs ys X1 Y1 All peer base len a Inside Seg Own.
destruct(record_groups_agree u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;left;right;right;exists peer,base,len;auto.
Qed.
End Qz36cd.

Module Qz36ce.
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
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992 Qz15bf Qz143e Qz1438 Qz1437 Qz15c9 Qz154e Qz14f3 Qz14d5 Qz14be Qzd62 Qz2a0 Qz14f1 Qz1514 Qz1441 Qz13e7 Qz15be Qz14e8 Qz14e7 Qz14ef Qz1430 Qz1429 Qzde7 Qzd60 Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51 Qz149e Qz13e6 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3 Qz14a0 Qz63d Qz634 Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz14a4 Qz1517 Qz1518 Qz1519 Qzd5f Qz43b Qz5d5 Qz654 Qz151a Qz14a5 Qz150d Qz14f0 Qz66d Qzd75 Qzd82 Qz993 Qzd74 Qz14eb Qzdfa Qz994 Qz150f Qz1515 Qz14e3 Qz9ff Qza15 Qz60f Qzb33 Qzb34 Qzb1e Qz191 Qz5da Qz5fa Qz5f8 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz7f Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz22 Qz43a Qz9cc Qz6af Qz6b1 Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz437 Qz63 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e Qzced Qzcda Qzd54 Qzd57 Qz5c4 Qz66e Qz9fc Qzde6 Qz9e3 Qz9b7 Qzd18 Qz1544 Qz14f8 Qze63 Qz14fa Qz1543 Qz14e9 Qz149f Qz14fb Qz14fc Qz13e5 Qz153e Qz153f Qz1540 Qz1541 Qz13e2 Qz70 Qz151c Qz1542 Qz1545 Qz1546 Qz1547 Qz151e Qz14ee Qz151f Qzd19 Qzd0d Qz1444 Qzcfa Qz151b Qz14f2 Qz36cb Qz15c0 Qz15c7 Qz1f7e Qz1435 Qz36cc Qz36cd.
Open Scope N_scope.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* Folding a table of the transaction into the table of the block. *)
Theorem region_group_union {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf br tr dst src ret:
let builder:=BuilderKeyBuffer buf in let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
88<=w2n bs ->mapped initial ->reached Qz1d.entry_call initial union_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder owns Low88 M At (h & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin Tin Sizes D S Dst Src Run (Words0 & Gap & IX & hp & H' & Fits & (bx & by_ & BR & TR & GR & SX)).
unfold heap_ptr_at in H,H';rewrite H' in H;injection H as <-.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog).
set(extended:=fun b len=>owns b len \/(instance_segments index b len \/X b len)).
assert(WithIndex:instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|[IndexPart|InX]] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold segment_apart in Away|-*;tauto.
- exact(region_separates X r(SX r I)b len p bytes InX Part). }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|InX]];[exact(Bounds b len O)| |exact(Fits b len InX)].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }

destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique.
destruct(group_union_returns_with_origin initial s hp extended pre item(post++fresh)other
M At ltac:(congruence) ltac:(congruence) Peer ltac:(congruence) Unique ExtBounds t ret H' Al Limit WithIndex Run)
as(stop & arrays & Ptr & Align & Span & WideGroup & _ & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a (or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
pose proof(direct_union_global_frame s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(replaced_binding_list pre item (post++fresh) arrays)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
assert(B':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old').
{ refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(represents_block_row t tx)tx_rows fresh').
{ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
rewrite NewList in WideGroup.
assert(Group':instance_group t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready & Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes (or_introl O)R)). }
assert(ND:List.NoDup(map table_address(old'++fresh'))).
{ rewrite <-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':instance_ready t stop index).
{ destruct IndexReady as(Lo & Width & Wide & Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes index) _ Live (proj1 Span) Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a (or_introl(or_intror(or_introl Seg)))Cell). }
assert(IndexName':FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index))).
{ rewrite(run_keeps_key _ _ (proj1 union_preserves_builder_index)(union_body,s)Code (proj2 union_preserves_builder_index) _ _ Run).
exact IndexName. }
split;[|split;[exact Gap|split]].
- intros b len a In Cell;rewrite(Keep b len a(or_introl(or_intror(or_intror In)))Cell);exact(Words0 b len a In Cell).
- intros top xs ys Ht Bx Tx' Gx;unfold heap_ptr_at in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
destruct(record_groups_agree t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|exact IndexCatalog]]]]]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
+ exact(IndexApart b len p bytes (or_introl Prefix) Part).
+ exact(IndexApart b len p bytes (or_intror(or_introl TxPart)) Part).
+ pose proof(proj2(proj1 WideGroup r I)p bytes b len (or_intror(or_introl Part))R)as A.
unfold segment_apart in *;tauto.
- exists stop;split;[exact Ptr|split;[intros b len In;pose proof(Fits b len In);lia|]].
exists old',fresh';split;[exact B'|split;[exact T'|split;[exact Group'|]]].
intros r I;pose proof(proj2(proj1 WideGroup r I))as Away.
apply(apart_separates X r owns(w2n bs+80-88));[lia|left;unfold withdrawal_block_regions;auto 12| |];intros b len p bytes O R;
[exact(Away b len p bytes(or_introl O)R)|exact(Away b len p bytes(or_intror(or_intror O))R)].
Qed.
Theorem region_direct_union {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf off:
let builder:=BuilderKeyBuffer buf in
88<=w2n bs ->mapped initial ->reached Qz1d.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(union_field_call off,s)=(None,t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M At In G Run Beside.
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
apply(region_beside_same X m0 end_ t);[exact Exit|].
exact(region_group_union X m0 initial en end_ bs pl rows n bo arr tx log buf br tr _ _ val Low M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body
(region_beside_same X m0 s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.
End Qz36ce.

Module Qz36cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992 Qz149f Qz66d Qzd75 Qzd82 Qz993 Qzd74 Qz14eb Qzdfa Qz994 Qz143f Qz14f8 Qze63 Qz1440 Qz14fa Qz9b7 Qz60f Qz436 Qz9e3 Qz22 Qz9ff Qz437 Qz14a0 Qz14fb Qz14fc Qz13e5 Qz13e6 Qz1458 Qz1500 Qz148e Qz1503 Qz1501 Qz1504 Qz890 Qzaea Qz5f7 Qz5f5 Qz5f6 Qz9dc Qzb06 Qz51 Qz99a Qz146a Qz1540 Qz150b Qz14a5 Qzd62 Qz14be Qz14f3 Qz14e9 Qz14d5 Qz14f0 Qz148f Qz146b Qz1512 Qz1509 Qz65a Qz14ff Qz14fe Qz14fd Qz146d Qz1437 Qz1521 Qz153d Qz154d Qz154c Qzefa Qz9ec Qz14e3 Qz15bf Qz143e Qz1438 Qz15c9 Qz15c7 Qz2a0 Qz1543 Qz14e7 Qz153e Qz153f Qz14a4 Qz14a1 Qz1541 Qz13e2 Qz13e3 Qzde7 Qzd60 Qz1436 Qz1467 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz31c Qz78e Qzcef Qz2f4 Qz5f9 Qz1460 Qz149d Qz149e Qz13e7 Qz1499 Qz1227 Qzd6c Qz1457 Qz1441 Qz63d Qz634 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz1517 Qz1518 Qz1519 Qzd5f Qz43b Qz5d5 Qz654 Qz151a Qz150d Qz14e8 Qz1430 Qz1429 Qz14ef Qz14f1 Qz1514 Qz150f Qz1515 Qza15 Qzb33 Qzb34 Qzb1e Qz191 Qz5da Qz5fa Qz5f8 Qz630 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz7f Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz43a Qz9cc Qz6af Qz6b1 Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz63 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzced Qzcda Qzd54 Qzd57 Qz5c4 Qz66e Qz9fc Qzde6 Qzd18 Qz1544 Qz70 Qz151c Qz1542 Qz1545 Qz151e Qz14ee Qz151f Qzd19 Qzd0d Qz1444 Qzcfa Qz151b Qz14f2 Qz36cb Qz1548 Qz154e Qz1f7e Qz1546 Qz1547 Qz36cc Qz36cd Qz36ce.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* Reading the account before its entry is made: a mark, then the witness. *)
Theorem region_account_read(X:word 64->N->Prop) m0 input ctxt s0 k entry s t bs pl rows n bo arr tx log buf addr nib lower rv:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder D start Root At Nib Nlo Floor High G Addr Fit Query U P Run Cut Be.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cs.
assert(Low:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)];[exact(region_beside_same X m0 s t bs pl rows n bo arr tx log buf Fr Be)|].
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(block_mark_from_peer_for_rows en fin bs pl rows n bo arr tx log builder addr(n2w 88)[] val Me Ge ltac:(change(w2n(n2w 88:word 64))with 88;lia) ltac:(change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor;lia)
ltac:(intros off tab []) ltac:(intros off tab []) Arg Fit Q Mark)as(New & _).
pose proof(region_block_mark X m0 en fin bs pl rows n bo arr tx log buf addr val Low Me Ge Arg Fit Q Mark(region_beside_same X m0 s en bs pl rows n bo arr tx log buf Eq Be))as Bf.
assert(Gb:active_block_transaction_tables before bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
apply(region_beside_same X m0 last t bs pl rows n bo arr tx log buf Exit).
exact(region_witness X m0 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf nib rv D Full Nb Nlo U P Gb Floor High Read Time
(region_beside_same X m0 fin before bs pl rows n bo arr tx log buf Back Bf)).
Qed.
Theorem region_index_start(X:word 64->N->Prop) m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf (cell:word 64) pins (nib:word 64) lower b x u z val hp directory segments records zones floor:
(forall b len,X b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->region_beside X m0 u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
region_beside X m0 z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High Be D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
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
assert(M0:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Full)as AtU.
assert(CutU:lower<=clock z).
{ pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia. }
assert(LowBs:w2n sponge_frontier<=w2n(w_bs w))by lia.
assert(Low88:88<=w2n(w_bs w))by(change(w2n sponge_frontier)with 2701132496 in LowBs;lia).
refine(proj1(initialized_catalog_index_transfer_invariant input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins lower val
hp directory segments records zones floor (fun x=>region_beside X m0 x (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf)
D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi (withdrawal_pinned_transaction_rows pins Off) G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ Be _ _ _)).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
- exact CutU.
- intros p x1 y1 Piece Mx Kb Gx Do Ix.
exact(region_key_piece X m0 x1 y1 p buf (w_bs w)pl rows n bo arr(w_ts w)(w_log w)Piece Mx Kb ltac:(lia) Hi Gx Do Ix).
- intros x1 y1 addr rv AtX Gx Addr Fit Q Do Ix.
refine(region_account_read X m0 input ctxt s0 k u x1 y1 (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf addr nib lower rv D AtU AtX Ni ltac:(lia) LowBs High Gx Addr Fit Q U P Do _ Ix).
pose proof(reached_return_time _ _ _ _ AtX)as T;rewrite Run,Do in T;cbn[snd]in T;lia.
- intros x1 y1 rv AtX Kb Gx _ Do Ix.
refine(region_index_alloc X m0 start x1 y1 (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf rv M0 (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ AtU AtX) _ ltac:(lia) Hi Align Kb Gx Do Ix).
change(w2n sponge_frontier)with 2701132496 in LowBs;unfold sourceBase;lia.
Qed.
End Qz36cf.

Module Qz36d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzddb Qzd75 Qzd74 Qzc2d Qz3 Qz1 Qz17 Qz1d Qz162 Qz4b Qzd60 Qz9fd Qz67b Qz39b Qz6b0.
Open Scope N_scope.
Import Qz1439 Qz143c Qzd73 Qz889 Qzdb Qz183 Qz46.
Import Qz143d Qzdd9 Qzd5c Qzd57.

(* A region X the withdrawals must not touch: the three tables they write stay
   apart from it, it misses the journal, and its words still read as in m0. *)
Definition kept_regions w bo arr (X:word 64->N->Prop) b n:=withdrawal_owned w bo arr b n \/X b n.
Definition kept_withdrawal {F}(X:word 64->N->Prop)(m0:word 64->word_lab 64)(s:state 64 F) w bo arr:=
(forall b n,X b n ->segment_apart (w_log w) journal_bytes b n) /\
(forall b n cell,X b n ->contained_word b n cell ->memory s cell=m0 cell) /\
exists hp a d e,heap_ptr_at s hp /\(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
instance_group s hp(kept_regions w bo arr X)(withdrawal_table_list w a d e).

Theorem withdrawal_set_kept {F} X m0 (s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->kept_withdrawal X m0 s w bo arr ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->kept_withdrawal X m0 t w bo arr.
Proof.
intros M State (Away & Same & hp & a & d & e & H & Fit & Group) Select L Bound T K V Run.
pose proof(withdrawal_set_bounds s bo arr idx w hp State H)as Size.
destruct(withdrawal_set_frames_owned s t bo arr idx w dest key val ret hp a d e (kept_regions w bo arr X) M State H Group
ltac:(intros;left;assumption) ltac:(intros b n [Old|New];[exact(Size _ _ Old)|exact(Fit _ _ New)]) Select L Bound T K V Run)
as(next & a' & d' & e' & N & Al & Span & G & Fm).
split;[exact Away|split].
- intros b n cell R C;rewrite(Fm b n cell(or_intror R)C);exact(Same b n cell R C).
- exists next,a',d',e';split;[exact N|split;[|exact G]].
intros b n R;destruct(Fit b n R)as(Lo & Len & Top);split;[exact Lo|split;[exact Len|lia]].
Qed.

Theorem journal_kept {F} X m0 (s t:state 64 F)w bo arr hp next:
kept_withdrawal X m0 s w bo arr ->
heap_ptr_at s hp ->heap_ptr_at t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
journal_older_frame s t hp(w_log w) ->kept_withdrawal X m0 t w bo arr.
Proof.
intros (Away & Same & h & a & d & e & Ph & Fit & Group) Hp Next Grow D B Frame.
unfold heap_ptr_at in Ph;rewrite Hp in Ph;injection Ph as <-.
split;[exact Away|split].
- intros b n cell R C;rewrite<-(Same b n cell R C);destruct(Fit b n R)as(_ & _ & Top);destruct C as(L & H).
apply Frame;[lia|intros(J1 & J2);destruct(Away b n R)as[Before|After];lia].
- exists next,a,d,e;split;[exact Next|split].
+ intros b n R;destruct(Fit b n R)as(Lo & Len & Top);split;[exact Lo|split;[exact Len|lia]].
+ eapply(group_older_frame s t hp next _ _ Group Grow D B);intros x Bound Out;apply(Frame x Bound).
apply(Out(w_log w)journal_bytes);left;unfold withdrawal_owned,withdrawal_regions,journal_output_regions;auto 8.
Qed.
End Qz36d0.

Module Qz36d1.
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
Import HostMemory.
Import Qz173a Qzd46 Qz173b Qzd22 Qz1c7 Qz1a2 Qz93e Qz2ff Qz31c Qz9ff Qza01 Qzd24 Qz40a Qz14f3 Qz14be Qz14ef Qz50 Qzd02 Qz684 Qz9b4 Qz431 Qzce6 Qzce5 Qzce4.
Import Qz184e Qz1822 Qzd66 Qz1433 Qz1443 Qz39b.
Import Qz12f1 Qz20dc Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz19a7 Qzd20 Qz14f5 Qz17 Qz19d Qz996 Qz7e Qz32a2 Qz5 Qz9b5 Qzcff Qz8c.
Import Qzd75 Qzd74 Qzc2d Qz9fd Qz67b Qzd60 Qz1444 Qzd6a Qzd64 Qzd63 Qz889 Qz6b5 Qzc30 Qz183 Qzdd9 Qzd57 Qzd5c Qzdb Qz46 Qz29d Qzd62 Qz1d Qz1a3.
Import Qz12f9 Qzc31 Qz1f40 Qz1f3c Qz1cba Qz32a3 Qz184f Qz9f7 Qz162 Qz60f Qz6b0 Qzd01 Qz6af.
Import Qz36d0.
Open Scope N_scope.

(* What the credit loop must leave alone: the words from the witness cache to
   the block record, that record, the cached tables and the six block tables a
   withdrawal never writes. *)
Definition cache_region (world bs:word 64) item (rows:list table_instance) b n:=
(b=world /\n=w2n bs-w2n world) \/(b=bs /\n=80) \/instance_segments item b n \/
exists r,List.In r rows /\instance_segments r b n.

Definition cache_at (start s:state 64 HostMemory.HostMemory)(bs arr top:word 64) hp world item:=
heap_ptr_at s hp /\witness_cache_after_workspaces start world /\witness_storage_cache s hp world item /\
cache_placed s world bs /\
(forall b n,instance_segments item b n ->w2n b+n<=w2n top) /\
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/(w2n arr+128<=w2n b /\
represented_rows s bs (fun old=>forall r,List.In r old ->forall c k,instance_segments r c k ->segment_apart b len c k)).

Definition withdrawal_block_split {F}(s:state 64 F)bs pl rows n bo arr ts log builder six index:=
exists hp fresh,heap_ptr_at s hp /\
List.Forall2(represents_block_row s bs)block_rows six /\represents_block_row s bs account_index_table index /\
List.Forall2(represents_block_row s ts)tx_rows fresh /\List.NoDup(map table_address((six++[index])++fresh)) /\
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder ts)ts)((six++[index])++fresh).

Lemma split_block_tables {F}(s:state 64 F)bs pl rows n bo arr ts log builder:
active_block_transaction_tables s bs pl rows n bo arr ts log builder ->
exists six index,withdrawal_block_split s bs pl rows n bo arr ts log builder six index.
Proof.
intros(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & Old & Fresh & Dup & Group & _).
destruct(List.Forall2_app_inv_l _ _ Old)as(six & last & Six & Last & ->).
inversion Last as[|x index y rest Ix Nil];subst;inversion Nil;subst.
exists six,index,hp,fresh;exact(conj H(conj Six(conj Ix(conj Fresh(conj Dup Group))))).
Qed.

Lemma address_apart (xs:list table_instance) r q:List.NoDup(map table_address xs) ->
forall ys zs,xs=ys++zs ->List.In r ys ->List.In q zs ->table_address r<>table_address q.
Proof.
intros Dup ys zs -> R Q Eq;rewrite map_app in Dup;revert Dup R;induction ys as[|y ys IH];cbn[map List.app List.In];[tauto|].
intros Dup;inversion Dup as[|? ? Out Rest];subst;intros[->|R];[|exact(IH Rest R)].
apply Out;apply in_or_app;right;rewrite Eq;exact(List.in_map table_address zs q Q).
Qed.

Lemma cache_region_kept (start s:state 64 HostMemory.HostMemory)bo arr idx w pl rows n builder hp world item six index:
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n(w_log w) ->sourceBase<=w2n world ->
withdrawal_block_split s (w_bs w) pl rows n bo arr (w_ts w)(w_log w) builder six index ->
cache_at start s (w_bs w) arr (w_ts w) hp world item ->
kept_withdrawal(cache_region world (w_bs w) item six)(memory s) s w bo arr.
Proof.
intros St LogBs Base (h & fresh & H & Six & Ix & Fresh & Dup & Group)(Hp & Work & Cache & Place & Top & Gap).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof St as(h & a & d & e & H & _ & _ & _ & _ & _ & _ & _ & Low & Key & Past & Out & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _ & Bslot & Rd & Wr & _ & _ & Sep & Gr).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & _ & tab & _ & _ & _ & _ & Eq & Edge & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(WB:w2n world+40<=w2n(w_bs w))by lia.
assert(SixSpan:forall r b len,List.In r six ->instance_segments r b len ->w2n b+len<=w2n hp /\88<=w2n b /\24<=len).
{ intros r b len In Seg;pose proof(proj1(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In)))as Rr.
destruct Rr as(Lo & _ & Wide & Contents);destruct(table_contents_segments _ _ _ _ _ _ Contents Lo Wide b len Seg)as(L & Z & R).
unfold sourceBase in Lo;lia. }
split;[|split].
- intros b len [(-> & ->)|[(-> & ->)|[Seg|(r & In & Seg)]]];unfold segment_apart.
+ right;lia.
+ destruct(Sep (w_log w) journal_bytes ltac:(unfold journal_output_regions;auto 8));unfold segment_apart in *;lia.
+ destruct(Gap b len Seg)as[Early|(Late & _)];[right;lia|left;lia].
+ refine(proj2(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In))(w_log w)journal_bytes b len _ Seg).
left;unfold withdrawal_block_regions,journal_output_regions;auto 12.
- intros b len cell _ _;reflexivity.
- exists hp,a,d,e;split;[exact Hp|split].
+ intros b len [(-> & ->)|[(-> & ->)|[Seg|(r & In & Seg)]]].
* unfold sourceBase in Base;lia.
* unfold sourceBase in Base;lia.
* destruct Ready as(Lo & _ & Wide & Contents);destruct(table_contents_segments _ _ _ _ _ _ Contents Lo Wide b len Seg)as(L & Z & R);unfold sourceBase in Lo;lia.
* destruct(SixSpan r b len In Seg);lia.
+ split;[|exact(proj2 Gr)].
intros q Q;split;[exact(proj1(proj1 Gr q Q))|].
intros b len c k [Old|New] SegQ;[exact(proj2(proj1 Gr q Q)b len c k Old SegQ)|].
pose proof(instance_span s hp q c k(proj1(proj1 Gr q Q))SegQ)as(Lq & Rq).
assert(Index:index=address_table(w_bt w)a).
{ assert(E:[index]=[address_table(w_bt w)a]);[|injection E as E;exact E].
eapply(bound_instance_list_unique s hp hp (w_bs w)[account_index_table]);
[constructor;[exact Ix|constructor]|constructor;[split;[exact Bslot|split;reflexivity]|constructor]| |].
- intros r [<-|[]];exact(proj1(proj1 Group index ltac:(apply in_or_app;left;apply in_or_app;right;left;reflexivity))).
- intros r [<-|[]];exact(proj1(proj1 Gr _ ltac:(left;reflexivity))). }
assert(QLow:w2n(w_bs w)+80<=w2n(table_address q))by(destruct Q as[<-|[<-|[<-|[]]]];cbn[table_address address_table];lia).
destruct New as[(-> & ->)|[(-> & ->)|[Seg|(r & In & Seg)]]].
* left;lia.
* left;lia.
* destruct(Gap b len Seg)as[Early|(Late & Rows)];[left;lia|].
destruct Q as[<-|Q];[|left;specialize(Top b len Seg);destruct Q as[<-|[<-|[]]];cbn[table_address address_table]in Lq;lia].
rewrite <-Index in SegQ.
refine(Rows hp(six++[index])_ _ index ltac:(apply in_or_app;right;left;reflexivity)c k SegQ).
{ apply List.Forall2_app;[exact Six|constructor;[exact Ix|constructor]]. }
{ intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;left;exact Z))). }
* destruct Q as[<-|Q].
{ rewrite <-Index in SegQ.
refine(proj2 Group index r ltac:(apply in_or_app;left;apply in_or_app;right;left;reflexivity)ltac:(apply in_or_app;left;apply in_or_app;left;exact In)_ b len c k Seg SegQ).
intro E;symmetry in E;revert E;apply(address_apart _ r index Dup six([index]++fresh)ltac:(now rewrite<-app_assoc)In);left;reflexivity. }
assert(Which:exists z,List.In z fresh /\table_address z=table_address q /\z=q).
{ assert(Two:List.Forall2(represents_block_row s (w_ts w))(List.firstn 2 tx_rows)[address_table(w_rd w)d;address_table(w_wr w)e]).
{ constructor;[split;[exact Rd|split;reflexivity]|constructor;[split;[exact Wr|split;reflexivity]|constructor]]. }
rewrite<-(List.firstn_skipn 2 tx_rows)in Fresh.
destruct(List.Forall2_app_inv_l _ _ Fresh)as(two & more & Fr2 & _ & ->).
assert(E:two=[address_table(w_rd w)d;address_table(w_wr w)e]).
{ refine(bound_instance_list_unique s hp hp (w_ts w)_ _ _ Fr2 Two _ _).
- intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;right;apply in_or_app;left;exact Z))).
- intros z Z;exact(proj1(proj1 Gr z ltac:(right;exact Z))). }
subst two;exists q;split;[apply in_or_app;left;exact Q|split;reflexivity]. }
destruct Which as(z & Z & _ & ->).
refine(proj2 Group q r ltac:(apply in_or_app;right;exact Z)ltac:(apply in_or_app;left;apply in_or_app;left;exact In)_ b len c k Seg SegQ).
intro E;symmetry in E;revert E;exact(address_apart _ r q Dup(six++[index])fresh eq_refl ltac:(apply in_or_app;left;exact In)Z).
Qed.

(* The region being unchanged, the cache is still there and still apart from
   the block tables, including the account index the withdrawals grew. *)
Lemma cache_after_kept (start s t:state 64 HostMemory.HostMemory)bo arr idx w pl rows n builder hp top world item six index:
withdrawal_tables t bo arr idx w ->sourceBase<=w2n world ->
withdrawal_block_split s (w_bs w) pl rows n bo arr (w_ts w)(w_log w) builder six index ->
cache_at start s (w_bs w) arr (w_ts w) hp world item ->
kept_withdrawal(cache_region world (w_bs w) item six)(memory s) t w bo arr ->
heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
entry_cache start t (w_bs w) arr.
Proof.
intros Tt Base (h & fresh & H & Six & Ix & Fresh & Dup & Group)(Hp & Work & Cache & Place & Top & Gap)(_ & Same & h' & a & d & e & Ht & Fit & Gt) Ptr Grow Dom Byte Name.
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
unfold heap_ptr_at in Ht;rewrite Ptr in Ht;injection Ht as <-.
pose proof Tt as(h & at_ & dt & et & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & _ & _ & _ & _ & _ & _ & Bslot & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Edge & _).
pose proof Slot as Slot0;unfold gas_cell in Slot0;rewrite Eq in Slot0;injection Slot0 as Et.
assert(WB:w2n world+40<=w2n(w_bs w))by(rewrite Et in Edge;lia).
pose proof(w2n_lt(w_bs w))as BsMax.
assert(Sixt:forall r b len x,List.In r six ->instance_segments r b len ->contained_word b len x ->memory t x=memory s x).
{ intros r b len x In Seg C;apply(Same b len x);[right;right;right;exists r;exact(conj In Seg)|exact C]. }
assert(HeadT:forall off,off+8<=80 ->gas_cell t(w_bs w)off=gas_cell s(w_bs w)off).
{ intros off B;unfold gas_cell;apply(Same(w_bs w)80);[right;left;split;reflexivity|].
destruct(Fit(w_bs w)80 ltac:(right;left;split;reflexivity))as(_ & _ & R).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia. }
exists top,world,item;split;[exact Ptr|split;[exact Work|split;[|split]]].
- refine(cache_regions_frame s t hp top world item Cache Grow Name Dom Byte _).
intros b len x [(-> & ->)|Seg] C.
+ apply(Same world(w2n(w_bs w)-w2n world));[left;split;reflexivity|unfold contained_word in *;lia].
+ apply(Same b len);[right;right;left;exact Seg|exact C].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t world(w_bs w)lo hi tab Forest Eq ltac:(rewrite Et;lia)_).
intros x L R;apply(Same world(w2n(w_bs w)-w2n world));[left;split;reflexivity|unfold contained_word;lia].
- intros b len Seg;destruct(Gap b len Seg)as[Early|(Late & Rows)];[left;exact Early|right;split;[exact Late|]].
assert(SixRep:List.Forall2(represents_block_row t(w_bs w))block_rows six).
{ assert(Offs:forall row,List.In row block_rows ->record_offset row+8<=80).
{ intros row In;cbn[block_rows List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];try lia;contradiction. }
clear -Six HeadT Dom Offs;revert Offs;induction Six as[|row r rs xs R Rest IH];intro Offs;constructor.
- destruct R as((D & W) & By & St);split;[split;[rewrite Dom;exact D|rewrite HeadT by(apply Offs;left;reflexivity);exact W]|exact(conj By St)].
- apply IH;intros q Q;apply Offs;right;exact Q. }
assert(SixReady:instance_group t top(fun _ _=>False)six).
{ refine(group_data_frame s t hp top _ six _ Grow Dom Byte _).
- split;[intros r In;split;[exact(proj1(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In)))|intros ? ? ? ? []]|].
intros r q R Q;apply(proj2 Group);apply in_or_app;left;apply in_or_app;left;assumption.
- intros r c k x In SegR C;exact(Sixt r c k x In SegR C). }
intros top' items Rep ItemsReady.
assert(E:items=six++[address_table(w_bt w)a]).
{ refine(bound_instance_list_unique t top' top (w_bs w)_ items _ Rep _ ItemsReady _).
- apply List.Forall2_app;[exact SixRep|constructor;[split;[exact Bslot|split;reflexivity]|constructor]].
- intros r R;apply in_app_or in R as[R|[<-|[]]];[exact(proj1(proj1 SixReady r R))|exact(proj1(proj1 Gt _ ltac:(left;reflexivity)))]. }
subst items;intros r R c k SegR;apply in_app_or in R as[R|[<-|[]]].
+ refine(Rows hp(six++[index])_ _ r ltac:(apply in_or_app;left;exact R)c k SegR).
* apply List.Forall2_app;[exact Six|constructor;[exact Ix|constructor]].
* intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;left;exact Z))).
+ refine(proj2(proj1 Gt _ ltac:(left;reflexivity))b len c k _ SegR).
right;right;right;left;exact Seg.
Qed.
End Qz36d1.

Module Qz36d2.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzd95 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz25a Qz195.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd62 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz3e Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz996 Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9 Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387 Qz249.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz400 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz3a6 Qz62f Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14f6.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.
Import Qzcf4 Qzd02.
Import Qzd20 Qzd21.
Import Qz173a Qz93e.
Import Qz12f1.
Import Qz2c6b Qzd22 Qz173b Qz173c.

Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).

(* After the history call: fresh-tx, ancestor and the two declarations keep the catalog up to the transaction loop. *)



(* Transaction loop, balance index, withdrawals: the catalog reaches the request call site. *)



(* Entering process_general_purpose_requests keeps the catalog (only locals and clock change). *)



Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

(* A system call reached after the history call returns: the catalog at the history body's return reaches sys,
   given transaction/withdrawal preservation and preservation inside process_general_purpose_requests. *)



(* Every system call after the beacon call: catalog at sys from the beacon body's return,
   with explicit history-body, transaction, withdrawal and request-body obligations. *)



(* The request-body obligation splits at process_checked_system_transaction, the only route to a system body. *)
End Qz36d2.

Module Qz36d3.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzd95 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz25a Qz195.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd62 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz3e Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz996 Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9 Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387 Qz249.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz400 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz3a6 Qz62f Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14f6.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.
Import Qzcf4 Qzd02.
Import Qzd20 Qzd21.
Import Qz173a Qzd22 Qz93e.
Import Qz173b Qz12f1.
Import Qz2c6b Qz173c.

Import Qz1596 Qz1113.
Import Qz112e Qz1306 Qz12ec Qzea6.
Import Qz14f2 Qz151c Qz14e3.
Import Qz649.
Import Qz972 Qz5c9 Qz5cd Qz5c7.
Import Qz163.
Import Qz994.


Import Qz9ef Qz9f0.
Import Qz9f1.
Import Qz9f3 Qz9f5.
Import Qzcf3.
Import Qzd55 Qzd5a.
Import Qzd6f Qzd71.
Import Qzd72 Qzd73.
Import Qzd74.
Import Qzdd9.
Import Qzdda Qzddb Qzddf.
Import Qzde0 Qzde1 Qzde2.
Import Qzde3.
Import Qzde4 Qzd70 Qz464.
Import Qz143d Qz1f63 Qz1f62.
Import Qz1f64.
Import Qz1f66 Qz1555.
Import Qz1f69.
Import Qz1f6d Qz1f6b Qz1f6a.
Import Qz109a Qzddd.
Import Qz109b Qz1f73.
Import Qz1f74 Qz1f75 Qz147a Qz3d Qz7f9 Qz465.
Import Qz1f6e Qz1f7b Qz1f76.
Import Qz149f.
Import Qzde5 Qzcfa.
Import Qzd52.
Import Qz146e Qz146f.
Import Qz1470 Qz1471 Qzae9.
Import Qzddc Qza18 Qz15f Qz17e Qz93 Qz14f.
Import Qz1472.
Import Qz1475.
Import Qz1476 Qz1477 Qz1478.
Import Qz1479.
Import Qz147b.
Import Qz147c.
Import Qz147d.
Import Qz148e Qz1f77.
Import Qz1f78.
Import Qz1504 Qz13e5.

Import Qz1564 Qz1f7c Qz143f Qzd49.


Import Qz10b9 Qz1739.
Import Qz36d2 Qz1598 Qz1597.
Import Qz16f9.
Import Qzea4 Qz891.
Import Qz1f7d Qzea5 Qzaea.
Open Scope N_scope.
Local Opaque guest_table guestAst.

Example tail_keeps_nibble:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true /\
keeps_key nibble_key after_mpt_calls withdrawal_stmt=true.
Proof. vm_compute;split;reflexivity. Qed.

(* The nibble buffer at a reached withdrawal call is the startup one. *)



(* NIBPL of withdrawal_call_catalog_early / request_system_catalog_early from the startup nibble order
   (the body of ValidationNibbleBeforePayload.input_nibble_order start pl). *)
End Qz36d3.

Module Qz36d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qz2f5.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz22.
Local Opaque guestAst guest_table.
Import Qz143d.
Import Qz29d Qz36d0.
(* The region starts above the sponge area and the nibble buffer. *)
Definition kept_floor {F}(start:state 64 F)(X:word 64->N->Prop):=
forall out p en nib b n,reached Qz1d.entry_call start output_init out ->reached output_init out p en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->X b n ->w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b.
Theorem withdrawal_witness_kept X m0 input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->kept_withdrawal X m0 en w bo arr ->
(forall b n,X b n ->w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->kept_withdrawal X m0 last w bo arr.
Proof.
intros D start At St (Away & Same & h & aa & dd & ee & P0 & FitX & Group) Above Order Nib Nlo U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D);pose proof(path_code _ _ Code _ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Old:forall x,w2n sponge_frontier<=w2n x ->w2n nib+64<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L N H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
unfold heap_ptr_at in P0;rewrite Hp in P0;injection P0 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact Away|split].
- intros b n x R [Lo Hx];destruct(Above b n R)as(A1 & A2);destruct(FitX b n R)as(_ & _ & Top).
rewrite(Old x)by lia;exact(Same b n x R(conj Lo Hx)).
- exists next,aa,dd,ee;split;[exact H|split].
+ intros b n R;destruct(FitX b n R)as(L & Z & Top);split;[exact L|split;[exact Z|lia]].
+ apply(group_data_frame en last hp next _ _ Group (proj1 Span) Dom Byte).
intros row b n x In Seg [Lo Hx];destruct(instance_span en hp row b n (proj1(proj1 Group row In))Seg)as(L & R).
apply Old;[| |lia];destruct In as[<-|[<-|[<-|[]]]];cbn[table_address address_table]in L;lia.
Qed.
End Qz36d4.

Module Qz36d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qz143d Qz1f62 Qzde3 Qzde2 Qz8c.
Import Qz36d0.
Theorem withdrawal_jset_kept {F} X m0 (s t:state 64 F)bo arr idx w dest key val ret :
mapped s ->withdrawal_tables s bo arr idx w ->kept_withdrawal X m0 s w bo arr ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->kept_withdrawal X m0 t w bo arr.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(journal_kept X m0 s en w bo arr hp next Passive H Hn (proj1 Span) D B Write)as Entry.
pose proof(withdrawal_set_kept X m0 en fin bo arr idx w dest key val rv (path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(kept_withdrawal X m0 (state_frame t) w bo arr);rewrite Frame;exact Out.
Qed.
Lemma withdraw_write_kept {F} X m0 (s t:state 64 F)bo arr idx w f key v addr val :
mapped s ->withdrawal_tables s bo arr idx w ->kept_withdrawal X m0 s w bo arr ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
kept_withdrawal X m0 t w bo arr.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:kept_withdrawal X m0 en w bo arr)by(exact Pass).
change(kept_withdrawal X m0 z w bo arr);destruct f;
first[exact(withdrawal_set_kept X m0 en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_kept X m0 en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz36d5.

Module Qz36d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qz143d Qz1f63 Qz1f62.
Import Qz1f64.
Import Qz1f66 Qz1555 Qzd6a.
Import Qz1f69 Qzd62.
Import Qz36d0 Qz36d5.
Section PassiveCommit.
Context (X:word 64->N->Prop)(m0:word 64->word_lab 64).
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=
withdrawal_tables s bo arr idx w /\kept_withdrawal X m0 s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:state_frame t=state_frame s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros E S;change(withdrawal_complete_tables_layout(state_frame t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@data_stable F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B (St & Pass);split;[exact(withdrawal_tables_same bo arr idx w s t Mem G D B St)|].
destruct St as(hp & a & d & e & H & Rest);assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
exact(journal_kept X m0 s t w bo arr hp hp Pass H Ht (N.le_refl _) D B (fun x _ _=>f_equal (fun m=>m x) Mem)).
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M (W & P) L H K V Run;split;[exact(withdraw_write_return s t bo arr idx w f key v addr val M W L H K V Run)|exact(withdraw_write_kept X m0 s t bo arr idx w f key v addr val M W P L H K V Run)].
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
End Qz36d6.

Module Qz36d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzae9 Qz510.
Import Qz143d Qz1f62.
Import Qz36d0.
Theorem withdrawal_empty_kept {F} X m0 (start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->kept_withdrawal X m0 s w bo arr ->evaluate(empty_sender_call,s)=(None,t) ->kept_withdrawal X m0 t w bo arr.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(journal_kept X m0 s t w bo arr hp next Pass Hp Pt Size Dom Byte).
intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz36d7.

Module Qz36d8.
Import Qz1544 Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz36d6 Qz1f70.
Import Qz1f64.
Import Qze63.
Import Qz36d0.
Import Qz36d4 Qz36d7.
Section Lift.
Context (X:word 64->N->Prop)(m0:word 64->word_lab 64).
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout X m0) s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply((complete_tables_at_frame_layout X m0) u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact((write_complete_return_layout X m0) s u bo arr idx w BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->(withdrawal_complete_tables_layout X m0) s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout X m0) en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout X m0) last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof((write_complete_return_layout X m0) s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact((complete_tables_at_frame_layout X m0) u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout X m0) m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm ((complete_tables_at_frame_layout X m0) u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact((complete_tables_at_frame_layout X m0) z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me ((complete_tables_at_frame_layout X m0) z en _ _ _ _ Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout X m0) last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout X m0) f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in kept_floor start X ->
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros D start XF Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof (proj1 W) as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
split;[exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)(proj1 W) Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n sponge_frontier<=w2n(w_bs w))by(destruct (proj1 W) as(h & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Floor & _);exact Floor).
exact(withdrawal_witness_kept X m0 input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W) (fun b n=>XF out _ en nib b n Out Visit Nib) Order Nib Above U P End ltac:(lia)).
Qed.
End Lift.
End Qz36d8.

Module Qz36d9.
Import Qz1f6f Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz36d8 Qz1471 Qzae9 Qzc2c.
Import Qz1f72 Qz36d6.
Import Qz1f64.
Import Qz1556.
Import Qz36d0.
Import Qz36d4 Qz36d7.
Section Complete.
Context (X:word 64->N->Prop)(m0:word 64->word_lab 64).
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in kept_floor start X ->
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros D start XF Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:(withdrawal_complete_tables_layout X m0) z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout X m0) input ctxt s0 k out en z bo arr idx w addr lower v D XF Out Here ((complete_tables_at_frame_layout X m0) s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout X m0) z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply((complete_tables_at_frame_layout X m0) mid t _ _ _ _(eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B) Call)|].
exact(withdrawal_empty_kept X m0 start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B) Call).
Qed.
End Complete.
End Qz36d9.

Module Qz36da.
Import Qz1f68 Qzd62 Qz13e7.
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
Import Qz109a Qz464 Qz2a0 Qz3 Qzddd Qz1 Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz109b Qz36d9 Qz36d6 Qz1f64 Qz1f62 Qz1555 Qzdda Qzd75 Qzd74 Qz60f Qz1d Qz19d Qz29d Qz22 Qz8c Qzde2 Qzdb Qz46 Qz7f Qzdd9 Qzde4 Qzde3 Qz4d Qza12.
Import Qz36d0.
Import Qz36d4 Qz36d7.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Section Complete.
Context (X:word 64->N->Prop)(m0:word 64->word_lab 64).
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_complete_tables_layout X m0 s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp(w_log w) ->
withdrawal_complete_tables_layout X m0 t bo arr idx w.
Proof.
intros (St & Pass) H N A Span Gl D B W;split;[exact(tables_across_journal_frame s t bo arr idx w hp next St H N A Span Gl D B W)|exact(journal_kept X m0 s t w bo arr hp next Pass H N (proj1 Span) D B W)].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in kept_floor start X ->
reached Qz1d.entry_call start output_init out ->reached output_init out credit_body s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros D start XF Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

assert(Zs:(withdrawal_complete_tables_layout X m0) z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout X m0) input ctxt s0 k out _ z bo arr idx w addr lower ret D XF Out Enter ((complete_tables_at_frame_layout X m0) s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout X m0) z b _ _ _ _ eq_refl Zs)as State.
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
assert(Sm:(withdrawal_complete_tables_layout X m0) mid bo arr idx w).
{ destruct Fm as(G & Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout X m0) f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout X m0) en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout X m0) mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End Qz36da.

Module Qz36db.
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
Import Qz109a Qz464 Qz2a0 Qz3 Qzddd Qz1 Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz109b Qz36d9 Qz36d6 Qz1f64 Qz1f62 Qz1555 Qzdda Qzd75 Qzd74 Qz60f Qz1d Qz19d Qz29d Qz22 Qz8c Qzde2 Qzdb Qz46 Qz7f Qzdd9 Qzde4 Qzde3 Qz4d Qza12.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz36da Qz1f75 Qz147a Qz3d Qz359 Qz1b Qz31 Qz191 Qz7f9 Qz465.
Import Qz1a3.
Import Qz36d0.
Import Qz36d4 Qz36d7.
Local Lemma credit_call_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Context (X:word 64->N->Prop)(m0:word 64->word_lab 64).
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in kept_floor start X ->
reached Qz1d.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros D start XF Out Site State Order Lo Size Active Row U P Run Time.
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
change((withdrawal_complete_tables_layout X m0) z bo arr idx w);exact((output_withdrawal_credit_complete_layout X m0) input ctxt s0 k out en z bo arr idx w addr lower v D XF Out Path((complete_tables_at_frame_layout X m0) s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w:
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof(proj1 S)as(hp & a & d & e & H & Al & Hi & _).
apply((complete_tables_across_journal_layout X m0) s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in kept_floor start X ->
reached Qz1d.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros D start XF Out Site W Order Lo Span Live Rows Iw U P Run Time.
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
assert(We:(withdrawal_complete_tables_layout X m0) en bo arr idx w)by(exact((complete_tables_same_layout X m0) bo arr idx w b en Mem G Dom Byte ((complete_tables_at_frame_layout X m0) s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D XF Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout X m0) last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout X m0) after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in kept_floor start X ->
reached Qz1d.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout X m0) t bo arr idx w.
Proof.
intros D start XF Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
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
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower D XF Out Here ((complete_tables_at_frame_layout X m0) s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time).
Qed.
End CompleteRows.
End Qz36db.

Module Qz36dc.
Import Qz159.
Import Qz9ec.
Import Qz60f Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1 Qz6b7.
Import Parameters.
Import Qz99a Qz99b Qz1d Qz8c Qz17 Qz7.
Import Qz1a3 Qz46b Qz9b4.
Import SourceSemantics.
Import Qz2ff Qz22.
Import lemmas.
Import Qz437 Qzdb Qz436.
Import Qz2a0.
Import Qzd24.
Import Qzd5c.
Import Qzced.
Import alignment.
Import Qza12.
Import extra.
Import option.
Import Qz14f7 Qzd62.
Import Qz156d.
Import asm.
Import list.
Import alist.
Import Qz9e3 Qzaea.
Import ffi.


Import Qz17d5.
Import Qzd59.
Import Qz14a5.

Import Qz151c.

Import Qzde4.
Import Qz1f6a.
Import Qz465.
Import Qz1f6e.
Import Qz147c.
Import Qz147d.
Import Qz148e.
Import Qz1f78.
Import Qz1504 Qz13e5.
Import Qz1564 Qz1f7c.
Import Qz10b9 Qz1739.
Import Qz1597.
Import Qz16f9.

Import Qz1f7d.


Import Qz1f7f Qz18b9 Qz1503 Qz1501 Qz1f76 Qz143f.
Import Qz1f80 Qz1f77 Qzaea Qz1599 Qz1f81.
Import Qz173a Qzd46 Qz173b Qzd22 Qz1c7 Qz1a2 Qz93e Qz2ff Qz31c Qz9ff Qza01 Qzd24 Qz14f3 Qz14be Qz14ef Qz50 Qzd02 Qz684 Qz9b4 Qz431 Qzce6 Qzce5 Qzce4.
Import Qz184e Qz1822 Qzd66 Qz1433 Qz1443 Qz39b.
Import Qz12f1 Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qzd20 Qz17 Qz19d Qz996 Qz7e Qz5 Qz9b5 Qzcff Qz8c.
Import Qzd75 Qzd74 Qz9fd Qz67b Qzd60 Qz1444 Qzd6a Qz889 Qz6b5 Qzc30 Qz183 Qzdd9 Qzd57 Qzd5c Qzdb Qz46 Qz29d Qzd62 Qz1d Qz1a3.
Import Qz12f9 Qzc31 Qz1f40 Qz1f3c Qz32a3 Qz184f Qz9f7 Qz162 Qz60f Qz6b0 Qzd01 Qz6af.
Import Qz891 Qz2212 Qz2f4 Qz99a Qzc2d Qz1cba Qz20dc Qzd64 Qzd63 Qz890 Qz4b Qz9ae Qz3382 Qz32a2 Qz1840 Qz40a Qz31a Qz32e4 Qz14f5 Qz19a7 Qz1fc1 Qz36d3 Qzea5 Qz99b.
Import HostMemory.
Import Qz36d0 Qz36d4 Qz36d1.


Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

(* Cell-generic withdrawal call: geometry of the catalog cell replaces the later-target premises, and the payload
   cells across the merge come from the merge theorem run with the catalog for pl+48 and pl+56.
   Only the two output-field words across the merge remain. *)

Example output_after_state_init:before_cut tail_marker system_packet_site safe_before_init output_init=false.
Proof. vm_compute;reflexivity. Qed.
Lemma output_nibble_origin input ctxt s0 k out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->
FLOOKUP(globals out)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init output_after_state_init At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct tail_keeps_nibble as(Kt & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (path_code _ _ C _ _ Reach) Kt Sub)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Reach).
Qed.
Example output_keeps_nibble:keeps_key nibble_key after_mpt_calls output_init=true.
Proof. vm_compute;reflexivity. Qed.

(* A region from the witness cache up lies above the sponge area and the nibble
   buffer wherever the output has been allocated. *)
Lemma region_floor input ctxt s0 k world X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start world ->(forall b n,X b n ->w2n world<=w2n b) ->kept_floor start X.
Proof.
intros D start (Low & _ & _ & nib0 & Nib0 & Above) Over out p en nib b n Out Path Nib R.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (path_code _ _ C _ _ Out) output_keeps_nibble Path)),
(output_nibble_origin input ctxt s0 k out D Out) in Nib.
change(FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib))in Nib;rewrite Nib0 in Nib;injection Nib as <-.
specialize(Over b n R);lia.
Qed.

Lemma cache_at_sparse (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->w2n bs<=w2n arr ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
block_words_frame s t hp bs ->entry_cache start s bs arr ->
exists world item,cache_at start t bs arr hp top world item /\
forall b len,instance_segments item b len ->w2n world<=w2n b.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep (h & world & item & Ptr & Work & Cache & Place & Gap).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists world,item;split.
2:{ intros b len Seg;pose proof(instance_span s hp item b len Ready Seg);lia. }
refine(conj T(conj Work(conj _(conj _(conj _ _))))).
- refine(cache_regions_frame s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg [L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_ & _ & (h & log & buf & items & r & H0 & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;exact(proj2(proj2(Fit b len(or_intror Seg)))).
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(sparse_frame_block_rows s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.

Example credit_loop_keeps_world:keeps_key(strlit "ws")outside_state_init(While withdrawal_guard withdrawal_iteration)=true.
Proof. vm_compute;reflexivity. Qed.

(* From a withdrawal call whose witness cache is in place to its merge: the
   credits before it leave the cache there. *)
End Qz36dc.

Module Qz36dd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzddb Qzd75 Qzd74 Qzc2d Qz3 Qz1 Qz17 Qz1d Qz162 Qz4b Qzd60 Qz9fd Qz67b Qz39b Qz6b0.
Open Scope N_scope.
Import Qz1439 Qz143c Qzd73 Qz889 Qzdb Qz183 Qz46.
Import Qz143d Qzdd9 Qzd5c Qzd57.
Import Qze53 Qze55 Qze1d Qze58 Qz1158 Qz1444 Qz66d Qz135a Qze20 Qzd6c Qzdea.

(* The account index of the block, the one block table the credits write, stays
   a linked table: every write keeps it so. *)
Definition linked_withdrawal {F}(s:state 64 F) w:=linked_block_index s (w_bs w).

Lemma linked_index_row {F}(s:state 64 F)bo arr idx w hp:
withdrawal_tables s bo arr idx w ->linked_withdrawal s w ->heap_ptr_at s hp ->
exists a d e,truncate_row s hp(address_table(w_bt w)a) /\
instance_group s hp(withdrawal_owned w bo arr)(withdrawal_table_list w a d e).
Proof.
intros St (cap & r & H & Slot & R & W) Hp.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct St as(h & a & d & e & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & _ & _ & _ & _ & _ & Gr).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(E:r=address_table(w_bt w)a).
{ refine(ready_instance_unique s hp hp r _ (proj1 R)(fresh_instance_is_reusable s hp _ (proj1(proj1 Gr _ ltac:(left;reflexivity))))_).
pose proof(proj2 Slot)as X;pose proof(proj2 Bslot)as Y;unfold gas_cell in X,Y;rewrite Y in X;injection X as X;symmetry;exact X. }
subst r;exists a,d,e;exact(conj R Gr).
Qed.

Theorem withdrawal_set_linked {F} (s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->linked_withdrawal s w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->linked_withdrawal t w.
Proof.
intros M State Linked Select L Bound T K V Run.
pose proof State as(hp & _ & _ & _ & H & Al & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & Bslot & _).
destruct(linked_index_row s bo arr idx w hp State Linked H)as(a & d & e & R & Group).
pose proof(withdrawal_set_bounds s bo arr idx w hp State H)as Size.
destruct(withdrawal_set_frames_owned s t bo arr idx w dest key val ret hp a d e (withdrawal_owned w bo arr) M State H Group
ltac:(intros;assumption) Size Select L Bound T K V Run)as(next & a' & d' & e' & N & Aln & Span & G & Fm).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(OwnBs:withdrawal_owned w bo arr(w_bs w)80)by(apply header_segment_owned;unfold header_segment;auto).
assert(SlotT:leaf_table_slot t(w_bs w)72(w_bt w)).
{ destruct Bslot as(Dm & W);split;[rewrite Dom;exact Dm|].
unfold gas_cell in *;rewrite(Fm _ _ _ OwnBs);[exact W|].
destruct(Size _ _ OwnBs)as(_ & _ & Top);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(classic(dest=w_bt w))as[->|Other].
- destruct(public_set_older_key s t hp(address_table(w_bt w)a)key _ ret R H Al Hi ltac:(cbn[table_bytes table_address address_table];lia)M T K V Run)
as[Same|(nodes & order & stop & P & _ & Moved)].
+ exists next,(address_table(w_bt w)a);split;[exact N|split;[exact SlotT|split;[exact(widen_truncate_row t hp next _ (proj1 Span) Same)|reflexivity]]].
+ exists stop,(relocated_row(address_table(w_bt w)a)hp nodes order);split;[exact P|split;[exact SlotT|split;[exact Moved|reflexivity]]].
- assert(Keep:forall b n x,instance_segments(address_table(w_bt w)a)b n ->contained_word b n x ->memory t x=memory s x).
{ assert(Query:forall cell,query_words key 20 cell ->exists b n,withdrawal_owned w bo arr b n /\contained_word b n cell)by exact(withdrawal_key_segment w bo arr key L Bound).
assert(Work:forall target others,table_address target=dest ->table_bytes target=20 ->
(forall q,List.In q others ->table_address target<>table_address q) ->
(forall q,List.In q(target::others) ->List.In q(withdrawal_table_list w a d e)) ->List.In(address_table(w_bt w)a)others ->
forall b n x,instance_segments(address_table(w_bt w)a)b n ->contained_word b n x ->memory t x=memory s x).
{ intros target others Addr Bytes Diff Included Here b n x Seg C.
destruct(insert_in_table_group s t hp (withdrawal_owned w bo arr) target others key val ret (same_table_members _ _ _ _ _ Included Group) Diff Size
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(q & z & O & Cq);exists q,z;split;[left;exact O|exact Cq])
ltac:(rewrite Bytes;pose proof(w2n_lt(w_bs w));lia) H Al Hi M ltac:(rewrite Addr;exact T) K V Run)as(_ & _ & _ & _ & _ & _ & Frame).
apply(Frame b n x);[right;exists(address_table(w_bt w)a);exact(conj Here Seg)|exact C]. }
destruct Select as[Bad|[->| ->]];[contradiction| |].
- refine(Work(address_table(w_rd w)d)[address_table(w_bt w)a;address_table(w_wr w)e]eq_refl eq_refl ltac:(withdrawal_suffix_diff)ltac:(suffix_members)ltac:(left;reflexivity)).
- refine(Work(address_table(w_wr w)e)[address_table(w_bt w)a;address_table(w_rd w)d]eq_refl eq_refl ltac:(withdrawal_suffix_diff)ltac:(suffix_members)ltac:(left;reflexivity)). }
exists next,(address_table(w_bt w)a);split;[exact N|split;[exact SlotT|split;[|reflexivity]]].
exact(widen_truncate_row t hp next _ (proj1 Span)(truncate_row_segments s t hp _ R Dom Byte Keep)).
Qed.

(* Any run that leaves the words from the block record to the heap alone, the
   journal aside, leaves the index linked. *)
Theorem journal_linked {F} (s t:state 64 F)w bo arr idx hp next:
withdrawal_tables s bo arr idx w ->linked_withdrawal s w ->
heap_ptr_at s hp ->heap_ptr_at t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->~(w2n(w_log w)<=w2n x<w2n(w_log w)+journal_bytes) ->memory t x=memory s x) ->linked_withdrawal t w.
Proof.
intros State Linked Hp Next Grow D B Frame.
destruct(linked_index_row s bo arr idx w hp State Linked Hp)as(a & d & e & R & Group).
pose proof State as(h & _ & _ & _ & H & Al & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & Bslot & _ & _ & _ & _ & Sep & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
exists next,(address_table(w_bt w)a);split;[exact Next|split;[|split;[|reflexivity]]].
- destruct Bslot as(Dm & W);split;[rewrite D;exact Dm|].
assert(Off:w2n(w_bs w+n2w 72)%w=w2n(w_bs w)+72)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
unfold gas_cell in *;rewrite Frame;[exact W|rewrite Off;lia|rewrite Off;lia|].
rewrite Off;pose proof(Sep(w_log w)journal_bytes ltac:(unfold journal_output_regions;auto 8))as X;unfold segment_apart in X;lia.
- refine(widen_truncate_row t hp next _ Grow(truncate_row_segments s t hp _ R D B _)).
intros b n x Seg (Lo & Up).
pose proof(proj1 Group(address_table(w_bt w)a)ltac:(left;reflexivity))as(Ready & Away).
destruct(instance_span s hp _ b n Ready Seg)as(Low & Top);cbn[table_address address_table]in Low.
pose proof(Away(w_log w)journal_bytes b n ltac:(unfold withdrawal_owned,withdrawal_regions,journal_output_regions;auto 8)Seg)as X.
unfold segment_apart in X;apply Frame;lia.
Qed.
End Qz36dd.

Module Qz36de.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qz143d Qz1f62 Qzde3 Qzde2 Qz8c.
Import Qz1158 Qz36dd.
Theorem withdrawal_jset_linked {F} (s t:state 64 F)bo arr idx w dest key val ret :
mapped s ->withdrawal_tables s bo arr idx w ->linked_withdrawal s w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->linked_withdrawal t w.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(journal_linked s en w bo arr idx hp next State Passive H Hn (proj1 Span) D B (fun x _ R Away=>Write x R Away))as Entry.
pose proof(withdrawal_set_linked en fin bo arr idx w dest key val rv (path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
exact(block_index_frame fin t (w_bs w) Frame Out).
Qed.
Lemma withdraw_write_linked {F} (s t:state 64 F)bo arr idx w f key v addr val :
mapped s ->withdrawal_tables s bo arr idx w ->linked_withdrawal s w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
linked_withdrawal t w.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:linked_withdrawal en w)by(exact(block_index_frame s en (w_bs w) eq_refl Pass)).
refine(block_index_frame z (set_locals(locals s)z)(w_bs w) eq_refl _);destruct f;
first[exact(withdrawal_set_linked en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_linked en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz36de.

Module Qz36df.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qz143d Qz1f63 Qz1f62.
Import Qz1f64.
Import Qz1f66 Qz1555 Qzd6a.
Import Qz1f69 Qzd62.
Import Qz1158 Qz36dd Qz36de.
Section PassiveCommit.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=
withdrawal_tables s bo arr idx w /\linked_withdrawal s w.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:state_frame t=state_frame s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros E (S & L);split;[change(withdrawal_tables(state_frame t)bo arr idx w);rewrite E;exact S|exact(block_index_frame s t (w_bs w) E L)]. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@data_stable F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B (St & Pass);split;[exact(withdrawal_tables_same bo arr idx w s t Mem G D B St)|].
pose proof St as St0.
destruct St as(hp & a & d & e & H & Rest);assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
exact(journal_linked s t w bo arr idx hp hp St0 Pass H Ht (N.le_refl _) D B (fun x _ _ _=>f_equal (fun m=>m x) Mem)).
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M (W & P) L H K V Run;split;[exact(withdraw_write_return s t bo arr idx w f key v addr val M W L H K V Run)|exact(withdraw_write_linked s t bo arr idx w f key v addr val M W P L H K V Run)].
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
refine(complete_tables_at_frame_layout last (Qz3c.leave_local u last(strlit "e")) bo arr idx w eq_refl _);apply(complete_tables_at_frame_layout z last _ _ _ _(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.

End PassiveCommit.
End Qz36df.

Module Qz36e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qz2f5.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz22.
Local Opaque guestAst guest_table.
Import Qz143d.
Import Qz29d Qz36dd.
Theorem withdrawal_witness_linked input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->linked_withdrawal en w ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->linked_withdrawal last w.
Proof.
intros D start At St Linked Order Nib Nlo U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D);pose proof(path_code _ _ Code _ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & _).
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(journal_linked en last w bo arr idx hp next St Linked Hp H (proj1 Span) Dom Byte).
intros x L R _;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi R Nib);try assumption;lia.
Qed.
End Qz36e0.

Module Qz36e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzae9 Qz510.
Import Qz143d Qz1f62.
Import Qz36dd.
Theorem withdrawal_empty_linked {F} (start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->linked_withdrawal s w ->evaluate(empty_sender_call,s)=(None,t) ->linked_withdrawal t w.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(journal_linked s t w bo arr idx hp next St Pass Hp Pt Size Dom Byte).
intros x _ Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz36e1.

Module Qz36e2.
Import Qz1544 Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz36df Qz1f70.
Import Qz1f64.
Import Qze63.
Import Qz36dd.
Import Qz36e0 Qz36e1.
Section Lift.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout) s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout) t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply((complete_tables_at_frame_layout) u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact((write_complete_return_layout) s u bo arr idx w BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->(withdrawal_complete_tables_layout) s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout) en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout) last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout) t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof((write_complete_return_layout) s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact((complete_tables_at_frame_layout) u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout) m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm ((complete_tables_at_frame_layout) u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact((complete_tables_at_frame_layout) z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me ((complete_tables_at_frame_layout) z en _ _ _ _ Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout) last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout) f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout) t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof (proj1 W) as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
split;[exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)(proj1 W) Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n sponge_frontier<=w2n(w_bs w))by(destruct (proj1 W) as(h & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Floor & _);exact Floor).
exact(withdrawal_witness_linked input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W) Order Nib Above U P End ltac:(lia)).
Qed.
End Lift.
End Qz36e2.

Module Qz36e3.
Import Qz1f6f Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz36e2 Qz1471 Qzae9 Qzc2c.
Import Qz1f72 Qz36df.
Import Qz1f64.
Import Qz1556.
Import Qz36dd.
Import Qz36e0 Qz36e1.
Section Complete.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout) t bo arr idx w.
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
assert(Z:(withdrawal_complete_tables_layout) z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout) input ctxt s0 k out en z bo arr idx w addr lower v D Out Here ((complete_tables_at_frame_layout) s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout) z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply((complete_tables_at_frame_layout) mid t _ _ _ _(eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B) Call)|].
exact(withdrawal_empty_linked start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B) Call).
Qed.
End Complete.
End Qz36e3.

Module Qz36e4.
Import Qz1f68 Qzd62 Qz13e7.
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
Import Qz109a Qz464 Qz2a0 Qz3 Qzddd Qz1 Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz109b Qz36e3 Qz36df Qz1f64 Qz1f62 Qz1555 Qzdda Qzd75 Qzd74 Qz60f Qz1d Qz19d Qz29d Qz22 Qz8c Qzde2 Qzdb Qz46 Qz7f Qzdd9 Qzde4 Qzde3 Qz4d Qza12.
Import Qz36dd.
Import Qz36e0 Qz36e1.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Lemma complete_tables_entry {F}(s:state 64 F)ls bo arr idx w:
withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout(set_locals ls(dec_clock s))bo arr idx w.
Proof. exact(complete_tables_at_frame_layout s(set_locals ls(dec_clock s))bo arr idx w eq_refl). Qed.
Section Complete.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_complete_tables_layout s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp(w_log w) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros (St & Pass) H N A Span Gl D B W;split;[exact(tables_across_journal_frame s t bo arr idx w hp next St H N A Span Gl D B W)|exact(journal_linked s t w bo arr idx hp next St Pass H N (proj1 Span) D B (fun x _ R Away=>W x R Away))].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out credit_body s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout) t bo arr idx w.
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

assert(Zs:(withdrawal_complete_tables_layout) z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout) input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter (complete_tables_entry s _ bo arr idx w Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout) z b _ _ _ _ eq_refl Zs)as State.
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
assert(Sm:(withdrawal_complete_tables_layout) mid bo arr idx w).
{ destruct Fm as(G & Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout) f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout) en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout) mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End Qz36e4.

Module Qz36e5.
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
Import Qz109a Qz464 Qz2a0 Qz3 Qzddd Qz1 Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz109b Qz36e3 Qz36df Qz1f64 Qz1f62 Qz1555 Qzdda Qzd75 Qzd74 Qz60f Qz1d Qz19d Qz29d Qz22 Qz8c Qzde2 Qzdb Qz46 Qz7f Qzdd9 Qzde4 Qzde3 Qz4d Qza12.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz36e4 Qz1f75 Qz147a Qz3d Qz359 Qz1b Qz31 Qz191 Qz7f9 Qz465.
Import Qz1a3.
Import Qz36dd.
Import Qz36e0 Qz36e1.
Local Lemma credit_call_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout) t bo arr idx w.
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
lazymatch goal with |- withdrawal_complete_tables_layout ?g _ _ _ _ =>refine(complete_tables_at_frame_layout z g bo arr idx w eq_refl _)end;exact((output_withdrawal_credit_complete_layout) input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout) s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w:
(withdrawal_complete_tables_layout) s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout) t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof(proj1 S)as(hp & a & d & e & H & Al & Hi & _).
apply((complete_tables_across_journal_layout) s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout) t bo arr idx w.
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
assert(We:(withdrawal_complete_tables_layout) en bo arr idx w)by(exact((complete_tables_same_layout) bo arr idx w b en Mem G Dom Byte ((complete_tables_at_frame_layout) s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
lazymatch goal with |- withdrawal_complete_tables_layout ?g _ _ _ _ =>refine(complete_tables_at_frame_layout last g bo arr idx w Exit _)end;exact((complete_tables_at_frame_layout) after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout) t bo arr idx w.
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
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower D Out Here ((complete_tables_at_frame_layout) s (dec_clock s) bo arr idx w eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time).
Qed.
End CompleteRows.
End Qz36e5.

Module Qz36e6.
Import Qz159.
Import Qz9ec.
Import Qz60f Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1 Qz6b7.
Import Parameters.
Import Qz99a Qz99b Qz1d Qz8c Qz17 Qz7.
Import Qz1a3 Qz46b Qz9b4.
Import SourceSemantics.
Import Qz2ff Qz22.
Import lemmas.
Import Qz437 Qzdb Qz436.
Import Qz2a0.
Import Qzd24.
Import Qzd5c.
Import Qzced.
Import alignment.
Import Qza12.
Import extra.
Import option.
Import Qz14f7 Qzd62.
Import Qz156d.
Import asm.
Import list.
Import alist.
Import Qz9e3 Qzaea.
Import ffi.


Import Qz17d5.
Import Qzd59.
Import Qz14a5.

Import Qz151c.

Import Qzde4.
Import Qz1f6a.
Import Qz465.
Import Qz1f6e.
Import Qz147c.
Import Qz147d.
Import Qz148e.
Import Qz1f78.
Import Qz1504 Qz13e5.
Import Qz1564 Qz1f7c.
Import Qz10b9 Qz1739.
Import Qz1597.
Import Qz16f9.

Import Qz1f7d.


Import Qz1f7f Qz18b9 Qz1503 Qz1501 Qz1f76 Qz143f.
Import Qz1f80 Qz1f77 Qzaea Qz1599 Qz1f81.
Import Qz173a Qzd46 Qz173b Qzd22 Qz1c7 Qz1a2 Qz93e Qz2ff Qz31c Qz9ff Qza01 Qzd24 Qz14f3 Qz14be Qz14ef Qz50 Qzd02 Qz684 Qz9b4 Qz431 Qzce6 Qzce5 Qzce4.
Import Qz184e Qz1822 Qzd66 Qz1433 Qz1443 Qz39b.
Import Qz12f1 Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qzd20 Qz17 Qz19d Qz996 Qz7e Qz5 Qz9b5 Qzcff Qz8c.
Import Qzd75 Qzd74 Qz9fd Qz67b Qzd60 Qz1444 Qzd6a Qz889 Qz6b5 Qzc30 Qz183 Qzdd9 Qzd57 Qzd5c Qzdb Qz46 Qz29d Qzd62 Qz1d Qz1a3.
Import Qz12f9 Qzc31 Qz1f40 Qz1f3c Qz32a3 Qz184f Qz9f7 Qz162 Qz60f Qz6b0 Qzd01 Qz6af.
Import Qz891 Qz2212 Qz2f4 Qz99a Qzc2d Qz1cba Qz20dc Qzd64 Qzd63 Qz890 Qz4b Qz9ae Qz3382 Qz32a2 Qz1840 Qz40a Qz31a Qz32e4 Qz14f5 Qz19a7 Qz1fc1 Qz36d3 Qzea5 Qz99b.
Import HostMemory.
Import Qz36d0 Qz36d4 Qz36d1.

Import Qz154e Qz156d Qz14e9 Qz1f7f.
Import Qz36dc Qz36dd Qz36e5 Qz1158 Qze55 Qze58 Qzdea.


Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


(* Everything the merge of the withdrawals starts from, at one state. *)
Definition withdrawal_merge_ready (start en:state 64 HostMemory.HostMemory) bo arr idx w pl rows n buf cell pins nib directory floor:=
withdrawal_tables en bo arr idx w /\
system_builder_geometry en(w_bs w)(w_ts w)arr buf floor /\
active_block_transaction_tables en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
pinned_sources en(w_ts w)pins /\map fst pins=[24;32;48] /\
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\
FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n nib+64<=floor /\w2n sponge_frontier<=floor /\
entry_cache start en(w_bs w)arr /\linked_block_index en(w_bs w).

(* The index lies below the heap pointer, so a fresh transaction record, which
   writes only above it, leaves the index linked. *)
Lemma linked_across_fresh {F}(s t:state 64 F)bs hp top:
88<=w2n bs ->w2n bs+80<=w2n hp ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->linked_block_index s bs ->linked_block_index t bs.
Proof.
intros Low Room H T Grow Dom Byte Keep (h & r & Ptr & Slot & R & W).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(bs+n2w 72)%w=w2n bs+72)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
exists top,r;split;[exact T|split;[|split;[|exact W]]].
- destruct Slot as(D & V);split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Keep;[exact V|rewrite Off;lia|rewrite Off;lia]].
- refine(widen_truncate_row t hp top r Grow(truncate_row_segments s t hp r R Dom Byte _)).
intros b n x Seg (Lo & Hi);pose proof(proj1 R)as(Base & _ & Wide & Content).
destruct(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b n Seg)as(L & _ & E).
apply Keep;lia.
Qed.
End Qz36e6.

Module Qz36e7.
Import Qz9ec.
Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz5f5 Qz1 Qz5f6.
Import Parameters.
Import Qz1d Qz17.
Import Qz1a3 Qz162.
Import SourceSemantics.
Import Qz2ff Qz22 Qz6b0 Qz183.
Import lemmas.
Import Qz437 Qzdb Qz436.
Import Qz50.
Import Qz9fd.
Import Qz889.
Import alignment.
Import Qzd66 Qzd6a.
Import extra.
Import option.
Import Qz154e Qzd62.
Import asm.
Import list.
Import alist.
Import Qz9e3.
Import ffi.
Import Qz17d5.
Import Qz9dc.
Import Qz14be Qz14e9.
Import Qz1444 Qzefa.
Import Qz14f2 Qz151c.
Import Qzd74.
Import Qz13e5.
Import Qz143f.
Import Qz1503 Qz1501.
Import Qz148f Qz146a.
Import Qz1512 Qz1509 Qz65a Qz14ff Qz14fe Qz14fd Qz1437.
Import Qz1521 Qz153d Qz1548 Qz14f0 Qz154d Qz154c.


Import Qz1438.
Import Qz5f7.
Import Qz1435 Qzd65 Qzc2d Qz9f7 Qz67b Qz46 Qzd64 Qzd63 Qzc30 Qz6b3 Qz6b5 Qzd76 Qz4b Qz2f5 Qz942 Qz992 Qz149f Qz66d Qzd75 Qzd82 Qz993 Qz14eb Qzdfa Qz994 Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz9ff Qz14a0 Qz14fb Qz14fc Qz13e6 Qz1458 Qz1500 Qz148e Qz1504 Qz890 Qzaea Qzb06 Qz51 Qz99a Qz150b Qz146b Qz14a5 Qz146d Qz151e Qz14e3 Qz15bf Qz143e Qz15c9 Qz2a0 Qza15 Qzb33 Qzb34 Qzb1e Qz191 Qz5f9 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz2f4 Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz7f Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz31f Qz316 Qz43a Qz9cc Qz6af Qz6b1 Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz63 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qz31c Qzc6d Qzc76 Qzc77 Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzced Qzcda Qzd5f Qzd54 Qzd57 Qzd60 Qz5c4 Qz66e Qz9fc Qzde6 Qz43d Qz31a Qz319 Qz1ad Qzd18 Qz9f2 Qza4 Qzdf9 Qz14f1 Qz1430 Qz14ef Qz39b.
Import Qz36cb Qz36cc Qz36cd Qz36ce Qz36cf Qz1f7e Qz154e Qz15c7 Qz14d5 Qz14f3.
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
(* The scan catalog, with every piece of X held by the builder and apart from
   its records and lists. *)
Definition guarded_scan_catalog {F}(X:word 64->N->Prop)(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
forall b len,X b len ->catalog_protected_region segments records zones b len.
Lemma guarded_scan_catalog_frame {F}X(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
state_frame t=state_frame s ->guarded_scan_catalog X s bs pl rows n bo arr tx log buf cell directory floor ->
guarded_scan_catalog X t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Frame Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+ split;[|exact(conj Floor(conj Bound Regions))].
exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.

Theorem guarded_direct_union {F}X(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz1d.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
guarded_scan_catalog X s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(union_field_call off,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
guarded_scan_catalog X t bs pl rows n bo arr tx log buf cell directory floor /\memory t cell=memory s cell.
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
pose proof(guarded_scan_catalog_frame X s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)
as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Guard).
destruct(indexed_catalog_group_union initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M (reached_child _ _ _ _ _ _ At Edge) Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)
as(top & more & Grow & Growth & Final & New & Snap' & Ix' & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(guarded_scan_catalog_frame X end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
split;[|exact(fun b n In=>Protect b n(Guard b n In))].
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;apply(Words (n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem guarded_direct_merge_prefix {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:
let builder:=BuilderKeyBuffer buf in
88<=w2n bs ->mapped initial ->reached Qz1d.entry_call initial merge_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
guarded_scan_catalog X s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(merge_body,s)=(Some(panSem.Return rv),t) ->region_beside X m0 s bs pl rows n bo arr tx log buf ->
exists mid,reached merge_body s outer_stage mid /\
evaluate(outer_stage,mid)=(Some(panSem.Return rv),t) /\
active_block_transaction_tables mid bs pl rows n bo arr tx log builder /\
guarded_scan_catalog X mid bs pl rows n bo arr tx log buf cell directory floor /\memory mid cell=memory s cell /\
(withdrawal_empty_outer s ->withdrawal_empty_outer mid) /\region_beside X m0 mid bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M Root G C Front Prior R Be.
assert(Start:reached merge_body s merge_body s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:withdrawal_empty_outer s ->withdrawal_empty_outer s)by auto.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(returning_sequence p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>
lazymatch args with context[panLang.Const(n2w ?off)]=>
assert(At:reached merge_body s (union_field_call off) st)by(eapply reached_child;[exact Start|apply seq_left_run]);
destruct(guarded_direct_union X initial st mid bs pl rows n bo arr tx log buf cell directory floor off M
(reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G C Front Prior Run)as(New & Layout & K);
pose proof(region_direct_union X m0 initial st mid bs pl rows n bo arr tx log buf off Low M
(reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G Run Be)as Bn;clear Be;rename Bn into Be;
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
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty Be)))))).
Qed.

Theorem region_withdrawal_merge(X:word 64->N->Prop) m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf (cell:word 64) pins (nib:word 64) lower directory floor:
(forall b len,X b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
(forall b len,X b len ->segment_apart b len(block_key_address(w_bs w))52) ->region_beside X m0 en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
guarded_scan_catalog X en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
active_block_transaction_tables fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
guarded_scan_catalog X fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\memory fin cell=memory en cell /\
region_beside X m0 fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High AwayKey BeEn D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
assert(Low88:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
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
guarded_scan_catalog X y bs pl rows n bo arr tx log buf cell directory floor /\region_beside X m0 y bs pl rows n bo arr tx log buf).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(guarded_scan_catalog_frame X en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog)|exact(region_beside_same X m0 en(state_frame en) bs pl rows n bo arr tx log buf(FrameId en)BeEn)]. }
assert(Step:normal_frame builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_normal_frame_control account_scan_body x Q Cx (fun _=>false) account_scan_writer (account_scan_writer_calls _ x Q Cx _) ltac:(intros q X9;discriminate X9) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run (Gu & Pu & Present & Cell & Current & BeU0).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(guarded_scan_catalog_frame X (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions & Guard).
assert(BeU:region_beside X m0 u bs pl rows n bo arr tx log buf)by exact(region_beside_same X m0(state_frame u)u bs pl rows n bo arr tx log buf(eq_sym(FrameId u))BeU0).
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
intros h0 xs ys q X9 Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
assert(BeR:region_beside X m0 result bs pl rows n bo arr tx log buf).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
exact(region_get_code X m0 u result h directory parts records zones bs pl rows n bo arr tx log buf v ltac:(change(w2n sponge_frontier)with 2701132496 in Floor;lia)
Mu Dir Gu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)AwayKey Run BeU).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
exact(region_index_start X m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
High BeU D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
refine(region_vector X m0 start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before (withdrawal_pinned_transaction_rows pins Off) Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _ Guard BeU).
intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
split;[|exact(region_beside_same X m0 result(state_frame result) bs pl rows n bo arr tx log buf(FrameId result)BeR)].
apply(guarded_scan_catalog_frame X result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|]. split;[|intros b0 len0 In;refine(catalog_protected_region_after_growth h parts records zones more rs zs b0 len0(Guard b0 len0 In)_ Progress);destruct BeU as(_ & _ & _ & hx & Hx & Fx & _);unfold heap_ptr_at in Hx;rewrite(proj1 Dir)in Hx;injection Hx as <-;exact(proj2(proj2(Fx b0 len0 In)))].
exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions). }
pose proof(normal_frame_loop builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm & Pins & _ & Value & Sm & BeM).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0 (Exit Empty))as EqTail.
assert(Gt:active_block_transaction_tables tail bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(guarded_scan_catalog_frame X(state_frame mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid))) Sm)as St.
assert(Et:withdrawal_empty_outer tail)by(change(withdrawal_empty_outer(state_frame tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(state_frame tail)cell=memory en cell);rewrite EqTail;exact Value).
assert(BeT:region_beside X m0 tail bs pl rows n bo arr tx log buf)by exact(region_beside_same X m0(state_frame mid)tail bs pl rows n bo arr tx log buf ltac:(rewrite EqTail;exact(eq_sym(FrameId mid))) BeM).
destruct(guarded_direct_merge_prefix X m0 start tail z bs pl rows n bo arr tx log buf cell directory floor val
Low88 M (reached_trans _ _ _ _ _ _ ToMerge E) Gt St Low Before TailRun BeT)as(m2 & _ & Eval2 & G2 & S2 & K2 & EI & B2).
pose proof(empty_outer_tail_frame m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(active_block_transaction_tables(state_frame fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(active_block_transaction_tables(state_frame z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(guarded_scan_catalog_frame X m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(state_frame(state_frame fin)=state_frame z);rewrite Last;reflexivity.
- change(memory(state_frame fin)cell=memory en cell);rewrite Last.
change(memory(state_frame z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- apply(region_beside_same X m0 m2 fin bs pl rows n bo arr tx log buf);[|exact B2].
rewrite<-Ez;change(state_frame(state_frame fin)=state_frame z);rewrite Last;reflexivity.
Qed.
End Qz36e7.

Module Qz36e8.
Import Qz9ec.
Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz5f5 Qz1 Qz5f6.
Import Parameters.
Import Qz1d Qz17.
Import Qz1a3 Qz162.
Import SourceSemantics.
Import Qz2ff Qz22 Qz6b0 Qz183.
Import lemmas.
Import Qz437 Qzdb Qz436.
Import Qz50.
Import Qz9fd.
Import Qz889.
Import alignment.
Import Qzd66 Qzd6a.
Import extra.
Import option.
Import Qz154e Qzd62.
Import asm.
Import list.
Import alist.
Import Qz9e3.
Import ffi.
Import Qz17d5.
Import Qz9dc.




Import Qz13e5.
Import Qz143f.
Import Qz1503 Qz1501.
Import Qz148f Qz146a.
Import Qz1512 Qz1509 Qz65a Qz14ff Qz14fe Qz14fd Qz1437.
Import Qz1521 Qz153d Qz1548 Qz14f0 Qz154d Qz154c.


Import Qz1438.

Import Qz1435 Qzd65 Qz6b3 Qzd76 Qz942 Qz992 Qz149f Qzd82 Qz993 Qz14eb Qzdfa Qz994 Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz14a0 Qz14fb Qz14fc Qz13e6 Qz1458 Qz1500 Qz148e Qz1504 Qz890 Qzaea Qzb06 Qz99a Qz150b Qz146b Qz14a5 Qz146d Qz15bf Qz143e Qz15c9 Qz2a0 Qza15 Qzb33 Qzb34 Qzb1e Qz191 Qz5f9 Qz5da Qz5fa Qz5f8 Qz630 Qz3a5 Qz4b8 Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz99b Qz99c Qz46c Qz9b3 Qz7 Qz7f Qz516 Qz46b Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz31f Qz316 Qz43a Qz9cc Qz6b1 Qz973 Qz9c3 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd4b Qzd5d Qzc2f Qzd5e Qzced Qzcda Qzd5f Qzd54 Qz66e Qz9fc Qzde6 Qz43d Qz31a Qz319 Qz1ad Qzd18 Qz9f2 Qza4 Qzdf9 Qz14f1.
Import Qz1f7e Qz15c7 Qz14d5.
Import Qz14f7 Qz14f5 Qz173a Qzd46 Qz173b Qzd22 Qzd20 Qz1c7 Qz1a2 Qz93e Qzdb Qz162 Qz46 Qz1 Qz2ff Qz17 Qz1d Qz5 Qz3 Qz19d Qz7e Qz1a3 Qz31c Qz60f Qz9ff Qza01 Qzd5c Qzd24 Qz40a Qz12f1 Qz14f3 Qz14be Qz14ef Qz50 Qzd02 Qz684 Qz8c Qz9b4 Qz431 Qzce6 Qzce5 Qzce4 Qz996 Qz184e Qz184f Qz1822 Qz6b5 Qzc2d Qzc30 Qz1444 Qz9fd Qzd66 Qzd60 Qz1433 Qz1443 Qz67b Qz39b Qzd75 Qzd74 Qzd6a Qzd64 Qzd63 Qz889 Qz183 Qzdd9 Qzd57 Qz29d Qzd62 Qz12f9 Qzc31 Qz1f40 Qz1f3c Qz1cba Qz32a3 Qz9f7 Qz6b0 Qzd01 Qz6af Qz36d0 Qz36d1 Qz2692 Qz26f2 Qz2b65 Qz14e9 Qz2b8a Qz2b73 Qz2ba7 Qz1550 Qz2b67 Qz2b72 Qz2b96 Qz2b66 Qz1430 Qz19e4 Qz1431 Qz2ba8 Qz1551 Qz154e Qzcff Qz9b5 Qz2f5 Qz4b Qz154f Qz14e7 Qz13e7 Qzefa Qz10a8 Qz14f2 Qz151c Qz14e3 Qz151e Qz29db Qz3c Qz63 Qz51 Qz52 Qz3e Qz2f9 Qz4c Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz5f2 Qz63c Qz63b Qz5f6 Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz5c4 Qz161 Qz186 Qz17c Qz652 Qz654 Qz653 Qz655 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz356 Qz5d0 Qz658 Qz52c Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz66d Qz67e Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680 Qz681 Qz69c Qz69a Qz68e Qz696 Qz1429 Qz69e Qz1428 Qz13de Qz14e6 Qz19e3 Qz15f0 Qz20dc Qz1840 Qz156d Qz9ae Qz2f4 Qz1175 Qz36cb Qz36cc Qz36cd Qz36ce Qz36cf Qz36e6 Qz36e7.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* Add regions to the segments of a catalog. They need only avoid the arrays of
   the directory's own table. *)
Definition join_region (P X:word 64->N->Prop) (b:word 64) (k:N):=P b k \/X b k.
Lemma widen_catalog {F}(s:state 64 F)hp tab segs X records zones:
catalog_directory s hp tab segs records zones ->
(forall b k,X b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp) ->
(forall b len,directory_table_piece s hp tab 20 24 segs b len ->forall c k,X c k ->segment_apart c k b len) ->
catalog_directory s hp tab(join_region segs X)records zones.
Proof.
intros(H & Name & L & B & Index & Lists) Fits Apart.
assert(Wide:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos 20 24 cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->
gas_cell s tab 80=Word(n2w cap) ->separated_segments segs tab 24 ks ns ord cap ->separated_segments(join_region segs X)tab 24 ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Cap Sep b len [Old|In];[exact(Sep b len Old)|].
assert(Piece:forall c k,table_segment tab ks ns ord cap 24 c k ->segment_apart b len c k)
by(intros c k Seg;apply(Apart c k);[exists ks,ns,ord,pos,cap;auto 8|exact In]).
unfold table_outside_segment;repeat split;apply Piece;unfold table_segment;auto 6. }
refine(conj H(conj Name(conj L(conj _(conj _ _))))).
- intros b len [Old|In];[exact(B b len Old)|exact(Fits b len In)].
- destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep)|(Pop & Rows)].
+ left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Wide _ _ _ _ _ Layout End ltac:(lia) (proj2(Head 80(n2w(2*half))ltac:(auto))) Sep).
+ right;split.
* destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & Head) & _).
exists ks,ns,ord,half,pos,next;split;[|auto 12].
exact(Wide _ _ _ _ _ Layout End ltac:(lia) (proj2(Head 80(n2w(2*half))ltac:(auto))) Sep).
* refine(owned_terminal_mono s tab _ _ _ _ Rows);intros v Owned t Agree;exact(Owned t(fun b len a Old Cell=>Agree b len a(or_introl Old)Cell)).
- destruct Lists as[A C D0 E G I];constructor;try assumption.
+ intros ad R;destruct(C ad R)as(p & n & P & Q);exists p,n;split;[left;exact P|exact Q].
+ intros ad k b len R Z;destruct(D0 ad k b len R Z)as(p & n & P & Q);exists p,n;split;[left;exact P|exact Q].
Qed.

(* Zones cut down to the parts read from an area. *)
Lemma trimmed_outside (area:word 64->N->Prop) records zones b len:
outside_catalog records zones b len ->outside_catalog records(common_list_zones zones(fun _ _=>area))b len.
Proof.
intros(R & Z);split;[exact R|].
intros ad k p n A ((q & m & In & Lo & Hi) & _);pose proof(Z ad k q m A In);unfold segment_apart in *;lia.
Qed.
Lemma reshaped_separates area segs X records zones r:
catalog_separates_table segs records zones r ->
catalog_separates_table(join_region segs X)records(common_list_zones zones(fun _ _=>area))r.
Proof.
intros Sep b len Seg;destruct(Sep b len Seg)as((p & n & P & Q) & Out);split;[exists p,n;split;[left;exact P|exact Q]|exact(trimmed_outside area records zones b len Out)].
Qed.
Lemma reshaped_region (area:word 64->N->Prop) segs (X:word 64->N->Prop) records zones b len:
catalog_protected_region segs records zones b len ->
catalog_protected_region(join_region segs X)records(common_list_zones zones(fun _ _=>area))b len.
Proof.
intros((p & n & P & Q) & Out);split;[exists p,n;split;[left;exact P|exact Q]|exact(trimmed_outside area records zones b len Out)].
Qed.

(* A catalog whose reads stay in an area also guards every region that avoids
   the area or ends below the catalog floor. *)
Theorem guarded_from_reads {F}(X area:word 64->N->Prop)(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp:
heap_ptr_at s hp ->(forall b k,X b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp) ->
(forall b k,X b k ->w2n b+k<=floor \/forall p len,area p len ->segment_apart b k p len) ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
guarded_scan_catalog X s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Ptr Fits Clear(h & segs & records & zones & Dir & (old & fresh & Bl & Tx & Gr & Sep) & Ix & Floor & Bound & (A1 & A2 & A3 & A4 & A5) & Reads & _ & Lists).
pose proof(proj1 Dir)as P;unfold heap_ptr_at in P,Ptr;rewrite Ptr in P;injection P as <-.
assert(Away:forall b k p len,X b k ->directory_read_piece s hp directory segs records zones p len ->segment_apart b k p len).
{ intros b k p len In Piece;destruct(Clear b k In)as[Low|Gap];[left|exact(Gap p len(Reads p len Piece))].
pose proof(catalog_read_piece_floor s hp directory segs records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor p len Piece);lia. }
exists hp,(join_region segs X),records,(common_list_zones zones(fun _ _=>area)).
split;[|split;[|split;[|split;[|split;[exact Bound|split]]]]].
- apply widen_catalog;[exact(resident_directory s hp directory segs records zones area Dir Lists)|exact Fits|].
intros p len Piece c k In;exact(Away c k p len In(or_introl Piece)).
- exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]];intros r In;exact(reshaped_separates area segs X records zones r(Sep r In)).
- intros h xs ys Hh Bx Ty G;destruct(Ix h xs ys Hh Bx Ty G)as(r & R1 & R2 & R3 & R4 & R5 & R6 & R7).
exists r;do 6(split;[assumption|]);exact(reshaped_separates area segs X records zones r R7).
- destruct Floor as(F1 & F2 & F3);split;[exact F1|split;[exact F2|]].
intros ad k b len R ((q & m & In & Lo & _) & _);pose proof(F3 ad k q m R In);lia.
- unfold withdrawal_scan_regions;auto 8 using reshaped_region.
- intros b k In;split;[exists b,k;split;[right;exact In|split;lia]|split].
+ intros ad R;pose proof(Away b k ad 40 In(or_intror(or_introl(conj R eq_refl))));unfold segment_apart in *;lia.
+ intros ad j p len R ((q & m & Z & Lo & _) & (u & w & Ar & Lu & Hu)).
destruct(Clear b k In)as[Low|Gap];[right;pose proof(proj2(proj2 Floor)ad j q m R Z);lia|].
pose proof(Gap u w Ar);unfold segment_apart in *;lia.
Qed.

(* What the withdrawal merge has to know about the storage cache. *)
Definition withdrawal_cache_ready (en:state 64 HostMemory.HostMemory) arr w pl rows n bo buf cell (nib:word 64) directory floor:=
withdrawal_catalog_within en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor(outside_cache en) /\
outside_cache en buf 64 /\transaction_fields_after_record en(w_ts w) /\
forall world item,live_cache en world item ->w2n nib+64<=w2n world /\forall b k,instance_segments item b k ->w2n b+k<=w2n(w_ts w).
Definition cache_span (world bs:word 64) item b k:=(b=world /\k=w2n bs-w2n world) \/instance_segments item b k.



Lemma member_row {F}(s:state 64 F)base specs xs r:
List.Forall2(represents_block_row s base)specs xs ->List.In r xs ->exists row,List.In row specs /\represents_block_row s base row r.
Proof.
intros A;induction A as[|row q specs' xs' R Rest IH];intro In;[contradiction|destruct In as[<-|In]].
- exists row;split;[left;reflexivity|exact R].
- destruct(IH In)as(z & I & Z);exists z;split;[right;exact I|exact Z].
Qed.
End Qz36e8.

Module Qz36e9.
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
Import Qz14e3 Qz5.
Import Qz2b94 Qz174e Qz2a7d Qz14e9 Qz1759 Qz175c Qzc31.
Import Qz2b72 Qzf0b.
Import Qz67b Qz164a Qz1a11.
Import Qz191e.
Import Qz3499 Qz2b8a Qz32a9 Qz1cba Qz30f3 Qz154f Qz14e7 Qz164f Qz19d5 Qz19d0 Qz164e Qz164b Qz9fd Qz162 Qz7e Qz50.
Import Qz34c4 Qz34c5 Qz32ac Qz32a4 Qz1a27 Qz19b6 Qz1a25 Qz19d1 Qz13e7 Qz1a34 Qz1a38 Qz843.
Import Qz3148 Qz314d Qz32e5 Qz25eb Qz2abf Qz1175.
Import Qz19e4 Qzc2d Qz14e6 Qzefa Qz2ba8 Qz14be Qz14f2 Qz14d5 Qz14f1 Qz14f3 Qz2b73 Qz2b67 Qz1550 Qz2b66 Qz1444 Qz36e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzd6b Qzd62 Qzd68 Qz26aa Qzf0b Qz2b72 Qz2b95 Qz32aa Qz1550 Qz18b2 Qz1750.

(* bound is the heap frontier before the previous merge allocates its
   block inners. Only the reachable directory and the actual lists need
   to lie below it. The storage table itself need not be a cache row. *)
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The reads of a directory that miss one interval. *)
Definition away_from (p:word 64)(k:N)(c:word 64)(l:N):=segment_apart c l p k.

Theorem prior_scan_seed_apart (b:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor
packet stop msg fence first (p:word 64) k:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns ->
runtime_tables_owning b bs tx msg fence first(fun c l=>owns c l \/(c=p /\l=k)) ->
history_reads_within b dir (away_from p k) ->
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p /\l=k).
Proof.
intros owns (T & hp & parts & records & zones & old & fresh & ix & H & D & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Pkt & Heat) & IX)
RT (top & ps & rs & zs & Alt & Read & Idx & Lists).
assert(top=hp)by(pose proof(proj1 Alt)as P;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst top.
pose proof RT as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
assert(h=hp)by(unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;specialize(Fits p k (or_intror(conj eq_refl eq_refl))).
split.
2:{ split;[exact RT|split;[intros c l a _ _;reflexivity|]].
intros h r P R N c l d j [E|Buf] Seg.
- destruct E as(-> & ->).
assert(h=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst h.
pose proof(Idx r N R d j Seg)as Gap;unfold away_from,segment_apart in *;tauto.
- assert(E:r=ix).
{ refine(reusable_address_unique b h hp r ix (fresh_instance_is_reusable b h r R)
(fresh_instance_is_reusable b hp ix Ready) _);rewrite Name in N;now injection N. }
subst r;exact(Scratch c l d j Buf Seg). }
pose proof(minimize_directory _ _ _ _ _ _ D)as Mini.
set(X:=fun(c:word 64)l=>c=p /\l=k);set(area:=away_from p k);set(need:=necessary_record b hp dir).
assert(Pieces:forall c l,directory_read_piece b hp dir parts need zones c l ->segment_apart p k c l).
{ intros c l J;pose proof(Read c l (necessary_piece _ _ _ _ _ _ _ _ _ _ Alt J))as Gap;unfold away_from,segment_apart in *;tauto. }
assert(Lim:resident_reads b need area)by(intros ad R;exact(Lists ad(R _ _ _ Alt))).
assert(New:catalog_directory b hp dir(join_region parts X)need(common_list_zones zones(fun _ _=>area))).
{ apply widen_catalog;[exact(resident_directory b hp dir parts need zones area Mini Lim)| |].
- intros c l(-> & ->);lia.
- intros c l Piece d j(-> & ->);exact(Pieces c l(or_introl Piece)). }
assert(Ret:forall c l,catalog_protected_region parts records zones c l ->
catalog_protected_region(join_region parts X)need(common_list_zones zones(fun _ _=>area))c l).
{ intros c l(C & A & Z);apply reshaped_region;split;[exact C|split];intros ad;[intros R;apply A|intros j u v R;apply Z];exact(R _ _ _ D). }
assert(Protected:catalog_protected_region(join_region parts X)need(common_list_zones zones(fun _ _=>area))p k).
{ split;[exists p,k;split;[right;split;reflexivity|split;lia]|split].
- intros ad R;pose proof(Pieces ad 40(or_intror(or_introl(conj R eq_refl))));unfold segment_apart in *;lia.
- intros ad j q len R (_ & (u & w & Ar & Lu & Hu));unfold area,away_from,segment_apart in *;lia. }
split;[exact T|exists hp,(join_region parts X),need,(common_list_zones zones(fun _ _=>area)),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l Q;exact(Ret c l (Sep r I c l Q)).
- intros c l Q;exact(Ret c l (Safe c l Q)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I ((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _ (Z ad j q n0 (I _ _ _ D) Q) Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M & warm & W & Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd & Rgap);split;[exact Rd|].
intros c l Q;exact(Ret c l (Rgap c l Q)).
Qed.

Theorem prior_seed_apart (t en b:S) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws (p0:word 64)(k0:N):
let retained:=fun p k=>seed p k \/(p=p0 /\k=k0) in
88<=w2n p0 ->24<=k0 ->w2n p0+k0<=w2n tx ->
history_reads_within b dir (away_from p0 k0) ->
named_storage_window b dir buf tx (fun p k=>p=p0 /\k=k0) ->
history_seed_rows item seed (w2n packet+96) t en bs pl rows n bo arr tx log buf msg fence first ->
state_frame b=state_frame en ->live_cache en ws item ->
history_source_publication t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_bands bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
cache_read_layout en dir ->history_scan_limits en dir tx ->
named_storage_window b dir buf tx (scan_high_arrays (history_cut arr) item) ->scan_index_separation b bs ->
transaction_fields_after_record b tx ->named_storage_index_covered b X ->
account_scan_workspace b bs tx buf arr msg owns X ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv X origin b hp registry regions packet /\accounts_inv b hp dir registry regions X /\
private_storage_apart registry regions records zones /\
forall p len,retained p len ->
(forall c k,regions c k ->segment_apart p len c k) /\
forall ad r,registry ad r ->
(forall c k,instance_segments r c k ->segment_apart p len c k) /\segment_apart p len ad 24) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
exists Y,(forall p k,retained p k ->Y p k) /\
window_scan_state (fun p k=>scan_high_arrays (history_cut arr) item p k \/(p=p0 /\k=k0)) b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns Y /\
account_scan_workspace b bs tx buf arr msg owns Y.
Proof.
intros retained Low0 Width0 Bound0 Limit0 Extra Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work
(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q &
(Heat & (origin & registry & regions & Group & Accounts & Private & Away) & Named) & IX).
pose proof(ordered_transaction_read_pointer b bs tx msg fence first owns tx Runtime Name (N.le_refl _))as ReadBound.
exists (fun p len=>X p len \/retained p len).
refine(conj (fun _ _ H0=>or_intror H0) (conj _ (history_seed_workspace b bs tx buf arr msg owns X retained Work))).
refine(conj _ (conj _ (conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R c l Seg.
destruct(Span h r H0 Key R c l Seg)as(U & V0 & G0 & Gap).
refine(conj U(conj V0(conj G0 _))).
intros p k [Y|Y];[exact(Gap p k Y)|exact(proj2(proj2(proj2(Extra h r H0 Key R c l Seg)))p k Y)]. }
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj (conj Heat(conj _ Named)) IX).
exists b,registry,regions;refine(conj (history_seed_group b origin hp registry regions packet X retained Group _) (conj _ Private)).
- intros p len Part.
pose proof(Away p len Part)as Clear.
destruct Part as[Part|[-> ->]].
2:{ destruct Runtime as(h & _ & _ & _ & Pt & _ & _ & _ & Tf & Fm & Mf & Fh & _).
assert(h=hp)by(unfold heap_ptr_at in A,Pt;rewrite A in Pt;now injection Pt);subst h.
refine(conj Low0(conj Width0(conj _ Clear)));lia. }
destruct(history_seed_span t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low & Width & Bound & _).
exact(conj Low(conj Width(conj (Bound hp A)Clear))).
- refine(history_seed_accounts b hp dir registry regions X retained Accounts _).
intros parts0 c k Piece p len [Part|[-> ->]].
+ exact(history_seed_directory t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws
Seed Frame Live Cache Limits Order hp parts0 c k Piece p len Part).
+ destruct Limit0 as(top & ps & rs & zs & Catalog & Limit & _).
refine(Limit c k _).
refine(directory_read_piece_origin b b top hp dir ps parts0 rs zs Catalog _ c k (or_introl Piece)).
intros;reflexivity.
Qed.
End Qz36e9.

Module Qz36ea.
Import Qz2b8b Qz268e.
Import Qz1a20.
Import Qz50.
Import Qz1a38.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzd6b Qzc2d Qz1cba Qz268e Qz13e7 Qz13e5 Qzd62 Qz266e Qzdb Qz3 Qz2f5 Qz161 Qzd68 Qz46 Qz2671 Qz17 Qz2b89 Qz19d Qz7e Qz2b8c Qz2b8b Qz1a27 Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz1a40 Qz26ba Qz211a Qz19ae Qz5f4 Qz1175.
Import Qz36c9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2b8e Qz2b77 Qz2692 Qz164a Qz164e Qz1a29 Qz1a3f Qz162.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2b8f Qz9f7 Qz2b8b.

Import Qz35d3 Qz35d4 Qzd6b Qz4b Qz19d1 Qz2a54 Qz26b7.
Import Qz35d5 Qz35da Qz2b91 Qz2b8c Qz2b93 Qz2b73 Qz2ba7 Qz3491 Qz2b8d Qz34ab Qz35d2 Qz35ce Qz1654 Qz19b1 Qz36e9.

Import Qz6b5 Qzdb Qz2a9d Qzc30 Qz3144 Qz2ba3 Qz1a0e Qz5 Qz2a19 Qz2672 Qz6b0 Qz1444 Qz314f Qz3145 Qzefa.
Import Qz2b90 Qz1a0b Qz1a33 Qz1a29 Qz1a40 Qz1a3f Qz2b68 Qz14e9 Qz175c Qzf0b Qz9fd.
Import Qz14be.
Import Qz1a25.
Open Scope N_scope.

(* The block words that hold table pointers. The two words between them are
   counters, which later requests are free to change. *)
Definition block_cell_used i:=i<=48 \/i=72.
Lemma block_rows_used spec:List.In spec block_rows ->block_cell_used(record_offset spec).
Proof. unfold block_cell_used,block_rows;cbn;intros J;repeat(destruct J as[<-|J];[cbn;lia|]);destruct J. Qed.
Lemma saved_rows_snapshot {F}(z sys:state 64 F)bs tx h rows:
List.Forall2(represents_block_row z bs)(block_rows++[account_index_table])rows ->
(forall r,List.In r rows ->instance_ready z h r) ->
(forall i,block_cell_used i ->gas_cell sys bs i=gas_cell z bs i) ->
(forall r,List.In r rows ->owns_kept(instance_segments r)z sys) ->
account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|exact(block_rows_used spec J)]|].
destruct(source_forall2_left _ _ _ Rows spec (in_or_app _ _ _(or_introl J)))
as(q & I & (_ & Field) & _).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(unchanged_row_header_identity origin z hp h r q
(fresh_instance_is_reusable origin hp r R)
(fresh_instance_is_reusable z h q(Ready q I))(eq_sym Addr) _).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(source_forall2_left _ _ _ Rows account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(gas_cell z bs 72=panSem.Word(table_address q))in Field.
rewrite Slot,Field in Name by(now right);injection Name as Addr.
assert(r=q).
{ refine(unchanged_row_header_identity z sys h hp q r
(fresh_instance_is_reusable z h q(Ready q I))
R (eq_sym Addr) _).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q (fresh_instance_is_reusable z h q(Ready q I)) Field b len Seg Early).
Qed.

(* The saved scan of an earlier builder, without any order between its
   frontier and the tables installed in block storage. *)
Definition saved_scan_apart (sys:S) bs (arr:word 64) item (last:S) hp dir origin packet registry regions records zones X :=
exists ws pl msg,
xgroup_inv X origin last hp registry regions packet /\
accounts_inv last hp dir registry regions X /\
private_storage_apart registry regions records zones /\
scan_cache_data last ws bs pl msg X item /\
X (n2w 88)(w2n arr+128-88) /\
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\
(forall top,heap_ptr_at sys top ->w2n hp<=w2n top) /\
memaddrs sys=memaddrs last /\be sys=be last /\
owns_kept (scan_private last hp dir registry regions X) last sys.

Lemma saved_scan_forgets_order sys bs arr item last hp dir origin packet registry regions records zones X:
saved_scan sys bs arr item last hp dir origin packet registry regions records zones X ->
saved_scan_apart sys bs arr item last hp dir origin packet registry regions records zones X.
Proof.
intros(ws & pl & msg & A & B & C & D & E & F & _ & G);exists ws,pl,msg.
exact(conj A(conj B(conj C(conj D(conj E(conj F G)))))).
Qed.

(* Every segment of an installed table, its arrays included, stays clear of
   what the next builder may read or rewrite. *)
Definition installed_apart (t:S) (arr buf:word 64) (P:word 64->N->Prop) q :=
(forall c len,instance_segments q c len ->
w2n arr+128<=w2n c /\w2n buf+64<=w2n c /\history_read_seed t (bounded_reads (away_from c len))) /\
apart_from P q /\
forall h ix,heap_ptr_at t h ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready t h ix ->apart_from(instance_segments ix)q.

(* The tables installed by all earlier merges, as of the last of them. *)
Definition merge_registry (t:S) bs arr (extra:word 64->N->Prop) (Inner:table_instance->Prop) :=
exists (z:S) h rows peers oldOwn oldTx,
top_state z h oldOwn bs oldTx arr rows peers /\
oldOwn (n2w 88:word 64)(w2n bs+80-88) /\(forall b k,extra b k ->oldOwn b k) /\
(forall later:word 64,w2n h<=w2n later ->prior_block_inners z h bs later rows peers) /\
(forall top,heap_ptr_at t top ->w2n h<=w2n top) /\
memaddrs t=memaddrs z /\be t=be z /\
(forall i,block_cell_used i ->gas_cell t bs i=gas_cell z bs i) /\
(forall q,List.In q(rows++peers) ->instance_ready z h q ->owns_kept(instance_segments q)z t) /\
forall q,List.In q peers ->table_bytes q=32 ->instance_ready z h q ->block_target z bs (table_address q) ->Inner q.

(* All that a later scan asks about the saved one, besides its private
   memory. No clause mentions the message that scan was running for. *)
Definition saved_scan_facts (last sys:S) hp dir bs arr buf records zones (X:word 64->N->Prop) :=
exists parts,X buf 64 /\account_index_tables_covered last bs X /\named_builder_indices_apart last /\
(forall ix,FLOOKUP(globals last)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready last hp ix ->apart_from(fun p len=>p=buf /\len=64)ix) /\
catalog_directory last hp dir parts records zones /\
carries_residents last sys dir /\builder_index_origin last sys /\storage_index_origin last sys /\
(exists st,FLOOKUP(globals last)(builder_index_name true)=Some(ValWord(table_address st)) /\
table_bytes st=60 /\catalog_instance last hp parts records zones st) /\
(forall bound,heap_ptr_at sys bound ->storage_cache_header sys bs ->saved_storage sys bs bound arr X).

Lemma saved_sources_facts last sys hp dir packet bs arr buf records zones X:
saved_scan_sources last sys hp dir packet bs arr buf records zones X ->
saved_scan_facts last sys hp dir bs arr buf records zones X.
Proof.
intros(pl & rows & n & bo & tx & log & cell & floor & stop & msg & fence & first & parts &
((Runtime & _) & _ & (Pair & _) & _) & (_ & Buf & _ & Cover & _) & Cat & Protect & Carry & Origin & Layout & _ & Same & Named & Stored).
exists parts;refine(conj Buf(conj Cover(conj Pair(conj _(conj Cat(conj Carry(conj Origin(conj(same_storage_origin last sys bs Layout Same)(conj Named Stored))))))))).
intros ix Key I.
pose proof(proj1 Cat)as H.
destruct Runtime as(h & old & fresh & warm & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _ & Group & _).
unfold heap_ptr_at in P,H;rewrite H in P;injection P as <-.
exact(proj2(proj2(Protect hp old fresh ix H Bl Tr
(fun r J=>proj1(proj1 Group r (in_or_app _ _ _ (or_introl J)))) Key I))).
Qed.

Definition private_archive (t:S) bs arr :=
exists ws item buf last hp dir origin packet registry regions records zones X,
live_cache t ws item /\FLOOKUP(globals t)builder_key=Some(ValWord buf) /\
storage_cache_header t bs /\
saved_scan_apart t bs arr item last hp dir origin packet registry regions records zones X /\
saved_scan_facts last t hp dir bs arr buf records zones X /\
(forall top,heap_ptr_at t top ->clear_scan t bs top arr (scan_private last hp dir registry regions X)) /\
merge_registry t bs arr (upper_cache bs item)
(installed_apart t arr buf (scan_private last hp dir registry regions X)).

(* The archive keeps the packet of the last scan apart as well. *)
Definition merge_archive (t:S) bs arr :=
exists ws item buf last hp dir origin packet registry regions records zones X,
live_cache t ws item /\FLOOKUP(globals t)builder_key=Some(ValWord buf) /\
storage_cache_header t bs /\
saved_scan_apart t bs arr item last hp dir origin packet registry regions records zones X /\
saved_scan_facts last t hp dir bs arr buf records zones X /\
(forall top,heap_ptr_at t top ->clear_scan t bs top arr (scan_reserved last hp dir registry regions X packet)) /\
merge_registry t bs arr (upper_cache bs item)
(installed_apart t arr buf (scan_reserved last hp dir registry regions X packet)).

(* A later requirement on the installed tables can replace an earlier one. *)
Lemma merge_registry_mono (t:S) bs arr (extra more:word 64->N->Prop) (Inner Outer:table_instance->Prop):
(forall b k,more b k ->extra b k) ->(forall q,Inner q ->Outer q) ->
merge_registry t bs arr extra Inner ->merge_registry t bs arr more Outer.
Proof.
intros Less Imp(z & h & rows & peers & own & tx & Top & Prefix & More & Inners & Grow & Dom & Byte & Slots & Kept & Each).
exists z,h,rows,peers,own,tx.
refine(conj Top(conj Prefix(conj (fun b k E=>More b k(Less b k E))(conj Inners(conj Grow(conj Dom(conj Byte(conj Slots(conj Kept _))))))))).
intros q I W R T;exact(Imp q(Each q I W R T)).
Qed.

Lemma merge_archive_private (t:S) bs arr:merge_archive t bs arr ->private_archive t bs arr.
Proof.
intros(ws & item & buf & last & hp & dir & origin & packet & registry & regions & records & zones & X & Live & Key & Head & Saved & Facts & Clear & Reg).
exists ws,item,buf,last,hp,dir,origin,packet,registry,regions,records,zones,X.
refine(conj Live(conj Key(conj Head(conj Saved(conj Facts(conj _ _)))))).
- intros top H;destruct Saved as(w & p & m & _ & Ac & _);exact(reserved_clear_private _ _ _ _ _ _ _ _ _ _ _ Ac(Clear top H)).
- refine(merge_registry_mono t bs arr _ _ _ _ (fun _ _ J=>J) _ Reg).
intros q(A & B & C);exact(conj A(conj(fun p k c l J Seg=>B p k c l(or_introl J)Seg)C)).
Qed.

(* The registry itself moves over any step that keeps its words. *)
Lemma merge_registry_step (s t:S) bs arr extra Inner:
merge_registry s bs arr extra Inner ->
(forall h,heap_ptr_at t h ->exists h0,heap_ptr_at s h0 /\w2n h0<=w2n h) ->
memaddrs t=memaddrs s ->be t=be s ->(forall i,block_cell_used i ->gas_cell t bs i=gas_cell s bs i) ->
(forall (z:S) h rows peers own tx,top_state z h own bs tx arr rows peers ->
(forall top,heap_ptr_at s top ->w2n h<=w2n top) ->
forall q,List.In q(rows++peers) ->instance_ready z h q ->owns_kept(instance_segments q)s t) ->
merge_registry t bs arr extra Inner.
Proof.
intros(z & h & rows & peers & own & tx & Top & Prefix & More & Inners & Grow & Dom & Byte & Slots & Kept & Each) Move D B Same Step.
exists z,h,rows,peers,own,tx.
refine(conj Top(conj Prefix(conj More(conj Inners(conj _(conj (eq_trans D Dom)(conj (eq_trans B Byte)(conj _(conj _ Each))))))))).
- intros top P;destruct(Move top P)as(h0 & P0 & Le);exact(N.le_trans _ _ _(Grow h0 P0)Le).
- intros i Small;exact(eq_trans(Same i Small)(Slots i Small)).
- intros q I R c len a Seg W;exact(eq_trans(Step z h rows peers own tx Top Grow q I R c len a Seg W)(Kept q I R c len a Seg W)).
Qed.
End Qz36ea.

Module Qz36eb.
Import Qz1a0c Qz1a0e Qz1a29.
Import Qz35d5 Qz36c9 Qz35ce.
Import Qz36ca.
Import Qz1a33 Qz1a34.
Import Qz1444.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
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

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz34cd Qz1c8 Qz797 Qz3497 Qz1822.


Import Qz35da Qz21b1 Qzefa Qz36ea Qz36c9 Qz3498 Qz2b93.
(* Select only the inner storage tables actually installed at the last
   merge. The membership test does not depend on the next transaction. *)
Definition archived_registry (sys:S) bs arr prev hp registry regions P :=
exists last dir origin packet records zones X,
saved_scan_apart sys bs arr prev last hp dir origin packet registry regions records zones X /\
P=scan_private last hp dir registry regions X /\
forall top,heap_ptr_at sys top ->clear_scan sys bs top arr (scan_reserved last hp dir registry regions X packet).

Definition scan_archive (sys:S) bs arr buf v prev (Inner:table_instance->Prop) hp registry regions P :=
FLOOKUP(globals sys)builder_key=Some(ValWord buf) /\
(forall top,heap_ptr_at sys top ->exists ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) /\instance_ready sys top ix) /\
archived_registry sys bs arr prev hp registry regions P /\
live_cache sys v prev /\
merge_registry sys bs arr (upper_cache bs prev) Inner /\
(forall q,Inner q ->installed_apart sys arr buf P q /\
forall tx,(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->target_clear sys bs tx arr q) /\
named_builder_indices_apart sys /\
archived_index sys bs arr buf /\
forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->apart_from(instance_segments ix)prev.

Theorem select_scan_archive (sys:S) bs arr buf:
merge_archive sys bs arr ->FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
exists v prev Inner hp registry regions P,scan_archive sys bs arr buf v prev Inner hp registry regions P.
Proof.
intros (v & prev & buf0 & last & hp & dir & origin & packet & registry & regions & records & zones & X &
Live & Key & Header & Saved & Facts & Clear & Reg) B.
rewrite B in Key;injection Key as <-.
pose proof Reg as(z & h0 & previous & prior & oldOwn & oldTx & Top & Prefix & More & Prior & Floor & Dom & Byte & Slots & Kept & Each).
set(Inner:=fun q=>List.In q prior /\table_bytes q=32 /\instance_ready z h0 q /\block_target z bs(table_address q)).
exists v,prev,Inner,hp,registry,regions,(scan_private last hp dir registry regions X).
split;[exact B|split].
{ intros top Ptr;destruct Facts as(parts & _ & _ & _ & _ & _ & _ & _ & _ & _ & Storage).
destruct(Storage top Ptr Header)as(ix & Nm & _ & R & _);exists ix;auto. }
split.
{ exists last,dir,origin,packet,records,zones,X;exact(conj Saved(conj eq_refl Clear)). }
split;[exact Live|split].
- exists z,h0,previous,prior,oldOwn,oldTx.
refine(conj Top(conj Prefix(conj More(conj Prior(conj Floor(conj Dom(conj Byte(conj Slots(conj Kept _))))))))).
intros q I W R T;exact(conj I(conj W(conj R T))).
- split.
+ intros q(I & W & R & T);split.
* destruct(Each q I W R T)as(Pos & Apart & Other).
refine(conj Pos(conj _ Other)).
intros p l c k Part Seg;exact(Apart p l c k (or_introl Part) Seg).
* intros tx Limit.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & _).
pose proof(saved_rows_snapshot z sys bs tx h0 previous Rows Ready Slots
(fun r J=>Kept r(in_or_app _ _ _(or_introl J))(Ready r J)))as Seed.
pose proof Live as(h & H & _).
exact(saved_target_clear z sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Prefix Live More
(N.le_trans _ _ _ (Floor h H)(Limit h H))Seed I R).
+ split.
{ destruct Facts as(parts & _ & _ & Pair & _ & _ & _ & Ac & St & _).
exact(builder_pair_from_origins last sys Ac St Pair). }
split.
{ intros h ix H Name Ready.
destruct Facts as(parts & _ & _ & _ & Buf & Cat & _ & _ & St & _ & Storage).
destruct(Storage h H Header)as(st & K & _ & Good & Clear0 & Low & _).
assert(ix=st).
{ refine(reusable_address_unique sys h h ix st (fresh_instance_is_reusable sys h ix Ready)
(fresh_instance_is_reusable sys h st Good) _);rewrite Name in K;now injection K. }
subst st;refine(conj Clear0(conj Low _)).
destruct(St h ix H Name Ready)as(top & Pt & Nm & R).
pose proof(proj1 Cat)as P;unfold heap_ptr_at in Pt,P;rewrite P in Pt;injection Pt as <-.
exact(Buf ix Nm R). }
intros h ix H Name Ready.
destruct Facts as(parts & _ & _ & _ & _ & _ & _ & _ & _ & _ & Storage).
destruct(Storage h H Header)as(st & K & _ & Good & (_ & _ & (w & item & Other & Gap) & _) & _).
destruct(live_cache_unique sys v prev w item Live Other)as(_ & ->).
assert(ix=st).
{ refine(reusable_address_unique sys h h ix st (fresh_instance_is_reusable sys h ix Ready)
(fresh_instance_is_reusable sys h st Good) _);rewrite Name in K;now injection K. }
subst ix;intros p k c l Seg Part;destruct(Gap c l p k Part Seg);[now right|now left].
Qed.

Definition scan_archive_segments (Inner:table_instance->Prop) c l :=
exists q,Inner q /\instance_segments q c l.

(* Storage index rows have the same descriptor if the header is untouched.
   There is no need to assume that the full backing arrays were framed. *)
Lemma scan_storage_origin (s t:S) h:
heap_ptr_at s h ->
(exists ix,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\instance_ready s h ix) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall p,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord p) ->unchanged_index_header s t p) ->
storage_index_origin s t.
Proof.
intros Ptr (ix & Name & R) Key Keep top q P N Q.
rewrite Key,Name in N;injection N as Eq.
pose proof(unchanged_row_header_identity s t h top ix q
(fresh_instance_is_reusable s h ix R)(fresh_instance_is_reusable t top q Q)(eq_sym Eq)(Keep _ Name))as E.
subst q;exists h;auto.
Qed.
End Qz36eb.

Module Qz36ec.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.


Import Qz2b8a Qz2b73 Qz2ba7 Qz1550 Qz2b67 Qz2b72.

Import Qz2b96 Qz2b66 Qz1430 Qz19e4 Qz1431.

Import Qz2ba8 Qz2b95 Qz17.


Import Qz35bb Qz9f7 Qz1a20.

(* Frame only the directory reads and the account index. Other tables
   may be updated between the transaction entry and incorporation. *)
Definition scan_directory_frame (s t:S) dir :=
exists hp ps rs zs ix,
catalog_directory s hp dir ps rs zs /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) /\
instance_ready s hp ix /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
forall c l,directory_read_piece s hp dir ps rs zs c l \/instance_segments ix c l ->
forall a,contained_word c l a ->memory t a=memory s a.

Lemma scan_directory_transport (s t:S) dir tx top:
scan_directory_frame s t dir ->
mapped s ->heap_ptr_at t top ->(forall hp,heap_ptr_at s hp ->w2n hp<=w2n tx) ->
w2n tx<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
builder_index_origin s t /\
forall area,history_read_seed s (bounded_reads area) ->history_reads_within t dir (bounded_reads area tx).
Proof.
intros(hp & ps & rs & zs & ix & D & Name & Ready & A & I & Keep) M Ptr Limit Post Dom Byte.
pose proof(Limit hp(proj1 D))as End.
assert(Grow:w2n hp<=w2n top)by lia.
split.
- intros h r P R N.
assert(New:instance_ready t top ix).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes ix)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len (or_intror Seg) a Inside). }
rewrite I,Name in N;injection N as Same.
pose proof(reusable_address_unique t top h ix r (fresh_instance_is_reusable t top ix New)
(fresh_instance_is_reusable t h r R) Same)as E;subst r.
exists hp;exact(conj(proj1 D)(conj Ready Name)).
- intros area Seed.
destruct(area_reads_step s t dir _ hp top ps rs zs ix (Seed hp dir(proj1 D)(proj1(proj2 D)))
D Name Ready M Ptr Grow Dom Byte A I Keep)as(h & p & r & z & Cat & Read & Idx & Lists).
assert(Ext:forall b k,bounded_reads area hp b k ->bounded_reads area tx b k).
{ intros b k (B & G);split;[lia|exact G]. }
exists h,p,r,z;refine(conj Cat(conj _ (conj _ _))).
+ intros b k J;exact(Ext b k(Read b k J)).
+ intros q N R b k J;exact(Ext b k(Idx q N R b k J)).
+ intros ad J k;exact(resident_list_enlarge t _ _ ad _ _ Ext (Lists ad J k)).
Qed.

Import Qz14f7 Qz1443 Qz1654 Qz14e9 Qz9ec.

(* A directory witness can mention unrelated records. A read required
   by every witness is safe to reserve regardless of which witness a
   particular handler used. *)
Definition required_scan_read (s:S) dir c l :=
forall hp ps rs zs index,catalog_directory s hp dir ps rs zs ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->
directory_read_piece s hp dir ps rs zs c l \/instance_segments index c l.

Lemma required_scan_read_in (s:S) dir hp ps rs zs index c l:
catalog_directory s hp dir ps rs zs ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->
directory_read_piece s hp dir ps (necessary_record s hp dir) zs c l \/instance_segments index c l ->
required_scan_read s dir c l.
Proof.
intros D Name Ready Piece top p r z ix Cat N R.
pose proof(proj1 D)as H;pose proof(proj1 Cat)as T;unfold heap_ptr_at in H,T;rewrite H in T;injection T as <-.
destruct Piece as[J|J].
- left;exact(necessary_piece _ _ _ _ _ _ _ _ _ _ Cat J).
- right;assert(index=ix).
{ refine(reusable_address_unique s hp hp index ix (fresh_instance_is_reusable s hp index Ready)
(fresh_instance_is_reusable s hp ix R) _);rewrite Name in N;now injection N. }
now subst ix.
Qed.

Lemma prior_directory_frame (s t:S) bo arr pl rows n bs cell dir:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
owns_kept (required_scan_read s dir) s t ->
w2n(block_key_address bs)+52<=w2n dir /\scan_directory_frame s t dir.
Proof.
intros(_ & _ & (h & log & buf & items & ix & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & N & _ & _ & R & _) &
hp & directory & ps & rs & zs & kb & low & D & _ & (Floor & _) & (Bound & _) & _ & Key & _) Name A I Keep.
pose proof(proj1 D)as P;unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
pose proof(proj1(proj2 D))as Tab;rewrite Name in Tab;injection Tab as <-.
split;[lia|].
exists hp,ps,(necessary_record s hp dir),zs,ix.
refine(conj(minimize_directory _ _ _ _ _ _ D)(conj N(conj R(conj A(conj I _))))).
intros c l Piece a In;exact(Keep c l a (required_scan_read_in _ _ _ _ _ _ _ _ _ D N R Piece) In).
Qed.
End Qz36ec.

Module Qz36ed.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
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

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35ce Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.


Import Qz36eb Qz34c8 Qz36ea Qz35d5 Qz36c9 Qz21b1 Qz36ec.

(* Retain the old registry and replace just its 96-byte packet. *)

Lemma restore_scan_registry (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
v prev hp0 registry oldRegions P initialX (Q:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
archived_registry sys bs arr prev hp0 registry oldRegions P ->
live_cache sys v prev ->
(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall c l,Q c l ->forall p k,P p k ->segment_apart c l p k) ->
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) ->
memaddrs b=memaddrs sys ->be b=be sys ->owns_kept P sys b ->
w2n msg+176<=w2n packet ->96<=w2n stop-w2n packet ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations (avoids_scan P) initialX hp0 hp packet /\
private_storage_apart registry oldRegions records zones /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv initialX origin b hp registry regions packet /\accounts_inv b hp dir registry regions initialX /\
private_storage_apart registry regions records zones /\
(forall c k,regions c k ->(c=packet /\ k=96) \/ (earlier_region tx prev c k /\(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k))) /\
forall ad r,registry ad r ->
(forall c k,instance_segments r c k ->earlier_region tx prev c k /\(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k)) /\earlier_region tx prev ad 24 /\(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 ad 24)) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix).
Proof.
intros owns (last & oldDir & prior & oldPacket & records0 & zones0 & oldX &
(ws & pl0 & msg0 & Old & Accounts & _ & _ & _ & Name & Grow & Dom0 & Byte0 & Keep0) & -> & Clear)
Live Limit Apart DirName Dom1 Byte1 Keep1 Room Size
(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & E & F1 & G & H & J & K & M & N1 & O & Q1 & R & T & V & W &
(Heat & Reserve & Private & Named) & IX).
rewrite DirName in Name;injection Name as <-.
pose proof Live as(top & Ptr0 & _).
pose proof(Grow top Ptr0)as Low;pose proof(Limit top Ptr0)as End.
destruct(Clear top Ptr0)as(Spans & _ & (w & item & Other & Gap) & _).
destruct(live_cache_unique sys v prev w item Live Other)as(_ & ->).
assert(Earlier:forall p k,registry_segments registry oldRegions p k ->
earlier_region tx prev p k /\(forall c l,Q c l ->segment_apart c l p k)).
{ intros p k Seg.
assert(Seg0:scan_private last hp0 dir registry oldRegions oldX p k)by(left;exact Seg).
specialize(Spans p k (or_introl Seg0));destruct Spans as(L & S0 & U).
split;[|intros c l Part;exact(Apart c l Part p k Seg0)].
unfold earlier_region;split;[lia|split;[lia|split;[lia|]]].
intros c l Part;destruct(Gap c l p k Part (or_introl Seg0));[now right|now left]. }
assert(Cells:forall a,registry_cells registry oldRegions a ->memory b a=memory last a).
{ intros a Cell;destruct(registry_cell_segment _ _ _ Cell)as(p & k & J0 & In).
exact(eq_trans(Keep1 p k a (or_introl J0) In)(Keep0 p k a (or_introl J0) In)). }
pose proof(eq_trans Dom1 Dom0)as Dom;pose proof(eq_trans Byte1 Byte0)as Byte.
assert(Dir:forall c k,directory_table_piece last hp0 dir 20 24 (prot_regions registry oldRegions oldX) c k ->
forall a,contained_word c k a ->memory b a=memory last a).
{ intros c k J0 a In;exact(eq_trans(Keep1 c k a (or_intror J0) In)(Keep0 c k a (or_intror J0) In)). }

split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj (conj Heat(conj _ Named)) IX).
destruct Runtime as(h & os & fs & wm & Ptr & Align & Bound & _ & Tx & Fence & _ & _ & _ & _ & _ & _ & _ & _ & _ & Span).
assert(h=hp)by(unfold heap_ptr_at in A,Ptr;rewrite A in Ptr;now injection Ptr);subst h.
destruct(Span packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))as(_ & _ & Top).
assert(New:w2n hp0<=w2n packet)by lia.
assert(Fit:w2n packet+96<=w2n hp)by lia.
exists b,registry,(rebound_regions oldRegions packet).
refine(conj _ (conj _ (conj _ _))).
- exact(rebind_registry last b hp0 hp registry oldRegions oldPacket packet initialX
(conj(proj1(proj1 Old))(proj2 Old)) New Fit A Align Bound Dom Byte Cells
(registry_rebind_separated prior last oldX hp0 hp registry oldRegions oldPacket packet initialX dir Old Reserve)).
- exact(accounts_rebind last b hp0 hp dir registry oldRegions oldX packet initialX Accounts Reserve New Fit Dom Byte (proj1(proj2 B)) Dir).
- refine(registry_rebind_private prior last oldX hp0 registry oldRegions oldPacket packet records zones records zones Old Private _ _ _).
+ intros;now left.
+ intros;now left.
+ destruct(proj2(proj1 Heat))as(Record & List);split.
* intros ad I;specialize(Record ad I);unfold segment_apart in *;lia.
* intros ad i p len I L;specialize(List ad i p len I L);unfold segment_apart in *;lia.
- split.
+ intros c k [(Old0 & Ne)|Packet];[right;exact(Earlier c k (or_introl(conj Old0 Ne)))|now left].
+ intros ad r I;split.
* intros c k Seg;apply Earlier;right;exists ad,r;exact(conj I(or_intror Seg)).
* apply Earlier;right;exists ad,r;exact(conj I(or_introl(conj eq_refl eq_refl))).
Qed.
End Qz36ed.

Module Qz36ee.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.


Import Qz2b8a Qz2b73 Qz2ba7 Qz1550 Qz2b67 Qz2b72.

Import Qz2b96 Qz2b66 Qz1430 Qz19e4 Qz1431.


Import Qz2ba8 Qz2b97 Qz32a9 Qz32ba.
Import Qz3262 Qz30f3.

(* Transfer the old cache gap only for real directory reads and live lists.
   Both are below the transaction record, even if the cache has moved. *)
Lemma scan_entry_layout (sys s b:S)dir tx top index old prev:
state_frame b=state_frame s ->heap_ptr_at b top ->
FLOOKUP(globals b)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready b top index ->
history_reads_within s dir (bounded_reads (outside_cache sys) tx) ->
live_cache sys old prev ->
(forall w q,live_cache s w q ->cache_separation_step tx prev q) ->
builder_cache_layout s dir /\history_scan_limits s dir tx.
Proof.
intros Frame Ptr Name Ready Area Old Step.
change(heap_ptr_at(state_frame b)top)in Ptr.
change(FLOOKUP(globals(state_frame b))(builder_index_name false)=Some(ValWord(table_address index)))in Name.
change(instance_ready(state_frame b)top index)in Ready.
rewrite Frame in Ptr,Name,Ready.
change(heap_ptr_at s top)in Ptr.
pose proof Area as(h & ps & rs & zs & D & Read & Idx & Lists).
pose proof(proj1 D)as Hp;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
pose proof(resident_directory s h dir ps rs zs _ D Lists)as Zones.
split;split.
- exists h,ps,rs,zs,index;refine(conj D(conj Name(conj Ready _))).
intros v q Live p k [J|J].
+ pose proof(directory_piece_bounds s h dir ps rs zs D p k J)as(Low & Width & _).
destruct(Read p k J)as(End & Gap).
exact(Step v q Live p k Low ltac:(lia) End (Gap old prev Old)).
+ change(instance_ready s h index)in Ready.
pose proof(inner_segment_span s h index p k (fresh_instance_is_reusable s h index Ready) J)as(Low & Width & _).
pose proof(proj1 Ready)as Base;unfold sourceBase in Base.
destruct(Idx index Name Ready p k J)as(End & Gap).
exact(Step v q Live p k ltac:(lia) ltac:(lia) End (Gap old prev Old)).
- exists h,ps,rs,(live_zones(common_list_zones zs (fun _ _=>bounded_reads (outside_cache sys) tx))).
split;[exact(retain_live_zones s h dir ps rs _ Zones)|].
intros v q Live c k Seg ad j p n Known [[Z (a & len & (Bound & Gap) & Lo & Hi)] Size].
destruct Zones as(_ & _ & _ & Bounds & _ & [_ _ Cov _ _ _]).
destruct(Cov ad j p n Known (conj Z (ex_intro _ a (ex_intro _ len (conj (conj Bound Gap) (conj Lo Hi))))))as(x & m & R & L & U).
destruct(Bounds x m R)as(Low & _).
refine(Step v q Live p n ltac:(lia) Size ltac:(lia) _ c k Seg).
intros y l J;destruct(Gap old prev Old y l J);unfold segment_apart;lia.
- exact(bounded_read_limit s dir tx _ Area).
- exists h,ps,rs,(common_list_zones zs (fun _ _=>bounded_reads (outside_cache sys) tx)).
split;[exact Zones|].
intros ad j p n Known [_ (a & len & (Bound & _) & Lo & Hi)];left;lia.
Qed.
End Qz36ee.

Module Qz36ef.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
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

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz34cd Qz2b93 Qz21b1 Qz1c8 Qz797 Qz3498 Qz3497 Qz1822 Qz36ea.

Theorem registry_prior_from_snapshot (sys build mid s:S) bs tx arr next sources w prev Inner:
live_cache sys w prev ->merge_registry sys bs arr (upper_cache bs prev) Inner ->(exists h,heap_ptr_at sys h /\w2n h<=w2n tx) ->
memaddrs s=memaddrs sys ->be s=be sys ->
w2n bs+72<=w2n arr ->
block_scan_snapshot build mid bs ->history_stable_rows mid s bs tx sources ->
mark_step build s bs tx ->history_cache_origin sys tx arr next ->account_snapshot sys build bs tx ->(forall q,Inner q ->target_clear sys bs tx arr q ->owns_kept(instance_segments q)sys s) ->history_prior_at_merge s bs tx arr next.
Proof.
intros Live (z & h0 & previous & prior & oldOwn & oldTx & Top & Prefix & More & Prior & Floor & Dom & Byte & Slots & Kept & Each)
(hp & Ptr & Bound) Same Endian Order StableB St MarkStep Cache FromSys Carry.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & (Group & _) & _ & _ & Bounds & _).
pose proof(w2n_lt arr)as Cap.
pose proof(w2n_lt h0)as CapTop.
pose proof(saved_rows_snapshot z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
pose proof(block_snapshot_trans build mid s bs StableB
(storage_scan_snapshot mid s bs tx sources ltac:(lia) St))as Snapshot.
pose proof(account_snapshot_trans z build s bs tx
(account_snapshot_trans z sys build bs tx Seed FromSys)(conj Snapshot MarkStep))as Whole.
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(source_forall2_left _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))
as(br & Ib & (_ & Field) & _).
pose proof(proj1(proj1 Whole spec J z h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl)))as Final.
pose proof(N.le_trans _ _ _ (Floor hp Ptr) Bound)as End.
specialize(Prior tx End).
pose proof(saved_target_clear z sys h0 oldOwn bs oldTx arr previous prior tx w prev)as GuardAll.
assert(Guard:forall q,List.In q prior ->instance_ready z h0 q ->target_clear sys bs tx arr q).
{ intros q I R;exact(GuardAll q Top Prefix Live More End Seed I R). }
exists z,h0,previous,prior,oldTx,oldOwn.
refine(conj Top(conj Prefix(conj End(conj Prior(conj (eq_trans Final(eq_sym Field))
(conj (eq_trans Same Dom)
(conj (eq_trans Endian Byte)(conj _(conj _(conj _ _)))))))))).
- intros outer I Name.
exact(proj2(proj1 Whole spec J z h0 outer(Ready outer I)Name(fun _ _ _ _ _=>eq_refl))).
- intros q I Width ReadyQ Target b k a Seg Cell.
exact(eq_trans(Carry q (Each q I Width ReadyQ Target) (Guard q I ReadyQ) b k a Seg Cell)
(Kept q (in_or_app _ _ _(or_intror I)) ReadyQ b k a Seg Cell)).
- intros q I R b k c len High Seg.
pose proof R as(Base & _ & Stride & Contents).
destruct(table_contents_segments z h0 _ _ _ _ Contents Base Stride c len Seg)as(Beg & Size & Fit).
destruct(N.lt_ge_cases (w2n b)(w2n tx))as[Early|Late];[|right;lia].
destruct(Guard q I R)as(_ & _ & (w0 & prev0 & Live0 & Away) & _).
destruct(Cache w0 prev0 Live0)as(item & Step & FromMid).
enough(Clear:segment_apart c len b k)by(destruct Clear as[C|C];[now right|now left]).
refine(Step c len Beg ltac:(lia) ltac:(lia) _ b k (FromMid b k High Early)).
intros p l Piece;destruct(Away p l c len Piece Seg)as[C|C];[now right|now left].
- intros h old O D r I b k Seg;destruct(N.lt_ge_cases (w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(account_snapshot_segments z s bs tx h0 previous Rows Ready Whole h old O D r I b k Seg Early).
Qed.

Theorem registry_prior_at_merge (sys build mid s:S) bs tx arr next sources w prev Inner:
live_cache sys w prev ->merge_registry sys bs arr (upper_cache bs prev) Inner ->heap_ptr_at sys tx ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_merge_tx_into_block)s ->
w2n bs+72<=w2n arr ->
block_scan_snapshot build mid bs ->history_stable_rows mid s bs tx sources ->
mark_step build s bs tx ->history_cache_origin sys tx arr next ->account_snapshot sys build bs tx ->(forall q,Inner q ->target_clear sys bs tx arr q ->owns_kept(instance_segments q)sys s) ->history_prior_at_merge s bs tx arr next.
Proof.
intros L R H P.
exact(registry_prior_from_snapshot sys build mid s bs tx arr next sources w prev Inner L R
(ex_intro _ tx(conj H(N.le_refl _))) (reached_domain _ _ _ _ P)
(Qz797.reached_byte_order _ _ _ _ P)).
Qed.

Theorem registry_rows_at_builder (sys build:S)bs tx arr extra Inner:
merge_registry sys bs arr extra Inner ->w2n arr+128<=w2n tx ->
account_snapshot sys build bs tx ->rows_at_base build bs arr.
Proof.
intros (z & h0 & previous & prior & oldOwn & oldTx & Top & Prefix & More & Prior & Floor & Dom & Byte & Slots & Kept & Each)
Order FromSys hp old Table Fresh r I b k Seg.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & (Group & _) & _ & Gap & Bounds & _ & Key & _).
pose proof(saved_rows_snapshot z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases (w2n b) (w2n tx))as[Early|Late].
- destruct(account_snapshot_segments z build bs tx h0 previous Rows Ready
(account_snapshot_trans z sys build bs tx Seed FromSys) hp old Table Fresh r I b k Seg Early)
as(q & Q & Piece).
exact(Gap q (in_or_app _ _ _(or_introl Q)) _ _ b k (conj eq_refl eq_refl) Piece).
- left;unfold receipt_region_size;lia.
Qed.
End Qz36ef.

Module Qz36f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz431 Qz4 Qz7e Qz19d Qz3 Qz5 Qz1a3 Qz5d7 Qz5d6 Qz5d8 Qz2f4 Qz1d Qz437 Qz17 Qz1a2 Qz684 Qz50 Qz2a3 Qz1ce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz9bf Qz9bd Qz9be Qz1107 Qz99a Qz9e2 Qz436 Qz9e3 Qz2f5 ProtectedGlobal Qz9c0 Qzafb Qz9bc Qz1 Qzafc.
Local Abbreviation sys:=(function_body guestFn_process_checked_system_transaction).
Import Qzfd7 Qz29d Qz99b Qz46b.

Import Qz5f5.
Definition receipt_incorporate_mark(p:prog 64):=match p with
| panLang.Call _ f []=>bool_decide(f=strlit "incorporate_tx_into_block")
| _=>false end.
Example receipt_output_cut:
forallb(cut_entry alloc_output_mark receipt_incorporate_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark receipt_incorporate_mark before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark receipt_incorporate_mark before_block_output system_incorporate_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem incorporation_after_output {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start system_incorporate_call s ->
exists out,reached Qz1d.entry_call start output_init out /\reached output_init out system_incorporate_call s.
Proof.
intros C At;destruct receipt_output_cut as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Allowed Bad At)as(q & out & Mark & Root & Tail).
pose proof(reached_selected alloc_output_mark _ _ _ _ C Root Mark)as Member.
destruct block_output_dominates_messages as(_ & _ & _ & Unique & _).
rewrite Unique in Member;destruct Member as[<-|[]];exists out;auto.
Qed.
End Qz36f0.

Module Qz36f1.
Import Qz34ba Qz34bc Qz34c2 Qz34bf Qz34c0 Qz1654.
Import Qz3145.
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

Import Qzd6b Qz2692 Qz26f8 Qz268e Qz13e5 Qzd62 Qz2a9a Qz266e Qz146a Qz3 Qzd68 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qzdfe Qz19a2 Qz60f Qz7e Qz50 Qz32e5 Qz2ba3 Qz34c1 Qz349c Qzf0b Qz5 Qz67b Qz1d Qz9ec Qz1a11 Qz26ba Qz211a Qz26b7 Qz1599 Qz1830.
Import Qz3148 Qz314d Qz1a22 Qz6b5 Qzd66 Qzefa Qz9fd Qzdb Qz6b0 Qzd6c Qz1 Qz162.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem prior_storage_from_accounts input ctxt s0 k sys scan last final ws (bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let cut:=history_cut arr in
let wanted:=system_early_catalog_cells pl bo in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\(history_stable_rows scan u bs tx sources /\mark_step scan u bs tx) /\(message_warm_order scan msg ->scan_headers u msg) /\prior_scan_state cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a))) /\index_message_separation u msg) /\index_scan_observations scan u tx wanted /\storage_outer_snapshot scan u tx in
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
forall reserve X,
window_scan_state reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace scan bs tx buf arr msg owns X ->
storage_iterator_rows scan hp0 sources X ->
runtime_tables_owning scan bs tx msg fence first(fun b n=>owns b n \/storage_iterator_segments sources b n) ->
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p) ->
scan_payload_at cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(linked_block_index bentry bs ->linked_block_index scan bs) ->
builder_rows_carry bentry bs bo arr tx buf wlo scan ->
(forall a,contained_word tx 72 a ->memory scan a=memory bentry a) ->
index_message_separation scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp0 outer sources ->
storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n bo ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
message_warm_order scan msg ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->state_frame final=state_frame last ->
(forall p k,watched p k ->X p k) ->
(forall item,scan_cache_data scan ws bs pl cut X item ->
prior_scan_context scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->
owns_kept watched scan final.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X (Reg & Window & Sep & Read & Cover) Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit Inc Context.
pose proof(storage_window_span scan dir buf tx reserve Window)as Span.
assert(HeadFloor:storage_index_header_floor scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd (table_address ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(history_source_peers scan bs tx msg fence first bo buf dir owns (storage_iterator_segments sources) Rt Span Before Hi Above)as Peers.
pose proof(history_stable_seed scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:message_warm_order scan msg ->scan_headers scan msg).
{ destruct Rt as(h & os & fs & ws0 & _ & _ & _ & _ & Bound & FM & _).
exact(scan_headers_at_mid scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:prior_scan_state cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L & w & item & W & Data & Band & High).
rewrite Name in W;injection W as <-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj (conj St(mark_step_frame scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(scan_observations_same_frame scan scan tx wanted eq_refl)(storage_outer_snapshot_start scan tx)). }
pose proof Order as(BsKey & _).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply history_cut_end;lia).
pose proof(storage_loop_watched cut input ctxt s0 k sys scan last scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo watched D Sys Path U P Key Initial
ltac:(lia) Floor Min ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia) Hi Align Words Directory ltac:(lia) BO Bo Arr BsKey Input Sponge PL ltac:(lia) ltac:(lia) Room Size Order ltac:(lia) Warm Time Run Cut)as Done.
destruct Done as(((_ & _ & _ & _ & _ & _ & _ & (_ & _ & Keep) & _) & _) & _).
intros p len a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Keep p len a J C)).
Qed.
End Qz36f1.

Module Qz36f2.
Import Qz34ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2676 Qz1f39 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz14e7 Qzd68 Qzefa Qz19b6 Qz18bb Qz1553 Qzdea Qz67b Qz9fd Qz1654 Qz1657 Qz162 Qz1444.
Open Scope N_scope.
Import alignment.

Import Qz2682 Qz2bb4 Qz1967.
Import Qz34b2.

Import Qz34b9 Qz34b5 Qz2640 Qz1bf9 Qzf0b.

Import Qz34ba Qz26aa Qz26a7 Qz3498 Qz30f3 Qz1cba Qz2692 Qz183 Qz3148.
Import HostMemory.

Lemma prior_context_from_carry (sys b mid:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop cut ws item X q c len:
let single:=fun p k=>p=c /\k=len in
target_clear sys bs tx arr q ->instance_segments q c len ->
w2n buf+64<=w2n c ->
source_carry b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len single ->
named_storage_window mid dir buf tx single ->
(forall w prev,live_cache sys w prev ->cache_separation_step tx prev item) ->
scan_cache_data mid ws bs pl cut X item ->
forall Y actual,scan_cache_data mid ws bs pl cut Y actual ->
prior_scan_context mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop actual single.
Proof.
intros single (Span & _ & (w & prev & Live & Sep) & _) Seg Low
((Rt & hp & parts & records & zones & old & fresh & ix &
H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect) & IX) & Wide & _ & Kai)
Window Move (_ & _ & (_ & Slot) & _ & _ & (h & Ready) & _) Y actual
(_ & _ & (_ & Slot') & _ & _ & (top & Now) & _).
assert(actual=item).
{ apply(reusable_address_unique mid top h actual item(fresh_instance_is_reusable mid top actual Now)
(fresh_instance_is_reusable mid h item Ready));rewrite Slot in Slot';now injection Slot'. }
subst actual.
destruct(Span c len Seg)as(Base & Width & End).
split;[split|split;[|split]].
- exact(runtime_subset mid bs tx msg fence first _ _ Wide(fun _ _ A=>or_intror A)).
- exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat _)IX);intros p k [-> ->];exact Protect.
- intros flag a r Ptr Named Good p k z l S Z;destruct flag.
+ destruct(proj2(proj2(proj2(Window a r Ptr Named Good z l Z)))p k S);[now right|now left].
+ exact(Kai a r Ptr Good Named p k z l(or_introl S)Z).
- intros p k z l [-> ->] Z.
destruct Wide as(hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj1(Bounds c len(or_intror(conj eq_refl eq_refl))))as Base88.
refine(Move w prev Live c len ltac:(lia) ltac:(lia) End _ z l Z).
intros x m X0;destruct(Sep x m c len X0 Seg);[now right|now left].
- intros p k [-> ->];auto.
Qed.
End Qz36f2.

Module Qz36f3.
Import Qz36f1 Qz36f2 Qz3498 Qz30f3 Qz26aa Qz3148 Qz1654.
Import Qz314f.
Import Qz3145.
Import Qz3144.
Import Qz25eb.
Import Qzdb Qz46 Qz67b.
Import Qz3499.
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
Import Qzd6b Qz1cb6 Qz1cba Qz2692 Qz25eb Qz29d Qz13e5 Qzd62 Qz146a Qz3 Qz2f5 Qz1 Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz314d Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz19d Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz34aa Qz32a4 Qz32a9 Qz32e5 Qz32b0 Qz32ac Qz2ba3 Qz34c2 Qz32ad Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz1a40 Qz26ba Qz211a Qz1599 Qz19ae Qz5f6 Qz5f5 Qz162 Qz1830 Qz18b3.
Import Qz14fe Qz1a3f Qz266e.
Import Qz26b7 Qz349c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The account and storage loops share the same reached state and the
   very same directory witnesses. No empty-directory hypothesis. *)
Theorem prior_builder_storage input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) q (c:word 64) (len:N):
let single:=fun p k=>p=c /\k=len in
let retained:=fun p k=>seed p k \/single p k in
let reserve:=fun p k=>scan_high_arrays (history_cut arr) item p k \/single p k in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached Qz1d.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->witness_cache_after_workspaces start ws ->message_warm_order b msg ->
state_frame b=state_frame en ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->live_cache en ws item ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->96<=w2n stop-w2n packet ->
iterator_publication tailfin en tx packet ->
history_seed_rows item seed (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(builder_incorporation_call,b)=(None,final) ->
let High:=scan_high_arrays (history_cut arr) item in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
target_clear sys bs tx arr q ->instance_segments q c len ->w2n buf+64<=w2n c ->
(forall w prev,live_cache sys w prev ->cache_separation_step tx prev item) ->
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len single ->
owns_kept single b final.
Proof.
intros single retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words Clear Seg LowC Move Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_ & _ & chosen & _ & _ & _ & _ & Parts & _).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(builder_account_and_storage_stages b final CodeB Run)as(first_head & mid & _ & _ & _ & Site & _).
destruct(history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed (fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)
as(Transport & StableB & _ & SepMid & _ & Link & Carry & Tx & (last & rv & Eval & Exit & Clock) & KeepBlock & _ & _ & _ &
X & Ext & RegX & WorkX & h0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Sep & Directory & Use & MidData & _ & _ & Payload).
destruct Use as(Above & Use);
destruct Use as((_ & Rt & _) & WarmMid & _ & RowX).
assert(InFence:forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & FM & _).
intros p k (r & J & W & Part);pose proof(reusable_table_start tailfin h0 r p k (proj1(Rows r J W)) Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ (reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) builder_incorporation_call b _ _ (path_code _ _ C _ _ Build) eq_refl Site)).
change(FLOOKUP(globals(state_frame b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
assert(Kept:owns_kept single mid final).
{ refine(prior_storage_from_accounts input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo single
D RootSys (reached_trans _ _ _ _ _ _ ToEn(reached_trans _ _ _ _ _ _ Build Site)) U P Key reserve X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed) Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align Words Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Time Eval ltac:(lia) Name Exit (fun p k J=>Ext p k(or_intror J)) _).
refine(prior_context_from_carry sys b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(history_cut arr) ws item High q c len Clear Seg LowC (Transport c len LowC Seed) _ Move MidData X).
intros h ix Pt Nm Good p k J.
destruct(proj1(proj2 RegX) h ix Pt Nm Good p k J)as(Low0 & Hi0 & Buf0 & Gap).
exact(conj Low0(conj Hi0(conj Buf0(fun a l Z=>Gap a l(or_intror Z))))). }
intros p k a J Cell.
exact(eq_trans(Kept p k a J Cell)(proj1(proj2(proj2(Transport c len LowC Seed)))p k a J Cell)).
Qed.
End Qz36f3.

Module Qz36f4.
Import Qz2b72 Qz1550 Qzf0b.
Import Qz67b Qz164a Qz1a11.
Import Qz191e.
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
Import Qz3499 Qz2b8a Qz32a9 Qz1cba Qz30f3 Qz14e6 Qz154f Qz14e7 Qz164f Qz19d5 Qz19d0 Qz164e Qz164b Qz9fd Qz162 Qz7e Qz50.
Import Qz34c4 Qz34c5 Qz32ac Qz32a4 Qz1a27 Qz19b6 Qz1a25 Qz19d1 Qz13e7 Qz1a34 Qz1a38 Qz843.
Import Qz3148 Qz314d Qz32e5 Qz25eb Qz2abf Qz1175.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The private lists and slot tables are the only builder objects whose
   separation is not supplied by the history read and cache bounds. *)
End Qz36f4.

Module Qz36f5.
Import Qz36f4 Qz2b72 Qz34c8.
Import Qz67b Qz164a Qz1a11.
Import Qz191e.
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
Import Qz3499 Qz2b8a Qz32a9 Qz1cba Qz30f3 Qz14e6 Qz154f Qz14e7 Qz164f Qz19d5 Qz19d0 Qz164e Qz164b Qz9fd Qz162 Qz7e Qz50.
Import Qz34c4 Qz34c5 Qz32ac Qz32a4 Qz1a27 Qz19b6 Qz1a25 Qz19d1 Qz13e7 Qz1a34 Qz1a38 Qz843.
Import Qz3148 Qz314d Qz32e5 Qz25eb Qz2abf Qz1175.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz34c6 Qz34c7 Qz1a40 Qz1a29 Qz9f7 Qz1a33 Qz211a Qz1444.

(* The inherited builder data are below the new transaction. Only the
   old cache matters here. Its relocations are handled by publication. *)
End Qz36f5.

Module Qz36f6.
Import Qz36f3 Qz36f5 Qz3498 Qz2b72 Qz1654 Qz26aa.
Import Qz34aa.
Import Qz314f.
Import Qz3145.
Import Qz3144.
Import Qz25eb.
Import Qzdb Qz46 Qz67b.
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

Import Qzd6b Qz2692 Qz29d Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz12f9 Qz2b97 Qz2e71 Qz34c3 Qz34c9 Qz32b0 Qz2ba3 Qz32ad Qz349c Qz5 Qz1d Qz9ec Qz26ba Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1830.
Import Qz36f4 Qz2b72 Qz34c8.
Import Qz67b Qz164a Qz1a11.
Import Qz191e.
Import Qz3499 Qz2b8a Qz32a9 Qz1cba Qz30f3 Qz14e6 Qz154f Qz14e7 Qz164f Qz19d5 Qz19d0 Qz164e Qz164b Qz9fd Qz162 Qz7e Qz50.
Import Qz34c4 Qz34c5 Qz32ac Qz32a4 Qz1a27 Qz19b6 Qz1a25 Qz19d1 Qz13e7 Qz1a34 Qz1a38 Qz843.
Import Qz3148 Qz314d Qz32e5 Qz25eb Qz2abf Qz1175.
Import Qz34c6 Qz34c7 Qz1a40 Qz1a29 Qz9f7 Qz1a33 Qz211a Qz1444.
Import Qz36f5 Qz2b73 Qz36e9.
Open Scope N_scope.

(* Instantiate the account scan after publication, choosing its reserve
   from the published iterator. The registry includes the new packet. *)
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* One segment of a table from an earlier merge survives the whole builder
   when the builder's own tables merely miss it. Nothing is asked about the
   order of their addresses. *)
Theorem prior_seed_earlier_apart (sys t en b:S) prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws (p0:word 64)(k0:N):
let retained:=fun p k=>seed p k \/(p=p0 /\k=k0) in
88<=w2n p0 ->24<=k0 ->w2n p0+k0<=w2n tx ->
history_reads_within b dir (away_from p0 k0) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall c k,instance_segments ix c k ->segment_apart p0 k0 c k) ->
history_seed_rows item seed (w2n packet+96) t en bs pl rows n bo arr tx log buf msg fence first ->
state_frame b=state_frame en ->live_cache en ws item ->
history_source_publication t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_bands bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
cache_read_layout en dir ->history_scan_limits en dir tx ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
storage_index_protected b bs tx buf arr ->named_builder_indices_apart b ->
storage_index_origin sys b ->(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
transaction_fields_after_record b tx ->named_storage_index_covered b X ->
account_scan_workspace b bs tx buf arr msg owns X ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv X origin b hp registry regions packet /\accounts_inv b hp dir registry regions X /\
private_storage_apart registry regions records zones /\
(forall c k,regions c k ->(c=packet /\ k=96) \/ (earlier_region tx prev c k /\segment_apart p0 k0 c k)) /\
forall ad r,registry ad r ->
(forall c k,instance_segments r c k ->earlier_region tx prev c k /\segment_apart p0 k0 c k) /\earlier_region tx prev ad 24 /\segment_apart p0 k0 ad 24) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
exists Y,(forall p k,retained p k ->Y p k) /\
window_scan_state (fun p k=>scan_high_arrays (history_cut arr) item p k \/(p=p0 /\k=k0)) b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns Y /\
account_scan_workspace b bs tx buf arr msg owns Y.
Proof.
intros retained Low0 Width0 Bound0 Limit0 End0 Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(history_index_from_prior sys b bs tx msg fence first owns buf arr dir
(scan_high_arrays (history_cut arr) item) (proj1 Input) Prot Pair Origin Limit)as(Window & Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir & Away).
split;[exact Dir|].
intros p k c len ((Seg & _) & _) Part.
destruct R as(Base & W & Wide & Content).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide c len Part)as(L & Size & End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia) ltac:(lia) (fun q l J=>Away c len q l Part J) p k Seg);[now right|now left]. }
assert(Extra:named_storage_window b dir buf tx (fun p k=>p=p0 /\k=k0)).
{ refine(proj1(history_index_from_prior sys b bs tx msg fence first owns buf arr dir
(fun p k=>p=p0 /\k=k0) (proj1 Input) Prot Pair Origin Limit _)).
intros h ix H N R;split;[exact(proj1(Old h ix H N R))|].
intros p k c len ([-> ->] & _) Part;pose proof(End0 h ix H N R c len Part)as G;unfold segment_apart in *;tauto. }
refine(prior_seed_apart t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws p0 k0 Low0 Width0 Bound0 Limit0 Extra
Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q &
(Heat & (origin & registry & regions & Group & Accounts & Private & Earlier & Slots) & Named) & IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj (conj Heat(conj _ Named)) IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
assert(Clear:forall c k,earlier_region tx prev c k ->segment_apart p0 k0 c k ->segment_apart p len c k).
{ intros c k Er Gap;destruct Part as[Part|[-> ->]];[|exact Gap].
exact(seed_earlier_region t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part c k Er). }
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|(Pre & Gap)];[|exact(Clear c k Pre Gap)].
destruct Part as[Part|[-> ->]];[|left;lia].
destruct(history_seed_span t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_ & _ & _ & _ & Apart & _).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs & RecordRange & RecordGap).
split;[intros c k Z;exact(Clear c k(proj1(Segs c k Z))(proj2(Segs c k Z)))|exact(Clear ad 24 RecordRange RecordGap)].
Qed.

Theorem prior_builder_apart input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX q0 (p0:word 64)(k0:N):
let single:=fun p k=>p=p0 /\k=k0 in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached Qz1d.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->witness_cache_after_workspaces start ws ->message_warm_order b msg ->
state_frame b=state_frame en ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->live_cache en ws item ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->96<=w2n stop-w2n packet ->
iterator_publication tailfin en tx packet ->
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
named_builder_indices_apart b ->
storage_index_origin sys b ->(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
transaction_fields_after_record b tx ->named_storage_index_covered b initialX ->
account_scan_workspace b bs tx buf arr msg owns initialX ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv initialX origin b hp registry regions packet /\accounts_inv b hp dir registry regions initialX /\
private_storage_apart registry regions records zones /\
(forall c k,regions c k ->(c=packet /\ k=96) \/ (earlier_region tx prev c k /\segment_apart p0 k0 c k)) /\
forall ad r,registry ad r ->
(forall c k,instance_segments r c k ->earlier_region tx prev c k /\segment_apart p0 k0 c k) /\earlier_region tx prev ad 24 /\segment_apart p0 k0 ad 24) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(builder_incorporation_call,b)=(None,final) ->
let High:=scan_high_arrays (history_cut arr) item in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
target_clear sys bs tx arr q0 ->instance_segments q0 p0 k0 ->w2n buf+64<=w2n p0 ->
history_reads_within b dir (away_from p0 k0) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall c k,instance_segments ix c k ->segment_apart p0 k0 c k) ->
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p0 k0 single ->
owns_kept single b final.
Proof.
intros single owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words Clear Seg LowC Limit0 End0 Carry.
destruct(history_select_seed item (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
pose proof(proj1 Clear p0 k0 Seg)as(LowP & WidthP & BoundP).
refine(prior_builder_storage input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed q0 p0 k0
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words Clear Seg LowC (fun w r R0=>Move w r ws item R0 LiveEntry) Carry).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
refine(prior_seed_earlier_apart sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws p0 k0 ltac:(lia) WidthP BoundP Limit0 End0
Seed Frame LiveEntry SourcePub (proj1(Bands ws item LiveEntry)) ltac:(lia) Order ltac:(lia) TxPacket
(proj1 Cache) Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input).
Qed.
End Qz36f6.

Module Qz36f7.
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
Import Qz14e3 Qz5.
Import Qz2b94 Qz174e Qz2a7d Qz14e9 Qz1759 Qz175c Qzc31.
Import Qz2b72 Qzf0b.
Import Qz67b Qz164a Qz1a11.
Import Qz191e.
Import Qz3499 Qz2b8a Qz32a9 Qz1cba Qz30f3 Qz154f Qz14e7 Qz164f Qz19d5 Qz19d0 Qz164e Qz164b Qz9fd Qz162 Qz7e Qz50.
Import Qz34c4 Qz34c5 Qz32ac Qz32a4 Qz1a27 Qz19b6 Qz1a25 Qz19d1 Qz13e7 Qz1a34 Qz1a38 Qz843.
Import Qz3148 Qz314d Qz32e5 Qz25eb Qz2abf Qz1175.
Import Qz19e4 Qzc2d Qz14e6 Qzefa Qz2ba8 Qz14be Qz14f2 Qz14d5 Qz14f1 Qz14f3 Qz2b73 Qz2b67 Qz1550 Qz2b66 Qz1444 Qz36e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzd6b Qzd62 Qzd68 Qz26aa Qzf0b Qz2b72 Qz2b95 Qz32aa Qz1550 Qz18b2 Qz1750.

(* bound is the heap frontier before the previous merge allocates its
   block inners. Only the reachable directory and the actual lists need
   to lie below it. The storage table itself need not be a cache row. *)
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz36e9 Qz34ba Qz36f1 Qz36f2 Qz1430 Qz1431 Qz4b Qz1a58 Qz15ba Qz2692 Qz6b0 Qz3498 Qz3148 Qzc30 Qzd6c Qz1654.

Definition away_all (Q:word 64->N->Prop)(c:word 64)(l:N):=forall p k,Q p k ->away_from p k c l.

Lemma cover_away (p:word 64) k b len:
covers_list_region(away_from p k)b len ->away_from p k b len.
Proof. intros(q & n & G & Lo & Hi);unfold away_from,segment_apart in *;lia. Qed.

(* The buffers read below a directory are fixed by memory, so bounds for
   single segments combine into one bound for the whole set. *)
Theorem reads_meet {F}(s:state 64 F)hp dir ps rs zs (Q:word 64->N->Prop):
catalog_directory s hp dir ps rs zs ->
(forall p k,Q p k ->history_reads_within s dir(away_from p k)) ->
history_reads_within s dir(away_all Q).
Proof.
intros Cat Each.
assert(Heap:forall top ps' rs' zs',catalog_directory s top dir ps' rs' zs' ->top=hp).
{ intros top a b c C;pose proof(proj1 C)as P;pose proof(proj1 Cat)as P0;unfold heap_ptr_at in P,P0;rewrite P0 in P;now injection P. }
exists hp,ps,(necessary_record s hp dir),zs.
split;[exact(minimize_directory _ _ _ _ _ _ Cat)|split;[|split]].
- intros b len J p k I;destruct(Each p k I)as(top & a & b' & c & Alt & Read & _).
pose proof(Heap _ _ _ _ Alt);subst top.
exact(Read _ _(necessary_piece _ _ _ _ _ _ _ _ _ _ Alt J)).
- intros item N R b len Seg p k I;destruct(Each p k I)as(top & a & b' & c & Alt & _ & Idx & _).
pose proof(Heap _ _ _ _ Alt);subst top;exact(Idx item N R b len Seg).
- intros ad Need kind.
pose proof(catalog_lists _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Cat))))) ad (Need _ _ _ Cat) kind)as Res.
destruct Res as(l & d & n & c & A & W & B & C & D & E & G & H & _ & _).
assert(Data:forall p k,Q p k ->away_from p k l 24 /\away_from p k d(c*account_list_width kind)).
{ intros p k I;destruct(Each p k I)as(top & a & b' & c0 & Alt & _ & _ & Lists).
pose proof(Heap _ _ _ _ Alt);subst top.
destruct(Lists ad(Need _ _ _ Alt)kind)as(l' & d' & n' & c' & A' & W' & _ & _ & _ & _ & _ & H' & L' & R').
rewrite A in A';injection A' as <-.
destruct W as(V0 & _ & V16);destruct W' as(V0' & _ & V16').
rewrite V0 in V0';injection V0' as <-;rewrite V16 in V16';injection V16' as Ec.
assert(Cs:c<dimword 64 /\c'<dimword 64)by(pose proof(w2n_lt heap_limit);nia).
rewrite !N.mod_small in Ec by lia;subst c'.
exact(conj(cover_away _ _ _ _ L')(cover_away _ _ _ _ R')). }
exists l,d,n,c;do 8(split;[assumption|]);split.
+ exists l,24;split;[intros p k I;exact(proj1(Data p k I))|lia].
+ exists d,(c*account_list_width kind);split;[intros p k I;exact(proj2(Data p k I))|lia].
Qed.

Lemma cover_apart (parts:word 64->N->Prop)p k c l:
covers_list_region parts p k ->(forall b n,parts b n ->segment_apart b n c l) ->segment_apart c l p k.
Proof. intros(b & n & I & Lo & Hi) A;specialize(A b n I);unfold segment_apart in *;lia. Qed.

(* A segment the scan carries is missed by everything the directory reads. *)
Theorem carried_reads {F}(b0 s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k:
source_carry b0 s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p /\l=k) ->
history_reads_within s dir(away_from p k).
Proof.
intros((_ & hp & parts & records & zones & old & fresh & ix & H & Cat & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (Cover & Rec & Zone)) & _) & _ & _ & Kai).
exists hp,parts,records,zones;split;[exact Cat|split;[|split]].
- intros b len[J|[(R & ->)|(ad & kind & R & Slot & ->)]].
+ destruct J as(ks & ns & ord & pos & cap & _ & _ & _ & _ & Sep & Seg).
refine(cover_apart parts p k b len Cover _).
intros q m I;destruct(Sep q m I)as(A & B & C & D).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
+ exact(Rec b R).
+ destruct(catalog_lists _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Cat))))) ad R kind)
as(l & d & m & c & A & _ & _ & _ & _ & _ & _ & _ & (q & sz & I & Lo & Hi) & _).
rewrite A in Slot;injection Slot as ->.
pose proof(Zone ad kind q sz R I);unfold away_from,segment_apart in *;lia.
- intros item N R b len Seg.
pose proof(Kai hp item H R N p k b len(or_introl(conj eq_refl eq_refl))Seg)as G;unfold away_from,segment_apart in *;tauto.
- intros ad R kind.
refine(resident_list_enlarge s _ _ _ _ _ _(catalog_lists _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Cat))))) ad R kind)).
intros b len I;pose proof(Zone ad kind b len R I);exact H0.
Qed.

(* The same rows serve every segment, so the owned region can be a set. *)
Theorem runtime_meet {F}(s:state 64 F)bs tx msg fence first(owns Q:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
(forall p k,Q p k ->runtime_tables_owning s bs tx msg fence first(fun c l=>owns c l \/(c=p /\l=k))) ->
runtime_tables_owning s bs tx msg fence first(fun c l=>owns c l \/Q c l).
Proof.
intros R Each;apply(runtime_tables_extend s bs tx msg fence first owns Q R).
- intros hp old fresh warm H Bl Tr Wa G r I p k c l J Seg.
destruct(Each p k J)as(top & os & fs & ws & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tr' & Wa' & G' & _).
assert(Ro:forall r0,List.In r0((old++fresh)++warm) ->reusable_instance_ready s hp r0)by(intros r0 K;exact(proj1(proj1 G r0 K))).
assert(Rn:forall r0,List.In r0((os++fs)++ws) ->reusable_instance_ready s top r0)by(intros r0 K;exact(proj1(proj1 G' r0 K))).
assert(E1:old=os)by(refine(bound_reusable_rows_unique s hp top bs _ old os Bl Bl' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
assert(E2:fresh=fs)by(refine(bound_reusable_rows_unique s hp top tx _ fresh fs Tr Tr' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
assert(E3:warm=ws)by(refine(bound_reusable_rows_unique s hp top msg _ warm ws Wa Wa' _ _);intros r0 K;[apply Ro|apply Rn];rewrite !List.in_app_iff;auto).
subst os fs ws;exact(proj2(proj1 G' r I)p k c l(or_intror(conj eq_refl eq_refl))Seg).
- intros p k J;destruct(Each p k J)as(top & os & fs & ws & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds p k(or_intror(conj eq_refl eq_refl)))as(A & B & C);split;[exact A|split;[exact B|]].
intros hp H;unfold heap_ptr_at in H,Pt;rewrite Pt in H;injection H as <-;exact C.
Qed.
End Qz36f7.

Module Qz36f8.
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
Import Qz14e3.
Import Qz2b94 Qz174e Qz2a7d Qz14e9 Qz1759 Qz175c Qzc31.
Import Qzf0b.





Import Qz19e4 Qzc2d Qzefa Qz2ba8 Qz14be Qz14f2 Qz14d5 Qz14f1 Qz14f3 Qz2b67 Qz1550 Qz2b66 Qz36e8.
Import Qz36f3 Qz3498 Qz1654 Qz26aa.
Import Qz34aa.
Import Qz314f.
Import Qz3145.
Import Qz3144.

Import Qzdb Qz46.
Import Qzd6b Qz2692 Qz29d Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz12f9 Qz2b97 Qz2e71 Qz34c3 Qz34c9 Qz32b0 Qz2ba3 Qz32ad Qz349c Qz5 Qz1d Qz9ec Qz26ba Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1830.
Import Qz36f4 Qz2b72 Qz34c8.
Import Qz67b Qz164a Qz1a11.
Import Qz191e.
Import Qz3499 Qz2b8a Qz32a9 Qz1cba Qz30f3 Qz14e6 Qz154f Qz14e7 Qz164f Qz19d5 Qz19d0 Qz164e Qz164b Qz9fd Qz162 Qz7e Qz50.
Import Qz34c4 Qz34c5 Qz32ac Qz32a4 Qz1a27 Qz19b6 Qz1a25 Qz19d1 Qz13e7 Qz1a34 Qz1a38 Qz843.
Import Qz3148 Qz314d Qz32e5 Qz25eb Qz2abf Qz1175.
Import Qz34c6 Qz34c7 Qz1a40 Qz1a29 Qz9f7 Qz1a33 Qz211a Qz1444.
Import Qz36f5 Qz2b73.
Import Qz36e9 Qz36f7 Qz34ba Qz2640 Qz1a58.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzd6b Qzd62 Qzd68 Qz26aa Qzf0b Qz2b72 Qz2b95 Qz32aa Qz1550 Qz18b2 Qz1750.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The scan context for a whole set of kept segments. *)



(* The context at the storage loop, from the account loop's transport of
   each segment on its own. *)
End Qz36f8.

Module Qz36f9.
Import Qz34ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2676 Qz1f39 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz14e7 Qzd68 Qzefa Qz19b6 Qz18bb Qz1553 Qzdea Qz67b Qz9fd Qz1654 Qz1657 Qz162 Qz1444.
Import Qz34b5.
Open Scope N_scope.
Import alignment.

Import Qz2682 Qz2bb4 Qz1967.
Import Qz34b2.

(* Extra intervals are old block inners. They are read-only even when
   the cache or the storage index moves to a fresh allocation. *)
Definition wide_watched_reservation {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra :=
scan_reservation_over cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(watched_pieces cut st item extra) /\
apart_from extra st /\apart_from extra item /\
(forall p k,extra p k ->w2n buf+64<=w2n p /\(w2n p+k<=w2n tx \/(w2n packet+96<=w2n p /\w2n msg+176<=w2n p))).

Lemma wide_watched_read_pack {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Y:=watched_pieces cut st item extra in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
wide_watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
exists X:word 64->N->Prop,(forall p k,extra p k ->X p k) /\registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(reserve_reads s dir X Y) /\
storage_index_live s h buf X /\apart_from X item /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\w2n pl<=w2n b /\segment_apart b len buf 64) /\
covers_runtime_lookup s bs tx msg owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H (Res & St & Cache & Band).
destruct(reserve_read_pack_for cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y
(fun _ _ J=>or_introl J) L PL B O A K F0 H Res)
as(X & (Rt & hp & parts & records & zones & old & fresh & index & Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Read & Shield) & Last) & (r & Named & Size & Live & Gap) & Away & Bounds & Cover & Ic).
destruct Res as(Nst & _ & Sready & _).
assert(r=st).
{ refine(reusable_address_unique s h h r st (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ (Sready h H)) _);rewrite Nst in Named;now injection Named. }
subst r.
exists (fun p k=>X p k \/extra p k).
split;[intros;now right|split].
- split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros p k J;left;exact(Read p k J)|exact Shield].
- split.
{ exists st;refine(conj Nst(conj Size(conj Live _))).
intros p k c l [[J|J]|J] S;[exact(Gap p k c l(or_introl J)S)|exact(St p k c l J S)|exact(Gap p k c l(or_intror J)S)]. }
split;[intros p k c l [J|J];[exact(Away p k c l J)|exact(Cache p k c l J)]|split].
+ intros p k [J|J];[exact(Bounds p k J)|].
destruct Rt as(top & _ & _ & _ & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
assert(top=h)by(unfold heap_ptr_at in Pt,H;rewrite H in Pt;now injection Pt);subst top.
specialize(Fits p k (or_intror(or_intror J)));specialize(Band p k J).
repeat split;try lia;right;lia.
+ split.
* intros h0 os fs ws P V T W Gr a Cell.
destruct(Cover h0 os fs ws P V T W Gr a Cell)as(p & k & J & C).
exists p,k;exact(conj(or_introl J)C).
* intros ix N R p k J;left;exact(Ic ix N R p k J).
Qed.
End Qz36f9.

Module Qz36fa.
Import Qz34b5.
Import Qz34ad Qz34b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2692 Qz25eb Qz2691 Qz13e7 Qzd62 Qz14f3 Qzd68 Qz2673 Qz1a3f Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz162.
Import Qz34b6 Qz36f9.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2b63 Qz26f2 Qz2640 Qz1a22 Qz211a Qz26a7 Qz18b3 Qz26aa.

Import Qz2bb2 Qz2bb3 Qz19d3 Qz14e7 Qz2682 Qz1654 Qz1967 Qz4b Qz17 Qz192b Qz9f7 Qz1444 Qzefa.
Import list.

Import Qz2bb4 Qz2bb5 Qz192a Qz13e6 Qz2ff Qz1 Qz1a3 Qzd5f Qz1d Qz7e Qz2f5 Qz19bd Qz19fe Qzc31.
Import SourceSemantics.
Open Scope N_scope.

Theorem wide_watched_allocation {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) h ws st item ret extra:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial (index_record_alloc true) s ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
sourceBase<=w2n h ->aligned 3 buf ->has_word s(strlit "kb")buf ->
wide_watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
witness_storage_cache s h ws item ->
evaluate(index_record_alloc true,s)=(Some(panSem.Return ret),t) ->
exists next,wide_watched_reservation cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item extra /\owns_kept extra s t.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(wide_watched_read_pack cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
as(X & Adds & Reg & (ix & Name & Width & R & Gap) & _ & Bounds & Cover & Ic).
destruct Res as((Nst & Size & Live & Loc & Apart & Order & _) & St & CacheGap & Band).
assert(ix=st)by(apply(reusable_address_unique s h h ix st(fresh_instance_is_reusable s h ix R)(fresh_instance_is_reusable s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp & _ & _ & _ & H0 & Al & Max & _ & Tx & FM & MF & FH & _).
assert(hp=h)by(unfold heap_ptr_at in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:placed_index_live st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(placed_index_allocation initial (index_record_alloc true) s h buf X M Base Root
ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))
ltac:(lia) ltac:(lia) Align Low st s t ret(reached_root _ _)KB Entry Run)
as((top & next & Ptr & Atop & Span & Named & SizeN & Ready & NextGap & Addr & Orig) & Kept).
assert(Origin:forall p k,instance_segments next p k ->instance_segments st p k \/
(88<=w2n p /\24<=k /\w2n h<=w2n p /\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(read_mark_relocated_segments s t h top (instance_segments st)st next H Ptr Ready Addr Orig
(fun _ _ S=>S)p k Seg)as[J|(J & Wide & From & To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[|intros p k a J C;exact(Kept p k a (Adds p k J) C)].
split.
2:{ split;[|exact(conj CacheGap Band)].
intros p k a l J S;exact(NextGap p k a l (or_introl(Adds p k J)) S). }
split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold heap_ptr_at in P,Ptr;rewrite Ptr in P;injection P as <-;exact Ready.
- split;[exact Loc|split].
+ intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
* exact(Apart p k q l J S).
* destruct Cache as(_ & _ & _ & _ & Rd);right;exact(N.le_trans _ _ _ (ready_below s h item Rd q l S) Fresh).
+ split.
* intros p k [[Seg|J]|J];[|exact(Order p k(or_introl(or_intror J)))|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
-- exact(Order p k(or_introl(or_introl J))).
-- unfold segment_apart;lia.
* destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(reserve_scan_growth s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X
(watched_pieces cut st item extra)(watched_pieces cut next item extra)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qz19bd.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k [[Seg|J]|J];[|left;left;now right|left;now right].
destruct(Origin p k Seg)as[S|S];[left;left;now left|now right].
Qed.
End Qz36fa.

Module Qz36fb.
Import Qz34b5.
Import Qz34ad Qz34b2.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz2686 Qz13e7 Qz13e6 Qzd62 Qz319 Qz3 Qz2f5 Qz437 Qzd68 Qz436 Qz22 Qz43d Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz50 Qzc77 Qz1a3 Qz67b Qz9fd Qz1d Qz13d8 Qz1aa0 Qz1454 Qz162 Qz4b.
Import Qz34b7 Qz36f9 Qz36fa.
Open Scope N_scope.

Import Qz1f31 Qz12f9 Qz1655 Qz2643 Qz2692 Qz25eb Qz20fc Qz19fe Qz9f7 Qz1f39 Qzc31.

Import Qz2bb5 Qz2bb4 Qz2682 Qz2693 Qz26f5 Qz2687 Qz1654.

Theorem wide_watched_miss (cut:word 64) input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
scan_cache_data s ws bs pl cut X item ->
wide_watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
wide_watched_reservation cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra /\
witness_storage_cache t top ws next /\scan_cache_data t ws bs pl cut (read_mark_regions s t X) next /\owns_kept extra s t.
Proof.
intros Above Below Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in SB;lia).
destruct(wide_watched_read_pack cut s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
as(Y & Adds & Reg & _ & Away & Bounds & Cover & Ic).
destruct Res as((Named & Size & Live & Loc & Gap & Order & _) & St & CacheGap & Band).
pose proof(proj1 Reg)as(h & _ & _ & _ & Ptr & _ & _ & _ & Tx & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(scan_data_extend s ws bs pl cut X (scan_high_arrays cut item) item Data(fun p l J _=>J))as Exact.
destruct(scan_miss_index input ctxt s0 k sys s t bs pl cut hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit
Nib ltac:(lia) ltac:(lia) Bs ltac:(lia) ltac:(lia) Named (Live hp H)
ltac:(intros p l J;pose proof(proj1(Order p l(or_introl(or_introl J))));lia)
Work Ready Exact Gap Run Time)as(top & next & P & Al' & Span & Name' & Live' & Gap' & WC & DM).
assert(Keep:owns_kept Y s t).
{ pose proof(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q & E);destruct(Bounds p l J)as(F & W & End & Front & _).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time]. }
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|split;[|intros p len a J C;exact(Keep p len a (Adds p len J) C)]].
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(scan_data_extend t ws bs pl cut _ _ next DM _).
intros p l _ [J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_ & _ & _ & _ & _ & _ & Loc' & Origin).
split.
2:{ split;[exact St|split;[|exact Band]].
intros p len c l J S;specialize(Band p len J).
destruct(Loc' c l S)as[LowC|High];[right;lia|].
destruct(Origin c l(conj S High))as[Old|(_ & _ & From & _)].
- exact(CacheGap p len c l J (proj1 Old)).
- pose proof(From hp H);destruct(Bounds p len(Adds p len J))as(_ & _ & End & _);left;lia. }
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold heap_ptr_at in Pt,P;rewrite P in Pt;injection Pt as <-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+ intros p l [[J|J]|J];[exact(Order p l(or_introl(or_introl J)))| |exact(Order p l(or_intror J))].
destruct(Origin p l J)as[Old|(_ & _ & From & _)].
* exact(Order p l(or_introl(or_intror Old))).
* pose proof(From hp H);unfold segment_apart;lia.
+ assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(reserve_scan_growth s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y
(watched_pieces cut st item extra)(watched_pieces cut st next extra)Ms Reg H P Al' Span Cover Ic _ D Byte Keep _).
* intros key In;pose proof ProofBatch0104.Qz2687.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run).
* intros p l [[J|J]|J];[left;left;now left| |left;now right].
destruct(Origin p l J)as[Old|(Q & W & From & To)];[left;left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End Qz36fb.

Module Qz36fc.
Import Qz34b6 Qz34b7 Qz34b5 Qz1654.
Import Qz34b1 Qz34af Qz34ad Qz34ac Qz25eb.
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
Import Qz2692 Qz2693 Qz26f3 Qz26f4 Qz26f5 Qz2682 Qz2685 Qz2683 Qz13e5 Qz3 Qz2f5 Qz19fe Qz1 Qz437 Qz436 Qz22 Qz2658 Qzea5 Qz17 Qz2ff Qz60f Qz13d7 Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ae Qz165e Qz1657 Qz162 Qz1830 Qzc31.
Import Qz34b8 Qz36f9 Qz36fa Qz36fb.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Import Qz2b60 Qz2bb1 Qz2bb6 Qz2bb7.
Theorem wide_watched_scratch {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
mapped s ->
wide_watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
wide_watched_reservation cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros M (R & Other) A B G D E Keep.
split;[|exact Other].
exact(scan_reservation_scratch_over cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(watched_pieces cut st item extra)(fun _ _ J=>or_introl J) M R A B G D E Keep).
Qed.

Theorem wide_watched_return (cut:word 64) input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr ->
wide_watched_reservation cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
scan_cache_data en ws bs pl cut X item ->heap_ptr_at en hp ->witness_storage_cache en hp ws item ->
w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next st',scan_cache_data t ws bs pl cut (read_mark_regions en t X) next /\
wide_watched_reservation cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra /\owns_kept extra en t.
Proof.
intros Above Below D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx (R & Static) Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(declaration_base _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
assert(Clear:forall p l,scan_high_arrays cut item p l ->segment_apart buf 64 p l).
{ destruct R as(_ & _ & _ & _ & _ & Order & _).
intros p l J;exact(proj2(proj2(proj2(Order p l(or_introl(or_intror J)))))). }
destruct(scan_completed_global en addr buf Me ltac:(pose proof(w2n_lt tx);lia) t rv Key KB Run)
as[(Gl & Scratch)|(u & last & Hit & LocalK & Ev & E & Cl)].
- pose proof(scan_data_scratch_at en t ws bs pl cut X item buf L ltac:(lia) Clear Data Scratch)as AtT.
exists item,st;split.
{ exact(scan_data_extend t ws bs pl cut X _ item AtT(fun p l _ J=>or_introl J)). }
destruct Scratch as(Dom & Byte & Keep).
split.
2:{ intros p len a J C;apply Keep;pose proof(proj2(proj2 Static)p len J);unfold contained_word in C;lia. }
exact(wide_watched_scratch cut en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra
Me (conj R Static) ltac:(lia) K Gl Dom Byte Keep).
- pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->heap_ptr_at z h ->scan_words en z bs cut item ->
scan_cache_data z ws bs pl cut X item /\witness_storage_cache z h ws item).
{ intros p z h Site H Words.
refine(scan_data_prefix en z ws bs pl cut X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) index_body en p z (proj1 Me) ltac:(vm_compute;reflexivity) Site)). }
destruct(reserved_scan_path_over cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item (watched_pieces cut st item extra)(fun _ _ J=>or_introl J) Me Key KB ltac:(lia) K ArgIx R Hit)
as[(R1 & Words & K1)|(before & mid & val & Seen & (R1 & Words & K1) & Mark & Exit)];
pose proof R1 as(Named & Size & Live & Loc & Gap & Order & (h & os & fs & ws0 & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & Bs & _) & _);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia);
assert(Floor:forall b len,instance_segments st b len ->w2n bs<=w2n b /\segment_apart buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl(or_introl J)))as(A0 & _ & _ & Away);split;[lia|exact Away]).
+ destruct(Prefix _ _ _ Hit H Words)as(DataU & CacheU).
destruct(scan_data_alloc_at start u last h buf rv bs cut st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia) ltac:(lia) Clear
Align LocalK DataU CacheU Named Size (Live h H) Floor Gap Ev)as(Final & _).
destruct(wide_watched_allocation cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv extra
M Base Root L PL B O A K F0 H Low Align LocalK (conj R1 Static) CacheU Ev)as(st' & New & K2).
exists item,st';split.
{ refine(scan_data_frame last t ws bs pl cut _ item L E _).
exact(scan_data_extend last ws bs pl cut X _ item Final(fun p l _ J=>or_introl J)). }
split.
2:{ intros p len a J C;change(memory(state_frame t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite (K2 p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(wide_watched_scratch cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item extra
(mapped_preserved _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia) K (f_equal (@globals 64 _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+ destruct(Prefix _ _ _ Seen H Words)as(DataB & CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(reached_return_time _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd] in Clock.
destruct(wide_watched_miss cut input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st extra
Above Below D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq) ltac:(lia) Front PL B O A K F0 Bs Work CacheB DataB (conj R1 Static) Mark ltac:(lia))
as(top & next & P & Al' & Grow & Rmid & WC & DM & Km).
assert(ClearNext:forall p l,scan_high_arrays cut next p l ->segment_apart buf 64 p l).
{ destruct (proj1 Rmid) as(_ & _ & _ & _ & _ & OrderM & _).
intros p l J;exact(proj2(proj2(proj2(OrderM p l(or_introl(or_intror J)))))). }
pose proof (proj1 Rmid) as(Name' & _ & Ready' & _ & Gap' & _).
pose proof(Ready' top P)as Live'.
pose proof(wide_watched_scratch cut mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra
(mapped_preserved _ _ _ _ Mark(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Site))) Rmid ltac:(lia) K
(f_equal (@globals 64 _)Exit)(f_equal (@memaddrs 64 _)Exit)(f_equal (@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal (@globals 64 _) Exit);rewrite <-Gu in Name'.
destruct(scan_data_alloc_at start u last top buf rv bs cut st ws pl (read_mark_regions before mid X) next M Base Root Pu Al' (proj2 Grow) ltac:(lia) L PL ltac:(lia) ltac:(lia) ClearNext
Align LocalK (scan_data_frame mid u ws bs pl cut _ next L Exit DM)(witness_cache_frame_eq mid u top ws next Exit WC)
Name' Size (Qz1657.ready_frame mid u top st Exit Live') Floor Gap' Ev)as(Final & G).
destruct(wide_watched_allocation cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv extra
M Base Root L PL B O A K F0 Pu ltac:(lia) Align LocalK Ru (witness_cache_frame_eq mid u top ws next Exit WC) Ev)as(st' & New & K2).
exists next,st';split.
{ refine(scan_data_frame last t ws bs pl cut _ next L E _).
refine(scan_data_extend last ws bs pl cut _ _ next Final _).
intros b len _ [J|(J & Wide & From & To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
- intros q Q;exact(N.le_trans _ _ _ (proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
- intros q Q;apply(N.le_trans _ _ _ (To top P));apply G.
change(heap_ptr_at(state_frame last)q);rewrite <-E;exact Q. }
split.
2:{ intros p len a J C;change(memory(state_frame t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite (K2 p len a J C).
change(memory(state_frame u)a=memory en a);rewrite Exit;change(memory mid a=memory en a).
rewrite (Km p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(wide_watched_scratch cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra
(mapped_preserved _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia) K (f_equal (@globals 64 _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End Qz36fc.

Module Qz36fd.
Import Qz34ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2676 Qz1f39 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz14e7 Qzd68 Qzefa Qz19b6 Qz18bb Qz1553 Qzdea Qz67b Qz9fd Qz1654 Qz1657 Qz162 Qz1444.
Import Qz34ba Qz36f9 Qz36fa Qz36fb Qz36fc.
Open Scope N_scope.
Import alignment.

Import Qz2682 Qz2bb4 Qz1967.
Import Qz34b2.

Import Qz34b9 Qz34b5 Qz2640 Qz1bf9 Qzf0b.

Definition wide_prior_scan_context {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) item (extra:word 64->N->Prop) :=
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first extra
(fun _ ps rs zs=>forall p l,extra p l ->catalog_protected_region ps rs zs p l) /\
(forall flag h r,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name flag)=Some(ValWord(table_address r)) ->
instance_ready s h r ->apart_from extra r) /\
apart_from extra item /\
(forall p k,extra p k ->w2n buf+64<=w2n p /\(w2n p+k<=w2n tx \/(w2n packet+96<=w2n p /\w2n msg+176<=w2n p))).

Lemma wide_watch_scan_context {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
w2n arr+128<=w2n buf ->
scan_reservation_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
wide_prior_scan_context s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
wide_watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros Low (Name & Size & Live & Loc & Gap & Order & Reg) (Watch & Index & Cache & Band).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(Y:=reserved_pieces cut st item).
set(both:=fun b len=>owns b len \/Y b len).
assert(Base:registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun _ ps rs zs=>forall p l,Y p l ->catalog_protected_region ps rs zs p l)).
{ destruct Reg as(T & hp & parts & records & zones & old & fresh & ix & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX). }
pose proof(proj1 Reg)as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _).
split;[|exact(conj(Index true h st Ptr Name(Live h Ptr))(conj Cache Band))].
refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj _ _)))))).
- intros p k [J|J];[exact(Order p k J)|specialize(Band p k J);unfold segment_apart;lia].
- split.
+ refine(runtime_subset s bs tx msg fence first _ _ (combine_runtime_regions s bs tx msg fence first both extra (proj1 Reg)(proj1 Watch)) _).
intros p k [J|[J|J]];[left;now left|left;now right|now right].
+ destruct(join_protected_scans s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both extra Y extra Base Watch)
as(_ & hp & parts & records & zones & old & fresh & ix & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect) & IX).
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj Protect _))IX).
destruct Reg as(_ & h0 & _ & _ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Apart) & _).
assert(h0=hp)by(unfold heap_ptr_at in H,H0;rewrite H in H0;now injection H0);subst h0.
intros q Nq Ready p k a l [S|S];[exact(Apart q Nq Ready p k a l S)|exact(Index false hp q H Nq Ready p k a l S)].
Qed.
End Qz36fd.

Module Qz36fe.
Import Qz34ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2676 Qz1f39 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz14e7 Qzd68 Qzefa Qz19b6 Qz18bb Qz1553 Qzdea Qz67b Qz9fd Qz1654 Qz1657 Qz162 Qz1444.
Import Qz34bb Qz36f9 Qz36fa Qz36fb Qz36fc Qz36fd.
Open Scope N_scope.
Import alignment.

Import Qz2682 Qz2bb4 Qz1967.
Import Qz34b2.

Import Qz34b9 Qz34b5 Qz2640 Qz1bf9 Qzf0b.

Import Qz34ba.

Lemma wide_unwatch_scan_context {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
wide_watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
scan_reservation_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item /\
wide_prior_scan_context s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Proof.
intros ((Name & Size & Live & Loc & Gap & Order & Rt & hp & parts & records & zones & old & fresh & ix &
H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX) & St & Cache & Band).
split.
- refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj (fun p k S=>Order p k(or_introl S))_)))))).
split.
+ refine(runtime_subset s bs tx msg fence first _ _ Rt _).
intros p k [S|S];[now left|right;now left].
+ exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ _))IX).
* intros p k A;exact(Protect p k(or_introl A)).
* intros r Nr Ready p k a len A;exact(Ix r Nr Ready p k a len(or_introl A)).
- split;[split|split;[|exact(conj Cache Band)]].
+ exact(runtime_subset s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+ exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat(fun p k A=>Protect p k(or_intror A)))IX).
+ intros flag h r Ptr Nr Ready.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct flag.
* assert(r=st).
{ apply(reusable_address_unique s hp hp r st(fresh_instance_is_reusable s hp r Ready)
(fresh_instance_is_reusable s hp st(Live hp H)));rewrite Name in Nr;now injection Nr. }
now subst r.
* intros p k a len A;exact(Ix r Nr Ready p k a len(or_intror A)).
Qed.
End Qz36fe.

Module Qz36ff.
Import Qz34ad Qz349b Qz34b8 Qz34ba Qz34bb Qz1654 Qz34ae Qz349c Qz349a Qz162 Qzf0b.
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
Import Qzd6b Qz2692 Qz26f6 Qz2679 Qz2691 Qz268e Qz268b Qz268c Qz13e5 Qzd62 Qz266e Qz3 Qz19fe Qz1 Qzd68 Qz436 Qz2671 Qz1a3f Qz2658 Qzdfe Qz60f Qz7e Qzefa Qz5 Qz1d Qz1a11 Qz1a40 Qz211a Qz1444 Qz1830 Qzc31.
Import Qz34bc Qz36f9 Qz36fa Qz36fb Qz36fc Qz36fd Qz36fe.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import Qz2bb8 Qz2bb9 Qz26f7 Qz2682 Qz26f2 Qz25eb Qz2693 Qz2b65.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Definition wide_prior_payload_at {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources extra :=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl cut X item /\
((forall p k,scan_high_arrays cut item p k ->scan_band buf tx packet p k) /\
scan_array_origin mid ws bs pl cut tx item) /\
scan_high_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item /\
wide_prior_scan_context s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.

Theorem wide_prior_scan_step_at (cut:word 64) input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->
account_scan_workspace en bs tx buf arr msg (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
(exists addr,has_word en(strlit "addr")addr /\indexed_transaction_address en tx addr) ->
storage_index_protected en bs tx buf arr ->builder_storage_peer_facts en bs bo buf(storage_iterator_segments sources) ->
indexed_storage_loop_state en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
scan_headers en msg ->scan_cache_data en ws bs pl cut X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,scan_high_arrays cut item p len ->scan_band buf tx packet p len) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
scan_high_at cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
indexed_storage_loop_state t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop)
(read_mark_regions en t X) ->
forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
scan_array_origin mid ws bs pl cut tx item ->
wide_prior_scan_context en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
owns_kept extra en t /\
wide_prior_payload_at cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(read_mark_regions en t X) sources extra.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB (addr & Key & ArgIx) Prot Peers LoopU Heads Data World Band Run Old Post mid Wmid FromMid Watch.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
destruct(indexed_storage_workspace_layout en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X
(proj1 LoopU) Workspace ltac:(lia) ArrFloor ltac:(lia) B ltac:(pose proof(w2n_lt arr);lia))
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hp & r & ix & Named & Width & (Ix & _) & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ret & _).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(system_scan_world input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair (proj1 Ret)World)as(End & Work).
destruct(scan_reservation_from_cut cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia) A K LoopU Prot (fun h q P N R=>proj2(Heads h q P N R)) Data Band Old)as(st & Res).
pose proof(scan_data_extend en ws bs pl cut X (scan_high_arrays cut item) item Data(fun p l J _=>J))as Exact.
assert(Bounds:w2n tx<=w2n packet /\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:witness_storage_cache en hp ws item).
{ refine(scan_cache_data_ready en ws bs pl cut _ item hp Exact World ltac:(lia) _).
pose proof(proj1(proj2 Old))as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(wide_watch_scan_context cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra A Res Watch)as Watched.
destruct(wide_watched_return cut input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(scan_high_arrays cut item) ws item st addr hp rv t extra Above Below
D Sys At Time U Pair Nib Front PL B O A K ltac:(lia) Align KB Key ArgIx Watched Exact H Cache End Work Run)as(next & st' & Result & Returned & Keep).
split;[exact Keep|].
destruct(wide_unwatch_scan_context cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra Returned)as(New & PostWatch).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & Owned).
refine(scan_data_extend t ws bs pl cut _ _ next Result _).
intros p len _ [J|J];[left;exact(Owned p len J)|now right].
- split.
{ split.
- destruct(scan_band_growth en t ws bs pl cut item next hp buf tx packet
H (proj2 Bounds) K (proj1 Bounds) Band Result)as(_ & _ & _ & _ & _ & _ & _ & NextBand).
exact NextBand.
- intros original Seed p width0 High Early.
destruct Result as(_ & _ & _ & _ & _ & _ & _ & Origin).
destruct(Origin p width0 High)as[J|(_ & _ & Fresh & _)].
+ exact(FromMid original Seed p width0 J Early).
+ pose proof(Fresh hp H);lia. }
split;[|exact PostWatch].
apply(reservation_high_post_at cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_ & _ & _ & _ & _ & _ & _ & Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_ & _ & Fresh & _)].
+ exact(proj1(proj1 Old p len J)q l(or_introl S)).
+ pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_ & _ & Bound & _).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End Qz36ff.
