From Candidate Require Import ProofBatch0123 ProofBatch0023 ProofBatch0096 ProofBatch0099 ProofBatch0053 ProofBatch0009 ProofBatch0000 ProofBatch0121 ProofBatch0077 ProofBatch0118 ProofBatch0076 ProofBatch0075 ProofBatch0034 ProofBatch0001 ProofBatch0014 ProofBatch0026 ProofBatch0042 ProofBatch0091 ProofBatch0072 ProofBatch0126 ProofBatch0060 ProofBatch0124 ProofBatch0015 ProofBatch0062 ProofBatch0047 ProofBatch0054 ProofBatch0132 ProofBatch0043 ProofBatch0135 ProofBatch0057 ProofBatch0073 ProofBatch0013 ProofBatch0005 ProofBatch0004 ProofBatch0087 ProofBatch0088 ProofBatch0134 ProofBatch0074 ProofBatch0068 ProofBatch0066 ProofBatch0067 ProofBatch0069 ProofBatch0114 ProofBatch0046 ProofBatch0006 ProofBatch0030 ProofBatch0022 ProofBatch0070 ProofBatch0055 ProofBatch0029 ProofBatch0018 ProofBatch0020 ProofBatch0056 ProofBatch0064 ProofBatch0080 ProofBatch0127 ProofBatch0105 ProofBatch0084 ProofBatch0103 ProofBatch0081 ProofBatch0027 ProofBatch0036 ProofBatch0045 ProofBatch0024 ProofBatch0083 ProofBatch0085 ProofBatch0041 ProofBatch0089 ProofBatch0097 ProofBatch0093 ProofBatch0044 ProofBatch0065 ProofBatch0033 ProofBatch0052 ProofBatch0094 ProofBatch0101 ProofBatch0086 ProofBatch0051 ProofBatch0048 ProofBatch0079 ProofBatch0058 ProofBatch0021 ProofBatch0071 ProofBatch0037 ProofBatch0092 ProofBatch0063 ProofBatch0011 ProofBatch0039 ProofBatch0119 ProofBatch0128 ProofBatch0016 ProofBatch0012 ProofBatch0078 ProofBatch0003 ProofBatch0007 ProofBatch0019 ProofBatch0104 ProofBatch0120 ProofBatch0130 ProofBatch0035 ProofBatch0082 ProofBatch0129 ProofBatch0133 ProofBatch0122 ProofBatch0125 ProofBatch0116 ProofBatch0061 ProofBatch0025 ProofBatch0038 ProofBatch0090 ProofBatch0131 ProofBatch0028 ProofBatch0059 ProofBatch0049 ProofBatch0095 ProofBatch0050 ProofBatch0112 ProofBatch0111 ProofBatch0040 ProofBatch0008 ProofBatch0010 ProofBatch0031 ProofBatch0032.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.

Module Qz3680.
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
Import Qz3075 Qz2e9 Qz22cc Qz2431 Qzd77 Qz12c Qzd Qzb Qz2f12 Qz190f Qz2d8d Qz2d90 Qz18d8 Qz186a Qz45e Qz26 Qzd6c Qz1d1 Qz1e Qz34d Qz350 Qz348 Qz2ef Qz7ca Qz2041 Qz169d Qz1d0 Qz31da Qz31e9 Qz31cf Qz307e Qz304f Qz10c6 Qz30e6 Qz31ca Qz2dc7 Qz18d5 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz18b3.
Import Qz31ea.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz31ce Qz31cd.
Import Qz34d7.
Import Qz367c Qz367d.
Import Qz176e Qz1a0 Qz18c0 Qz18b7.
Import Qzd80 Qzd77 Qz12c Qzd Qzb Qz2d8c Qz190f Qz2d8d Qz2da6 Qz2d98 Qz2da5 Qz45f Qzd7d Qz45e Qz96 Qz26 Qzd6c Qz1e Qz2d95 Qz1e45 Qz2ef Qz7ca Qz2041 Qz2dc5 Qz81c Qz1d0 Qza14 Qza0 Qza1 Qz190a Qz2da4 Qz2dc7 Qz2d9b Qz18bb Qz1e8d Qz2d96 Qz18d5 Qz18d2 Qz1905 Qz2d99 Qz1e3 Qzf20 Qz819 Qzd44 Qz15 Qza01 Qz1847.
Import Qz1d1 Qz350 Qz34d.
Import Qz35a7 Qz2db8 Qz2dc6 Qzdfe Qz17aa Qz2d8e.
Theorem creation_transfer_origin input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached Qz15.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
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
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18d8.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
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
End Qz3680.

Module Qz3681.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.


Import Qz2b8d Qz1567 Qzdfe.


Import Qzd6c.
Definition creation_band (tx log:word 64)(owns:word 64->N->Prop)(a:word 64):=
w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n tx /\
exists b len,owns b len /\contained_word b len a.
End Qz3681.

Module Qz3682.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzb Qz136 Qz96 Qz12c Qzd9e Qz9f4 Qzd9f Qzf50 Qz1e2 Qzc4 Qz9d Qz9c Qz3c6 Qz2c1 Qzc7 Qz9f6 Qz1d0 Qz1dd Qz7f7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz159f Qzf51 Qzf52 Qzf50 Qzf53 Qze16 Qz3ba Qzd9f Qz7ca Qz136 Qz258 ProtectedGlobal Qz257 Qz7f7 Qzb Qz2c1 Qz15 Qz1e Qz2ef Qzf Qzd Qz1dd Qz1d0 Qza1 Qza0 Qz1e3.
Import Qz15a1 Qz1e37.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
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
Import Qzf Qzd Qz1e Qzb Qz136 Qz96 Qz12c Qzd9e Qz9f4 Qzd9f Qzf50 Qz1e2 Qzc4 Qz9d Qz9c Qz3c6 Qz2c1 Qzc7 Qz9f6 Qz1d0 Qz1dd Qz7f7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz159f Qzf51 Qzf52 Qzf50 Qzf53 Qze16 Qz3ba Qzd9f Qz7ca Qz136 Qz258 ProtectedGlobal Qz257 Qz7f7 Qzb Qz2c1 Qz15 Qz1e Qz2ef Qzf Qzd Qz1dd Qz1d0 Qza1 Qza0 Qz1e3.
Import Qz15a1 Qz1e37.
Import Qz3682 Qzdfe Qz9b Qz1a0 Qz13fc Qz281.
Import alignment.
Import ListNotations.

Definition reservoir_keys:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;
journal_key;strlit "journal";strlit "journal_cap";strlit "ws"].
Lemma reservoir_keys_checked:
forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)reservoir_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_reservoir_heap {F}(start h t:state 64 F) lower child msg rv hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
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
End Qz3683.

Module Qz3684.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qze9e Qzb Qz12dc Qz26 Qz1d1 Qz1e Qz34d Qz2c4 Qz350 Qz9f5 Qz2ef Qz7ca Qz1589 Qz1d0 Qz1a8b Qz18bb Qz18c0 Qz1e34 Qz18d5 Qz1e33 Qz34c Qz1e3 Qz15 Qz9f4 Qzdfe Qz18b3.
Import Qz320b.
Import Qz2704 Qz10c6 Qz1cd1 Qz257 Qz348 Qz2629 Qz281 Qz1dd.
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
Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->
forall after last hp, table_heap_frame call after hp hp ->
(forall key,List.In key storage_globals ->FLOOKUP(globals after)key=FLOOKUP(globals call)key) ->reached creation_body entry process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz15.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")child ->has_word after(strlit "msg")msg ->
opened_child_layout after child ->captured_frame_packet after child ->gas_cell after child 112=panSem.Word msg ->
message_warm_handle after child msg ->linked after ->reg last ->creation_payment_fields after msg fence owns ->linked last.
Definition payment_creation_process :=
(forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->reg z ->creation_payment_fields call msg fence owns ->linked z).
End Creation.

Theorem payment_creation_open input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached Qz15.entry_call start creation_body entry ->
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
assert(Wrapper:reached Qz15.entry_call start message_wrapper(set_locals l(dec_clock o))).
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
End Qz3684.

Module Qz3685.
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
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qz788 Qz190f Qz1cfd Qz1b78 Qz2daa Qz12dc Qzd7d Qz13c3 Qz45e Qz96 Qz136 Qz2dba Qz2dbc Qz13c4 Qzc4 Qze0d Qzd9f Qz26 Qzd6c Qz377 Qz483 Qz1e Qz959 Qz869 Qz2ef Qz7ca Qz36b Qz81c Qzd78 Qz95a Qz375 Qz118d Qz1dd Qz30f Qz1d0 Qz2db7 Qza0 Qz1a8b Qz35a1 Qz35a2 Qz190a Qz18bb Qz18c0 Qz1b47 Qz18d5 Qz2db8 Qz2db9 Qz1c5e Qz1e3 Qzf Qz819 Qz15 Qz1a0 Qzdfe Qz13c7 Qz1e2 Qz1b46 Qz1847 Qz18b3.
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
Import Qzf20.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition startup_effects (Inv:T->Prop) (s:T) lower bs tx msg fence first owns:=
(forall p,reached startup s prologue p ->state_frame p=state_frame s ->
lower<=clock(snd(evaluate(prologue,p))) ->
forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->Qz1d0.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
runtime_tables_owning z bs tx msg fence first owns ->Inv z) /\
(forall x ls z h top value,let en:=set_locals ls(dec_clock x)in
mapped en ->evaluate(emitter,en)=(Some(panSem.Return value),z) ->
table_heap_frame en z h top ->Inv x ->Inv z).

Theorem payment_transfers_closed input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz15.entry_call start startup s ->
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
- exact(ProofBatch0118.Qz2dbc.reached_child_start_record_order start caller(proj1 M)Ch). }
destruct Ordered as(ptr & Name & fp & sp & Fp & Sp & RangeO);rewrite Cur in Name;injection Name as <-.
rewrite frame_slot_offset in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->Qz1d0.entry_call x(strlit "move_ether")args body ls rt ->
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
exact(install_word _ guestAst _ s0 false ltac:(discriminate) D ProofBatch0081.Qz1b78.system_word). }
pose proof(emitter_first_append_layout input ctxt s0 k p en child floorA D (proj1 M) Rp At Ap Fr (AtEmitter site x args Caller Here) Low)as Layout.
pose proof(proj1 Re)as(h & os & fs & warm & Ptr & Al & Max & _).
pose proof(transfer_log_older_words en z h value Me Sys Ptr Max Layout Run)as Words.
destruct(transfer_log_heap_frame en z emitter h value (or_introl eq_refl) Me Ptr Al Max Run Words)as(top & HF & Names & Ix).
split;[|exact(EmitInv x ls z h top value Me Run HF IXold)].
exact(payment_runtime_frame en z bs tx msg fence first owns h top (proj1 Re) HF (caller_table_links_frame x en eq_refl Links)).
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
Import SourceSemantics Parameters.
Import Qzd80 Qzd77 Qz12c Qzd Qz190f Qz2dbe Qzd7d Qz13c3 Qz45e Qz96 Qz26 Qzd6c Qz1e Qz2ef Qz7ca Qz1d0 Qz320b Qz190a Qz1d00 Qz18bb Qz1e32 Qz18d5 Qzf Qz819 Qz15 Qz1847.
Import Qz3685 Qz35a2 Qz18b3.
Import Qz197c.
Import Qz362 Qz136.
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz15.entry_call start startup s ->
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz15.entry_call start startup s ->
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
End Qz3686.

Module Qz3687.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz13c3 Qz97a Qz340 Qz312 Qz136 Qz2e6 Qz12c Qzb0 Qzf Qzd.

Import Qz96 Qz13c4 Qz2044 Qz1e32.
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
End Qz3687.

Module Qz3688.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf1f Qz136 Qz3686 Qz3687 Qz769 Qzf.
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
End Qz3688.

Module Qz3689.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf1f Qz12c Qzb Qzda6 Qz96 Qz26 Qz1e Qzf66 Qzdde Qz7ca Qz1dd Qz1d0 Qz769 Qz86f Qz34e Qz2e4 Qz34c Qzf Qz15 Qz1e2.
Open Scope N_scope.
Import asm.
Import panLang.
Import SourceSemantics Parameters.
Import extra.

Local Opaque guestAst guest_table evaluate.
Theorem receipt_open_links input ctxt s0 k lower after child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start process_child_tail after ->lower<=clock after ->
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
- exfalso;match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl L)as Bad;discriminate Bad end.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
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
End Qz3689.

Module Qz368a.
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
Import Qz9a8 Qzd80 Qz2c1 Qz1aa9 Qz1f17 Qz234e Qz234f Qz9cc Qzd77 Qz12c Qzd Qzb Qz9a9 Qz45e Qz26 Qz1886 Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qza0 Qz205c Qz1e3 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qza12 Qz15 Qz17b6 Qz848 Qz1ccd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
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
Variable builder:Qzd77.builder_region.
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
reached Qz15.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
End Qz368a.

Module Qz368b.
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
Import Qzd80 Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz1a97 Qz2118 Qz1a9e Qz9cc Qz12c Qzd Qz257 Qz258 Qzb Qz1a9f Qz172c Qz172a Qz170b Qz45e Qz1a9c Qz26 Qzd6c Qz1886 Qz8a6 Qz281 Qz1e Qz95b Qz9f8 Qz1abf Qz1ac4 Qz2ef Qz7ca Qz150a Qz3bb Qz1dd Qz1d0 Qz130e Qz368a Qz432 Qzc8c Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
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
reached Qz15.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz26.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_pre_state_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
reached Qz15.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
reached Qz15.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
reached Qz15.entry_call start main sys ->
reached main sys(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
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
unfold Qz12c.gas_cell in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz26.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_pre_state_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(Origin after_block_read en
(Qz1e3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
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
End Qz368b.

Module Qz368c.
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
Import Qz2e9 Qz2c1 Qz2361 Qz2118 Qz21ad Qz2555 Qz1d89 Qzd Qzb Qz2529 Qz45f Qz45e Qz1a9c Qzd6c Qz8a6 Qz1e Qz95b Qz9f8 Qz1d5 Qz2ef Qz7ca Qzb1 Qz1d0 Qz130e Qza0 Qz368b Qzc41 Qza27 Qz205c Qz1e3 Qzf Qzafe Qz15.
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
mapped start ->reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_pre_state_account)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Phase Block Addr Run Time.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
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
D Origin Sys (Qz1e3.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key Tx Bs (Ad _ Addr) Cache Place).
- exact(pre_optional_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qz1e3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows). }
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
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root At)as Site.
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
End Qz368c.

Module Qz368d.
Import Qz265b.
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
Import Qz1cd1 Qz22cc Qzd77 Qzd Qz257 Qzb Qz45e Qz26 Qz9af Qzd6c Qzeba Qz8a6 Qz1e Qz9f8 Qz348 Qz7ca Qz1dd Qz1d0 Qz130e Qz307e Qz368c Qz10c6 Qz30e6 Qz18d5 Qz1e3 Qz8a5 Qzf20 Qzf Qz15 Qza01 Qz18b3 Qzaff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz31cc Qz30e8 Qz3595 Qz3591 Qz1f0b Qz1a70 Qzf20 Qza12 Qz819 Qza01 Qzd6c Qz18d2.

Import Qz3678 Qz31cd Qz1cdf Qz21ad Qzd80 Qz30e7.

Import Qz21cc.
Import Qz1cd5.
Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet (stop:word 64) owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_get_pre_state_account)s msg packet ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
assert(Wrapper:reached Qz15.entry_call start message_wrapper(set_locals ls(dec_clock site))).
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
End Qz368d.

Module Qz368e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2629 Qz12c Qzd Qz258 Qzb Qz2dc2 Qz2dc1 Qz136 Qzd9f Qzd6c Qz1bd Qz1e Qz2ef Qze8f Qz79a Qz3bb Qz1d0 Qza0 Qz30e6 Qz31d6 Qzf Qz1a0.
Import Qz31ea.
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
End Qz368e.

Module Qz368f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Import Qz18e6 Qz18e8 Qz9cc Qz1559 Qz7ca Qzd22 Qzd2e Qz1886 Qz9f8 Qz45e Qz8a6 Qz18e9 Qz1485 Qzd01 Qz1847 Qz160d Qz959 Qz49e Qz4a1 Qz918 Qz487.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qz9cc Qzff3 Qz2be Qzd77 Qzd Qz788 Qzb Qz2da8 Qz2d98 Qz1904 Qz2daa Qz248 Qzd7d Qz45e Qz136 Qz2da9 Qz342 Qzd9f Qz26 Qz9b0 Qz1e Qz9f8 Qz197c Qz348 Qz18e9 Qz1485 Qz2ef Qz7ca Qz81c Qz1b33 Qzf0e Qz1dd Qz1d0 Qz13d0 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf Qz15 Qz1e56 Qz1847 Qz9b.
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

Import Qz18d5 Qz3206 Qz15 Qz1dd Qz1d0 Qz1e Qz1e3 Qza0 Qzb Qz348 Qz250 Qz1e2 Qz2ef Qz9b Qz26 Qz1db.
(* wrapper_packet_origin without its two facts about the return of the message
   call. Every lemma on the way to a driver head uses only the path. The two
   trivial slots keep the shape of the original. *)
Definition wrapper_packet_origin {F}(start:state 64 F)(lower:N) p (en:state 64 F) msg packet:=
exists site ls (ret:state 64 F),let entry:=set_locals ls(dec_clock site)in
reached Qz15.entry_call start invoke_message site /\
Qz1d0.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
(ret=ret /\ lower<=clock site /\
has_word entry(strlit "msg")msg /\heap_ptr_at entry packet /\reached message_wrapper entry p en).

Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->input_nibble_order start pl ->
exists nib,FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz15.entry_call start message_wrapper(set_locals ls(dec_clock site))).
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
assert(Wrapper:reached Qz15.entry_call start message_wrapper(set_locals ls(dec_clock site))).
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
assert(Wrapper:reached Qz15.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R (reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End Qz368f.

Module Qz3690.
(* ReceiptTransferReadFrame for a message call that need not return: the packet origin is
   OpusRangePacketRoute.wrapper_packet_origin. *)
Import Qzf.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Import Qz368f.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import Qz368f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qzd78 Qz18c8 Qz1906 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz18eb Qz18d7 Qz785 Qz489.
Import Qz1905 Qz190a Qz18c6 Qza12 Qza0c.
Local Opaque evaluate guest_table guestAst.

Import Qz2db8 Qz2d98 Qz190a Qz1e91 Qz2d99.
Local Abbreviation getter:=(function_body guestFn_get_account).

Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en key world:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
w2n world<=w2n arr+128 ->w2n world<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz15.entry_call start body en ->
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
End Qz3690.

Module Qz3691.
(* ReceiptTransferLeaf for a message call that need not return: the packet origin is
   OpusRangePacketRoute.wrapper_packet_origin. *)
Import Qz30f.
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
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3690 Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Import Qz368f.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Theorem transfer_leaf_cache input ctxt s0 k lower p (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start p s ->lower<=clock t ->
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
End Qz3691.

Module Qz3692.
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
Import Qzdfe Qz17aa Qz18ba Qzf20 Qz176e Qz1568 Qz13fc Qz1e Qzf Qzd Qzee5 Qz1574 Qz1572 Qzda3 Qz136 Qz96 Qz2d0 Qz819.
Open Scope N_scope.

Import Qz18bb Qza1.
Import Qz1ee1 Qza0 Qza14 Qz489 Qz30f Qz12dc Qz1d0 Qz1dd Qz1e3 Qz959 Qz95a Qz1e2 Qz2ef Qz1a0 Qz9b Qzb.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.

Import Qz35a3 Qz35a4 Qz359e Qz359d Qz30e8 Qz3595 Qz125c Qz375.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3691 Qz1ed3 Qz1ede Qz2db8 Qz190f Qz1e91 Qz18d5 Qz7ca Qz81c Qz1f0b Qz192c Qzd77 Qz15.
Import Qz368f.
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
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
Qz1d0.entry_call x(strlit "move_ether")args move ls rt ->
reached prologue p move (set_locals ls(dec_clock x)) ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Live(set_locals ls(dec_clock x)) ->move_seed (set_locals ls(dec_clock x)).

Lemma move_writer_from_seeds input ctxt s0 k (p:S) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
move_seeds p lower ->cache_prologue_writer Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(B:b=move)by(rewrite(Qz125c.entry_body x _ _ _ _ _ C Enter);reflexivity).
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
End Qz3692.

Module Qz3693.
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
Import Qz1193 Qz163 Qz505 Qz2c1 Qz12c Qzd Qzb Qz118c Qz1e Qzc58 Qz2ef Qza0 Qza1 Qz1dd Qz1d0 Qz822 Qzf Qz1197 Qz170 Qz1a0 Qzdfe Qz1e2 Qz1194 Qzc7 Qz9b.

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
Import Qz10b5.
Import Qzd Qz1ed1 Qzb Qz1ed5 Qz1ed4 Qzd6c Qz63c Qz1d1 Qz1e Qze13 Qz2ef Qz311 Qz95a Qza1 Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qza01 Qz84f Qz1e2.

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

Import Qz10b6 Qz1ed2 Qz1196 Qz1195 Qzdfe Qz1a0 Qz9b Qz12dc Qz959 Qz483.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qzdaa Qza0.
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
End Qz3693.

Module Qz3694.
(* An account transfer keeps the fee links and the untouched storage row. *)
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18e8 Qz9cc Qz13fc Qzd Qz257 Qz45f Qz45e Qz26 Qz1e Qz9f8 Qz7ca Qz1dd Qz1d0 Qz1a8a Qzc8c Qzf20 Qzf Qz15 Qz18e7 Qz18b3 Qzd22 Qzd2e.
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
Import Qzd80 Qz18b7 Qz13fc Qzd77 Qz12c Qzd Qz1908 Qz1909 Qzb Qz18c6 Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qz1a8a Qz1a91 Qz18bb Qz1907 Qzdf4 Qz1a0 Qz89e Qz18b3.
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
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qzb Qz18c6 Qzd85 Qzd7d Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qza1 Qz1a8b Qz34c9 Qz190a Qz18bb Qz18c0 Qz1e8d Qz1a0 Qzdfe Qz190b Qz18b3 Qz18c4.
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
Import Qzdfe Qz17aa Qz18ba Qzf20 Qz176e Qz1568 Qz13fc Qz1e Qzf Qzd Qzee5 Qz1574 Qz1572 Qzda3 Qz136 Qz96 Qz2d0 Qz819.
Import Qz18bb Qza1.
Import Qz1ee1 Qza0 Qza14 Qz489 Qz30f Qz12dc Qz1d0 Qz1dd Qz1e3 Qz959 Qz95a Qz1e2 Qz2ef Qz1a0 Qz9b Qzb.
Import panProps.
Import Qz35a3 Qz35a4 Qz359e Qz359d Qz30e8 Qz3595 Qz125c Qz375.
Import HostMemory.
Import Qz1ed3 Qz1ede Qz2db8 Qz190f Qz1e91 Qz18d5 Qz7ca Qz81c Qz1f0b Qz192c Qzd77 Qz15.


Import Qz30fc Qz360e Qz360f Qz2e71 Qz3610 Qz361a Qz3616 Qz35ab Qz363a Qz3639 Qz3622 Qzed2 Qz1ac2 Qze0e Qz18bb Qz3209 Qz3207 Qz34c9 Qz34ca Qz18e8 Qz18fe.
Import Qz368f Qz3690 Qz3691 Qz3692 Qz3693.
Import Qz957.
Import Qz1847.
Import Qza01.
Import Qz2d98.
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
Local Definition read_calls:=Eval vm_compute in call_closure 5000 [](Qz957.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qz257.entry_ok journal_key read_member)(functions guestAst)=true /\
Qz257.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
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
{ intros q x At;rewrite(proj2(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qz257.run_keeps_key _ _ (proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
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
{ destruct(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)Inside)as(Kb & _).
rewrite(Qz257.run_keeps_key _ _ (proj1 read_count_check)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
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
{ destruct(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At)as(Kb & _).
exact(Qz257.run_keeps_key _ _ (proj1 read_count_check)(child,x)(proj1 Mx) Kb _ _ Ev). }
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
assert(K:Qz257.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qz257.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz15.entry_call start move en ->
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
End Qz3694.

Module Qz3695.
Import Qz3681.
Import Qzd6c.
Import Qz1a8b Qz30e7 Qz31ea Qz18b7 Qz30e6 Qz281.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Import Qz35bd Qz368e Qz2dc1 Qz2dc2 Qz2db8 Qz2044 Qz96 Qz12c Qz2629 Qz257.
Import Qz3676.

Section Creation.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Example after_read_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)after_creation_read)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.


(* The fee suffix changes the child gas words, but keeps its message
   pointer and every word below the old heap cursor. *)
Import Qz1cd5 Qz21cc.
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
2:{ split;[exact(Qz3694.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX (Keys _ (or_introl eq_refl)) Fees)|].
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
End Qz3695.

Module Qz3696.
Import Qz3681.
Import Qz3206.
Import Qz3052 Qz1c59 Qz2df Qz782.
Import Qz2d8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qze0d Qzd9f Qz26 Qz1d1 Qz1e Qz34d Qz2c4 Qz350 Qz3ba Qz9f5 Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz3684 Qz35b9 Qz1a8b Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18d5 Qz1e33 Qz34c Qz1e3 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Import Qz320b.
Import Qzea3 Qz2dc2 Qz3208 Qz3209 Qz1847 Qz45e Qzd80 Qzd7d Qzd77 Qz1bd Qz2d99 Qzf20 Qz819 Qz3050 Qz3688 Qz3689 Qzf1f Qz1e34 Qz3687 Qz96 Qz2dc4 Qz13c3 Qz2da8 Qz870 Qz788 Qz190a Qz2db8 Qz3686 Qz190f.
Import Qz368d Qz304f Qz35a7 Qz359e Qz30e7 Qzd6c Qz136 Qz81c Qz79a Qza01.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Import Qz1cd5.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (depth x fin:S) value key frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
wrapper_packet_origin start lower pre x msg packet ->
reached Qz15.entry_call start depth_prepare depth ->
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
set(watch:=fun a=>Qz819.contained_word msg 176 a \/creation_band tx log owns a).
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
(or_intror(or_intror eq_refl)) ProofBatch0118.Qz2d99.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia) Room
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
End Qz3696.

Module Qz3697.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18e8 Qz9cc Qz13fc Qzd Qz257 Qz45f Qz45e Qz26 Qz1e Qz9f8 Qz7ca Qz1dd Qz1d0 Qz1a8a Qzc8c Qzf20 Qzf Qz15 Qz18e7 Qz18b3 Qzd22 Qzd2e.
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
Import Qzd80 Qz18b7 Qz13fc Qzd77 Qz12c Qzd Qz1908 Qz1909 Qzb Qz18c6 Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qz1a8a Qz1a91 Qz18bb Qz1907 Qzdf4 Qz1a0 Qz89e Qz18b3.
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
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qzb Qz18c6 Qzd85 Qzd7d Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qza1 Qz1a8b Qz34c9 Qz190a Qz18bb Qz18c0 Qz1e8d Qz1a0 Qzdfe Qz190b Qz18b3 Qz18c4.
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
Import Qzdfe Qz17aa Qz18ba Qzf20 Qz176e Qz1568 Qz13fc Qz1e Qzf Qzd Qzee5 Qz1574 Qz1572 Qzda3 Qz136 Qz96 Qz2d0 Qz819.
Import Qz18bb Qza1.
Import Qz1ee1 Qza0 Qza14 Qz489 Qz30f Qz12dc Qz1d0 Qz1dd Qz1e3 Qz959 Qz95a Qz1e2 Qz2ef Qz1a0 Qz9b Qzb.
Import panProps.
Import Qz35a3 Qz35a4 Qz359e Qz359d Qz30e8 Qz3595 Qz125c Qz375.
Import HostMemory.
Import Qz1ed3 Qz1ede Qz2db8 Qz190f Qz1e91 Qz18d5 Qz7ca Qz81c Qz1f0b Qz192c Qzd77 Qz15.


Import Qz30fc Qz360e Qz360f Qz2e71 Qz3610 Qz361a Qz3616 Qz35ab Qz363a Qz3639 Qz3622 Qzed2 Qz1ac2 Qze0e Qz18bb Qz3209 Qz3207 Qz34c9 Qz34ca Qz18e8 Qz18fe.
Import Qz368f Qz3690 Qz3691 Qz3692 Qz3693.
Import Qz957.
Import Qz1847.
Import Qza01.
Import Qz2d98.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qzd77 Qzd Qzb Qz1904 Qzd7d Qz45e Qz26 Qz483 Qz1e Qz18ea Qz2ef Qz7ca Qz81c Qz30f Qz1d0 Qz1a8a Qz3207 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf20 Qzf Qz15 Qzdfe Qz1847 Qz18b3.

Import Qz3694 Qz2d99 Qz2d98.
Open Scope N_scope.
Local Definition read_calls:=Eval vm_compute in call_closure 5000 []
(Qz957.callees(function_body guestFn_account_deployable)++
Qz957.callees(function_body guestFn_get_account)++
Qz957.callees(function_body guestFn_get_pre_state_account)).
Section Reads.
Variable getter:prog 64.
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check (Choice:creation_read_root getter):
List.forallb(Qz257.entry_ok journal_key read_member)(functions guestAst)=true /\
Qz257.keeps_key journal_key read_member getter=true.
Proof. destruct Choice as[->|[->| ->]];vm_compute;split;reflexivity. Qed.

Theorem creation_read_fee (Choice:creation_read_root getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached Qz15.entry_call start getter en ->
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
{ intros q x At;rewrite(proj2(Qz257.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qz257.run_keeps_key _ _ (proj1 Checked)(getter,en)(proj1 Me)(proj2 Checked)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(KeyOwn:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log journal_bytes)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite <-(with_count_same rn mid End).
refine(proj1(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qz2d99.pre_getter_checked]) (fun s=>fee_rows tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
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
{ destruct(Qz257.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)Inside)as(Kb & _).
rewrite(Qz257.run_keeps_key _ _ (proj1 Checked)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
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
{ destruct(Qz257.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)At)as(Kb & _).
exact(Qz257.run_keeps_key _ _ (proj1 Checked)(child,x)(proj1 Mx) Kb _ _ Ev). }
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
assert(K:Qz257.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qz257.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Qz18d5.wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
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
(Qz3206.wrapper_under_output input ctxt s0 k lower getter en msg packet D Origin) Root Room
(fun b len B=>or_introl(Sub b len B)) BK KL Below Addr Operand (conj Gr(proj2 Init)) Run Time Rows).
Qed.
End Reads.
End Qz3697.

Module Qz3698.
Import Qz3681.
Import Qz3206.
Import Qz3052 Qz1c59 Qz2df Qz782.
Import Qz2d8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qze0d Qzd9f Qz26 Qz1d1 Qz1e Qz34d Qz2c4 Qz350 Qz3ba Qz9f5 Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz3684 Qz35b9 Qz1a8b Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18d5 Qz1e33 Qz34c Qz1e3 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Import Qz320b.
Import Qzea3 Qz2dc2 Qz3208 Qz3209 Qz1847 Qz45e Qzd80 Qzd7d Qzd77 Qz1bd Qz2d99 Qzf20 Qz819 Qz3050 Qz3688 Qz3689 Qzf1f Qz1e34 Qz3687 Qz96 Qz2dc4 Qz13c3 Qz2da8 Qz870 Qz788 Qz190a Qz2db8 Qz3686 Qz190f.
Import Qz368d Qz304f Qz35a7 Qz359e Qz30e7 Qzd6c Qz136 Qz81c Qz79a Qza01.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Import Qz35bd Qz3695 Qz3696 Qz31cf Qz2dc1 Qz35b5 Qz257 Qz2c4 Qz3595.
Import Qz368e.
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
Import Qz3676 Qz3697.

Import Qz1cd5.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (depth finish:S) raised v frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
wrapper_packet_origin start lower depth_prepare depth msg packet ->
reached Qz15.entry_call start depth_prepare depth ->scratch_order cap(globals depth) ->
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
D U P Nib Sponge Bl Arr Floor (Qz3206.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source)
(reached_trans _ _ _ _ _ _ Root At) Room Sub BK KL LX Name Query (proj1 L) Read ltac:(lia) Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap
D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia) Room Span Sub Name Query Al Low
C B L F)as(Rev & Next & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q (Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj (fun i Hi=>eq_trans (Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans (ReadBand i Hi) (Band i Hi))))))).
Qed.
End Qz3698.

Module Qz3699.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz31eb Qz31a3 Qz30e7 Qz1b41 Qz2008 Qz1ee8 Qz1f62 Qz7ca Qz769 Qz1d0 Qz2c4 Qz15 Qz1e3 Qz2df Qz81c Qzf20 Qz2d8e Qz19b9 Qz30fc Qz18b7 Qz819.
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
End Qz3699.

Module Qz369a.
Import Qz9e8 Qz1dd.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Import Qz200 Qz201 Qz171.
Import Qzb1.
Import Qz203 Qz205 Qz22.
Import Qz206 Qzbf Qz70.
Import Qz207 Qz202 Qz204.

Import Qz274 Qzfc Qzf9.

Import Qz280 Qz12ce Qz26cd Qzf58 Qz2df Qz13d6 Qz2c4 Qz1e3 Qz15 Qz1d0 Qza0 Qz2ea5.


Import Qz365c.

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
End Qz369a.

Module Qz369b.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz31eb Qz31a3 Qz30e7 Qz1b41 Qz31a0 Qz2008 Qz1ee8 Qz1f62 Qz7ca Qz769 Qz1d0 Qz2c4 Qz15 Qz1e3 Qz2df Qz81c Qzf20 Qz2d8e Qz19b9 Qz30fc Qz18b7 Qz819.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3699 Qz3662 Qz3598 Qz369a Qz32e0 Qz1e Qz1dd Qz1e33 Qz35a7 Qz359e Qz365d Qz2b8d Qz2ba5 Qz360e Qz30e8 Qzd9f Qzf1f Qz352 Qza01 Qz30fc Qz18b3 Qz1518 Qz9b Qz3219 Qz318d.

Theorem creation_reservation input ctxt s0 k cut (entry after head finish:S) rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start driver head ->
unpaired_releases_from Qz15.entry_call start cut ->saved_pair_words Qz15.entry_call start cut ->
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
pose proof(returning_head_ticks head finish rv (path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ At) Run)as Ticks.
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
End Qz369b.

Module Qz369c.
Import Qz3681.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz31eb Qz31a3 Qz30e7 Qz1b41 Qz2008 Qz1ee8 Qz1f62 Qz7ca Qz769 Qz1d0 Qz2c4 Qz15 Qz1e3 Qz2df Qz81c Qzf20 Qz2d8e Qz19b9 Qz30fc Qz18b7 Qz819.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3699 Qz3662 Qz3598 Qz369a Qz32e0 Qz1e Qz1dd Qz1e33 Qz35a7 Qz359e Qz365d Qz2b8d Qz2ba5 Qz360e Qz30e8 Qzd9f Qzf1f Qz352 Qza01 Qz30fc Qz18b3 Qz1518 Qz9b.


Import Qz369b Qz34c Qz19b1 Qz19b5 Qz1e32 Qz1e39 Qze8f Qz3ba Qz35bd.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz3676.
Import Qz1cd5.
Definition creation_prepared (after:S) msg tx log fence frame wide (post:S):=
nonce_fee tx log fence post /\transfer_fields post msg tx fence frame wide /\
(forall i,i+8<=176 ->gas_cell post msg i=gas_cell after msg i) /\
(forall w q,live_cache post w q ->live_cache after w q) /\
forall a,creation_band tx log wide a ->memory post a=memory after a.
Section Sites.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
(* Preparation and its rollback are internal. Only active driver sites remain. *)
Definition replay_sites_for (ready:S->Prop) msg tx log buf dir floor fence first packet stop owns (after last:S) (frame:word 64):=
let live:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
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
Local Abbreviation live:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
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
reached Qz15.entry_call start process_child_tail after ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz369c.

Module Qz369d.
Import Qz3681.
Import Qz3683.
Import Qz1e4b Qz7a1.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz35b2 Qz18dc.
Import Qz35b3 Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Import Qz35bd Qz3698 Qz31ca Qz30e7 Qz2d8e Qz870 Qz788 Qz3075 Qz45e Qz1847.
Import Qz369c Qz3676 Qz3622.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Import Qz1cd5.
Theorem creation_child_return (Post:S->Prop) input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall z,reached process_child_tail after (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz15.entry_call start process_child_tail after ->opened_child_layout after frame ->gas_cell after frame 112=Word msg ->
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
(Qze0d.reached_byte_order _ _ _ _ At) Initial).
+ split;[exact(KeepFee after post Initial Same (reached_domain _ _ _ _ At)
(Qze0d.reached_byte_order _ _ _ _ At) FeeA)|].
split.
2:{ split;[intros i _;unfold gas_cell;now rewrite(f_equal fst Same:memory post=memory after)|].
split;[|intros a _;now rewrite(f_equal fst Same:memory post=memory after)].
intros w q Z;exact(live_cache_same post after w q Z (eq_sym Same)
(eq_sym(reached_domain _ _ _ _ At))(eq_sym(Qze0d.reached_byte_order _ _ _ _ At))). }
exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post frame Initial Same (reached_domain _ _ _ _ At)
(Qze0d.reached_byte_order _ _ _ _ At) Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qze0d.reached_byte_order _ _ _ _ Depth)as Byte.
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
rewrite Bf,Byte;exact(Qze0d.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
split.
{ refine(KeepFee finish post Gf Same _ _ FeeF).
- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
- rewrite Bf,Byte;exact(Qze0d.reached_byte_order _ _ _ _ At). }
split.
2:{ split.
2:{ split;[|intros a W;rewrite(f_equal fst Same:memory post=memory finish),(BandF a W);now rewrite Mem0].
intros w q Z;refine(live_cache_same depth after w q (Back w q _) (eq_sym Eq) (eq_sym Dom) (eq_sym Byte)).
refine(live_cache_same post finish w q Z (eq_sym Same) _ _).
- rewrite Df,Dom;exact(eq_sym(reached_domain _ _ _ _ At)).
- rewrite Bf,Byte;exact(eq_sym(Qze0d.reached_byte_order _ _ _ _ At)). }
intros i Fit;transitivity (gas_cell finish msg i);[unfold gas_cell;now rewrite(f_equal fst Same:memory post=memory finish)|].
rewrite(BankF i Fit);unfold gas_cell;now rewrite Mem0. }
refine(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post frame Gf Same _ _ Ff).
-- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qze0d.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Qz369d.

Module Qz369e.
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
Import Qz2ea5.
(* Results are required only on the edge that clears the loop guard.
   A zero clock alone does not establish a normal driver exit. *)
Theorem terminal_history {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->
(forall x y j,(exists pre,Qzf58.driver_prefix s pre /\live_history Live s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
(eval y frame_guard=Some(ValWord(n2w 0)) ->Result y) /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qzf58.driver_prefix s u ->live_history Live s u ->reached driver s frame_loop u ->(eval u frame_guard=Some(ValWord(n2w 0)) ->Result u) ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact(Before Off)|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl)))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter (More On) L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (history_entry Live s) (reaches_frame_loop s));[cbn[initial_frames frame_guard eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;discriminate|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.
End Qz369e.

Module Qz369f.
Import Qz35c0 Qz31d0 Qz33c8.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.

Import Qz369e Qz35c1 Qz953 Qz274 Qz47d Qz47c Qz1989 Qz26d0 Qz1c43 Qz202.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):

evaluate(frame_step_select,before_selection(dec_clock x))=(None,a) ->
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
evaluate(child_arm,ep)=(None,b) ->
eval (leave_local(dec_clock x)b(strlit "done"))frame_guard=eval x frame_guard.
Proof.
intros Sel Epi Arm.
pose proof(keeps_local_sound(strlit "go") (frame_step_select,before_selection(dec_clock x)) ltac:(vm_compute;reflexivity) _ _ Sel (or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "go") (Qz47d.epilogue_call,a) ltac:(vm_compute;reflexivity) _ _ Epi (or_introl eq_refl))as K2.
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
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



(* A successful last iteration is necessarily a root finish. Child pops
   and dispatch preserve go, even when the remaining clock is zero. *)
Definition terminal_sites (s:S)(Result:S->Prop):=
forall pre a b ep,Qzf58.driver_prefix s pre ->live_history G s pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->G pre ->
reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
state_frame a=state_frame pre ->G a ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz369f.

Module Qz36a0.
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
Import Qz1f0b Qz1cd5 Qz1cdf Qz21cc Qz21ad Qz265b Qz2172 Qzd77 Qz172c Qz1a9c Qz1f6e Qzd6c Qzf0f Qz2e75 Qz3062 Qz30e3 Qz30e2 Qz30e5 Qz1ba7 Qzf20 Qz819 Qza12.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz30e7 Qz30e6 Qz1cde Qza01 Qz31cd Qz32c3 Qz47d Qz3313 Qz18b3 Qz18b7 Qz190f Qz366d Qz1e.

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
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz36a0.

Module Qz36a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qz3673 Qz3672 Qz366e Qz36a0 Qz190f Qz30e2 Qz47d Qz17aa Qz3313 Qzd6c Qz12c Qz366d Qza01.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzd80 Qz18b7 Qz1cd5 Qz193b Qz21cc Qz1a70 Qz1a82 Qz26d0 Qzd77 Qz190f Qz174c Qz174a Qz207 Qz26 Qz13d6 Qzd6c Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qz1d0 Qza0 Qz2e75 Qz1a95 Qz2ea5 Qz31a3 Qz3311 Qz30e2 Qz3312 Qz2de Qzf Qz15 Qz1a0 Qz18b3.
Import Qz47d Qz1a9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1a96 Qzf1f Qz136 Qz3217 Qz2ea6 Qz305f Qz12c Qz332e Qz18bb Qz1928.

Import Qz32f6 Qzd7d Qzd80 Qzd77.
Import Qz32f7.
Import Qz2b8d Qz3316 Qz3318 Qz1935 Qz1934.
Import Qz331b Qz1d8a Qz17d2 Qz1d0 Qz30f.
Import Qzd9f Qz331c.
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
evaluate(Qz47d.epilogue_call,x)=(None,ep) ->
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
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz36a1.

Module Qz36a2.
Import Qz35c0 Qz31d0 Qz33c8.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.

Import Qz369e Qz35c1 Qz953 Qz274 Qz47d Qz47c Qz1989 Qz26d0 Qz1c43 Qz202.

Import Qz369f Qz36a1 Qz3673 Qz3672 Qz366e Qz360b Qz3306 Qz3302 Qz30e2 Qz3050 Qz3217 Qz31a3 Qz35fb Qz17b6 Qzd77 Qzd80 Qzd7d Qz190f Qza01 Qz12c Qz13e3 Qz36a.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
forall pre a b ep,Qzf58.driver_prefix s pre ->live_history G s pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->G pre ->
reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
state_frame a=state_frame pre ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz36a2.

Module Qz36a3.
Import Qz96.
Import Qz35c0 Qz31d0 Qz33c8.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.

Import Qz369e Qz35c1 Qz953 Qz274 Qz47d Qz47c Qz1989 Qz26d0 Qz1c43 Qz202.

Import Qz369f Qz3673 Qz3672 Qz366e Qz360b Qz3306 Qz3302 Qz30e2 Qz3050 Qz3217 Qz31a3 Qz35fb Qz17b6 Qzd77 Qzd80 Qzd7d Qz190f Qza01 Qz12c Qz13e3 Qz36a.
Import Qz36a2 Qz36a1 Qz136 Qz17aa Qz257.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End Qz36a3.

Module Qz36a4.
Import Qz1518.
Import Qz18b7 Qz34f4.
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
Import Qz80b Qz12c Qzd9f Qz2df Qz81c Qz3051 Qz3050 Qz3052 Qz2db5 Qz782 Qzf Qz819 Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz365b.
Import Qz35bd.
Import Qzd7d Qzd80.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz365d Qz35fb Qz359e Qz338d.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3541 Qz353f Qz353b Qz353c Qz3206 Qz1847.
Import Qz35c1 Qz3301 Qz19b9 Qz14fd Qza12 Qz3595 Qz2b8d Qz35be Qz360b Qz19b5 Qz19b1 Qz3302.
Import Qz3661 Qz3310 Qz3303 Qz2ba5 Qz3552.
Import Qz3662 Qz36a3 Qz36a2 Qz3673 Qz265b.
Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem reserved_root_data input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36a4.

Module Qz36a5.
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
Import Qz3075 Qz2e9 Qz22cc Qz2431 Qzd77 Qz12c Qzd Qzb Qz2f12 Qz190f Qz2d8d Qz2d90 Qz18d8 Qz186a Qz45e Qz26 Qzd6c Qz1d1 Qz1e Qz34d Qz350 Qz348 Qz2ef Qz7ca Qz2041 Qz169d Qz1d0 Qz31da Qz31e9 Qz31cf Qz307e Qz304f Qz10c6 Qz30e6 Qz31ca Qz2dc7 Qz18d5 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz18b3.
Import Qz31ea.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz31ce Qz31cd.
Import Qz34d7.
Import Qz367c Qz367d.
Import Qz176e Qz1a0 Qz18c0 Qz18b7.
Import Qzd80 Qzd77 Qz12c Qzd Qzb Qz2d8c Qz190f Qz2d8d Qz2da6 Qz2d98 Qz2da5 Qz45f Qzd7d Qz45e Qz96 Qz26 Qzd6c Qz1e Qz2d95 Qz1e45 Qz2ef Qz7ca Qz2041 Qz2dc5 Qz81c Qz1d0 Qza14 Qza0 Qza1 Qz190a Qz2da4 Qz2dc7 Qz2d9b Qz18bb Qz1e8d Qz2d96 Qz18d5 Qz18d2 Qz1905 Qz2d99 Qz1e3 Qzf20 Qz819 Qzd44 Qz15 Qza01 Qz1847.
Import Qz1d1 Qz350 Qz34d.
Import Qz35a7 Qz2db8 Qz2dc6 Qzdfe Qz17aa Qz2d8e.

Import Qz3676 Qz3694.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Theorem marked_nonce_fee input ctxt s0 k lower (entry s t:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
Qz18d5.wrapper_packet_origin start lower creation_body entry msg packet ->
reached Qz15.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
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
assert(Visit:reached Qz34d.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).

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
assert(O:Qz18d5.wrapper_packet_origin start lower (function_body guestFn_get_account) u msg packet).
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
End Qz36a5.

Module Qz36a6.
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
Import HostMemory.
Import Qz3676 Qz3615 Qzd6c.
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
End Qz36a6.

Module Qz36a7.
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
Import Qz3075 Qz2e9 Qz22cc Qz2431 Qzd77 Qz12c Qzd Qzb Qz2f12 Qz190f Qz2d8d Qz2d90 Qz18d8 Qz186a Qz45e Qz26 Qzd6c Qz1d1 Qz1e Qz34d Qz350 Qz348 Qz2ef Qz7ca Qz2041 Qz169d Qz1d0 Qz31da Qz31e9 Qz31cf Qz307e Qz304f Qz10c6 Qz30e6 Qz31ca Qz2dc7 Qz18d5 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz18b3.
Import Qz31ea.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz31ce Qz31cd.
Import Qz34d7.
Import Qz367c Qz367d.
Import Qz176e Qz1a0 Qz18c0 Qz18b7.
Import Qzd80 Qzd77 Qz12c Qzd Qzb Qz2d8c Qz190f Qz2d8d Qz2da6 Qz2d98 Qz2da5 Qz45f Qzd7d Qz45e Qz96 Qz26 Qzd6c Qz1e Qz2d95 Qz1e45 Qz2ef Qz7ca Qz2041 Qz2dc5 Qz81c Qz1d0 Qza14 Qza0 Qza1 Qz190a Qz2da4 Qz2dc7 Qz2d9b Qz18bb Qz1e8d Qz2d96 Qz18d5 Qz18d2 Qz1905 Qz2d99 Qz1e3 Qzf20 Qz819 Qzd44 Qz15 Qza01 Qz1847.
Import Qz1d1 Qz350 Qz34d.
Import Qz35a7 Qz2db8 Qz2dc6 Qzdfe Qz17aa Qz2d8e.
Import Qz36a5 Qz36a6 Qz3676 Qz3622.
Theorem creation_prefix_fee input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached Qz15.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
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
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18d8.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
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
End Qz36a7.

Module Qz36a8.
(* ReceiptCacheStart with the journal counter among the kept globals. *)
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

Import Qz1574 Qz258 ProtectedGlobal.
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
End Qz36a8.

Module Qz36a9.
(* The journal steps also keep the recipient and access-table words of an ordinary message. *)
Import Qz18b8.
Import Qz3637 Qz3639 Qz30fc Qz360e Qz360f Qz3109 Qzd7b Qz1bd Qz18c4 Qzf20 Qz2e71.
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
Import Qzd80 Qz18b7 Qz1a7b Qz13fc Qzd77 Qz12c Qzd Qzb Qz190f Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qzf0f Qz1a8a Qz1a91 Qz18bb Qz1907 Qz18c0 Qz1a7c Qzdf4 Qz819 Qz848 Qz1a0 Qz89e Qz18b3.
Import alignment.
Import Qz3611 Qza0.
Import lemmas.
Import Qz35a9 Qz3610 Qz30fc Qz360e Qzdec Qz281 Qzd6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz85b Qz12c Qzd Qz257 Qz4f8 Qze9e Qzb Qz791 Qzde1 Qz12dc Qzd7d Qz37d Qz96 Qz136 Qze0d Qz176e Qzd9f Qz18cb Qz483 Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz18d6 Qz18dd Qz2ef Qz36b Qze8f Qze16 Qzda3 Qz30f Qz1d0 Qza14 Qz489 Qza1 Qz18ce Qz1773 Qz18d5 Qz34c Qz1e3 Qzf20 Qzf Qz15 Qz9f4 Qz1a0 Qz209 Qz1e3b.
Import Qz2c90 Qz35a0 Qz35a8 Qz35a7 Qz30e8 Qz3595 Qz359e Qz9b.
Import HostMemory.
Import Qz316d Qz35d6 Qz1723 Qz1210 Qz819 Qz89e Qzf0f.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.
Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Import Qzdff.
Import Qzd.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.
Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Import Qz35ab Qz3614 Qzf8b Qz1f34 Qz1e Qz1dd Qz1e3 Qzb Qz3c6 Qz847.
Import Qz1a91 Qz3615 Qz1a8f Qz80b Qzf12 Qz1a69 Qz1210 Qz316d Qz1723 Qza0c Qz18c3 Qz84d.
Import Qz360e Qz360f Qz3610 Qz361a Qz3616 Qz3639 Qz363a Qz3622 Qz3649.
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
destruct(Qz3622.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F & U).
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
destruct(Qz3610.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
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
destruct(Qz361a.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe & U).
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
destruct(Qz3616.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe & U).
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
destruct(Qz3639.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe & U).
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
destruct(Qz3649.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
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
End Qz36a9.

Module Qz36aa.
(* An account transfer keeps the fee links and the untouched storage row. *)
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18e8 Qz9cc Qz13fc Qzd Qz257 Qz45f Qz45e Qz26 Qz1e Qz9f8 Qz7ca Qz1dd Qz1d0 Qz1a8a Qzc8c Qzf20 Qzf Qz15 Qz18e7 Qz18b3 Qzd22 Qzd2e.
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
Import Qzd80 Qz18b7 Qz13fc Qzd77 Qz12c Qzd Qz1908 Qz1909 Qzb Qz18c6 Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qz1a8a Qz1a91 Qz18bb Qz1907 Qzdf4 Qz1a0 Qz89e Qz18b3.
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
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qzb Qz18c6 Qzd85 Qzd7d Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qza1 Qz1a8b Qz34c9 Qz190a Qz18bb Qz18c0 Qz1e8d Qz1a0 Qzdfe Qz190b Qz18b3 Qz18c4.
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
Import Qzdfe Qz17aa Qz18ba Qzf20 Qz176e Qz1568 Qz13fc Qz1e Qzf Qzd Qzee5 Qz1574 Qz1572 Qzda3 Qz136 Qz96 Qz2d0 Qz819.
Import Qz18bb Qza1.
Import Qz1ee1 Qza0 Qza14 Qz489 Qz30f Qz12dc Qz1d0 Qz1dd Qz1e3 Qz959 Qz95a Qz1e2 Qz2ef Qz1a0 Qz9b Qzb.
Import panProps.
Import Qz35a3 Qz35a4 Qz359e Qz359d Qz30e8 Qz3595 Qz125c Qz375.
Import HostMemory.
Import Qz1ed3 Qz1ede Qz2db8 Qz190f Qz1e91 Qz18d5 Qz7ca Qz81c Qz1f0b Qz192c Qzd77 Qz15.


Import Qz30fc Qz360e Qz360f Qz2e71 Qz3610 Qz361a Qz3616 Qz35ab Qz363a Qz3639 Qz3622 Qzed2 Qz1ac2 Qze0e Qz18bb Qz3209 Qz3207 Qz34c9 Qz34ca Qz18e8 Qz18fe.
Import Qz36a9.
Import Qz368f Qz3690 Qz3691 Qz3692 Qz3693.
Import Qz957.
Import Qz1847.
Import Qza01.
Import Qz2d98.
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
Local Definition read_calls:=Eval vm_compute in call_closure 5000 [](Qz957.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qz257.entry_ok journal_key read_member)(functions guestAst)=true /\
Qz257.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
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
{ intros q x At;rewrite(proj2(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qz257.run_keeps_key _ _ (proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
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
{ destruct(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)Inside)as(Kb & _).
rewrite(Qz257.run_keeps_key _ _ (proj1 read_count_check)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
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
{ destruct(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At)as(Kb & _).
exact(Qz257.run_keeps_key _ _ (proj1 read_count_check)(child,x)(proj1 Mx) Kb _ _ Ev). }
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
assert(K:Qz257.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qz257.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz15.entry_call start move en ->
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
End Qz36aa.

Module Qz36ab.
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
Import Qz1cd5 Qz21cc Qz26a9 Qz13fc Qz12c Qza0 Qzf0f Qz2ba6 Qzf20 Qzf Qz819 Qza12 Qz1a57 Qz1a0 Qza0c Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f5c Qz1f58 Qz96 Qz1bd Qzc46 Qz2bc3.


Import Qzdfe Qz35a4.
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
End Qz36ab.

Module Qz36ac.
Import Qz3681.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd.

Import Qz248 Qz34e.
Import Qz10f9 Qz342.
Import Qz1149 Qz15 Qzcf9 Qzcf0 Qz9b0.
Import Qz10fa.
Import Qz3ba Qz2c4.
Import Qz1159 Qz33f.
Import Qz2d0 Qz2e3 Qz340 Qz12c Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18bb Qz18c0 Qzf20 Qzdfe Qzda3 Qz15c2 Qz15c3 Qzd9f Qz312 Qz1d1 Qz3ba Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz26 Qzb Qz1a0 Qz9b Qz7ca Qz377 Qz136 Qz3bb Qz2c4 Qz5dd Qze0d Qz209 Qz2ef Qzede Qz819.

Import Qz1237 Qz1e33 Qz1e32 Qz369c Qz3676 Qz35a7 Qz30e8 Qz3596 Qz1810 Qz35a4 Qz3595 Qz359e Qzd6c Qz96.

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

Import Qz1cd5 Qz36ab.
Section Origin.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Theorem creation_start_origin input ctxt s0 k post head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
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
exact(Qz3694.fee_rows_growth post launch bs tx log msg fence first wide h h (proj1 Reg) Fence HF Below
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
End Qz36ac.

Module Qz36ad.
(* The fee links and the untouched storage row at the driver head of an ordinary message. *)
Import Qz1e4b Qz7a1.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.

Import Qz18dc.

Import Qzd80 Qzd77 Qza01.

Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.
Import Qz368f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Import Qz368f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.

Import alignment.
Import Qz340.
Import Qz35bd Qz3692.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz9b.
Import Qz9d.
Import Qzede.
Import Qzc4.
Import Qz9c.
Import Qz377.

Import Qzd6c.
Import Qz359e Qz30fc Qz360e Qz360f Qz3610 Qz361a Qzed2 Qze0e Qz261a Qz2629 Qz3694 Qz36a8.
Import Qz36a9 Qz36aa.

Import Qz1dd.
Import Qzda0.
Import Qz78f.
Import Qz1b7c.
Import Qz95a.
Import Qz36ac Qz369c Qz3676 Qz1e32.
Import Qz368f.
Section Words.
Context {message_words:MessageWords}.
(* A precompile call at the root keeps every word from the witness cache up. *)
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached Qz15.entry_call start prologue p ->active_child p child ->frame_record child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->calls_here site(strlit "run_precompile")args ->
Qz1d0.entry_call x(strlit "run_precompile")args b ls rt ->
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
assert(B:b=precompile_dispatch)by(rewrite(Qz125c.entry_body x _ _ _ _ _ C Enter);reflexivity).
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


Import Qz1847 Qz45e.
Theorem creation_started_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (post x en mid head:state 64 HostMemory.HostMemory) child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
unpaired_releases_from Qz15.entry_call start cut ->saved_pair_words Qz15.entry_call start cut ->payment_seeds start cut ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Qz18d5.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post (function_body guestFn_modify_state_commit) q ->creation_journal_names q log) ->
reached Qz15.entry_call start prepared post ->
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
assert(RX:reached Qz15.entry_call start process_launch_tail x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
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
assert(O:Qz18d5.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qz35a6.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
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
assert(B0:b=function_body guestFn_move_ether)by(rewrite(Qz125c.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x0 y0 (strlit "move_ether") args _ ls rt v C ltac:(vm_compute;reflexivity) Enter Run0 Flow)as(value & ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr & sender & recipient & Sn & Rc & QS & QR).
assert(O0:Qz368f.wrapper_packet_origin start cut (function_body guestFn_move_ether) (set_locals ls(dec_clock x0)) msg packet).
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
assert(B0:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz125c.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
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
End Qz36ad.

Module Qz36ae.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd.

Import Qz248 Qz34e.
Import Qz10f9 Qz342.
Import Qz1149 Qz15 Qzcf9 Qzcf0 Qz9b0.
Import Qz10fa.
Import Qz3ba Qz2c4.
Import Qz1159 Qz33f.
Import Qz2d0 Qz2e3 Qz340 Qz12c Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18bb Qz18c0 Qzf20 Qzdfe Qzda3 Qz15c2 Qz15c3 Qzd9f Qz312 Qz1d1 Qz3ba Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz26 Qzb Qz1a0 Qz9b Qz7ca Qz377 Qz136 Qz3bb Qz2c4 Qz5dd Qze0d Qz209 Qz2ef Qzede Qz819.

Import Qz1237 Qz1e33 Qz1e32 Qz369c Qz3676 Qz35a7 Qz30e8 Qz3596 Qz1810 Qz35a4 Qz3595 Qz359e Qzd6c Qz96.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz34c Qz2659 Qz341 Qz1159.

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
End Qz36ae.

Module Qz36af.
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
Import Qz793 Qz483 Qz859 Qz85b Qz78f Qz505 Qza1 Qza2 Qz3ba Qz791 Qz785 Qz489 Qz864 Qz487 Qz4f8 Qz136 Qz2e6 Qz9c Qz9d Qzc4 Qz12c Qzb Qz37d Qz257 Qz1d0 Qz30f Qz1dd Qz2ef Qz1e Qz256 Qz15 Qzf Qzd Qz255 Qzc0 Qz190 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque guest_table guestAst.
Import Qz13c6 Qzef7 Qz96 Qzd9f Qzef8 Qz4c7 Qz197c Qz1b3c Qz1b34 Qz78d Qz36b Qzec0 Qz26 Qz45f Qz1e3 Qz30c Qz7ca Qzaf Qz95b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9f5 Qz1b40 Qz1b3d Qz861 Qz1b41 Qz31a0 Qz136 Qz1fea Qz15 Qz1e Qzd Qzf Qz1d0 Qz45f Qz26 Qzb Qz12c Qz1e3 Qza0 Qz375 Qz791 Qz79a Qz85a Qz85e Qz85d Qz85c Qz858 Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz30f Qz7a4 Qz789 Qz1b3c Qz1c84 Qz13cc Qz1c85 Qz7ca Qz2c4 Qz3ba Qz255 Qza1 Qz1dd Qz85b Qz85f Qz860 Qz257 Qz37d Qz1c83 Qz1c73.
Import Qz2ef Qz96 Qz12dc Qz1ffb Qz1ca6.
Open Scope N_scope.
Import Qz1feb Qz1ffb.
Import Qz796 Qzed Qzec0 Qzd9f Qz9eb Qz86f Qz9f5 Qz875 Qzaf Qza01 Qz136 Qz1f79 Qz876 Qz2d0 Qz4f8 Qz13c7 Qz9f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz793 Qz483 Qz859 Qz85b Qz78f Qz505 Qza1 Qza2 Qz3ba Qz791 Qz785 Qz489 Qz864 Qz487 Qz4f8 Qz136 Qz2e6 Qz9c Qz9d Qzc4 Qz12c Qzb Qz37d Qz257 Qz1d0 Qz30f Qz1dd Qz2ef Qz1e Qz256 Qz15 Qzf Qzd Qz255 Qzc0 Qz190 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque guest_table guestAst.
Import Qz13c6 Qzd9f Qzef8 Qz4c7 Qz78d Qz36b Qz26 Qz1e3 Qzaf Qz95b.
Import Qz2c4 Qz1b3d Qz1b34 Qz197c Qz1b3c Qz1b3e Qz1b40 Qz11fa Qz1b41 Qz31a0 Qze6e Qz85a Qz853 Qz870 Qzec0 Qzef7 Qza1.
Import Qz361e Qz3620 Qz1e5c Qz1de3 Qz1dab Qz1dc4 Qz1dc1 Qz85c Qz847 Qz186a Qz487 Qz190 Qza0.
Import Qz1847 Qz45e.
Import Qz361f Qz1839 Qzf20 Qz30c Qz7ca Qz18d5 Qz1e47.
Import Qz1e4b Qz7a1.
Import Qz1e50 Qze9e Qz1e48 Qz35bd Qze0d.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz35b2 Qz18dc.
Import Qz35b3 Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.
Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Import Qz1847 Qz45e.
Import Qz1839 Qzf20 Qz30c Qz7ca Qz18d5 Qz1e47.
Import Qz1e4b Qz7a1.
Import Qz1e50 Qze9e Qz1e48 Qze0d.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz18dc.
Import Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz190f.
Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Import Qz1e4b Qz7a1.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz18dc.
Import Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz190f.
Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Import Qz3654 Qz3ba.
Open Scope N_scope.
Import Qz3621 Qz3611 Qz3622 Qzeb Qz6f Qz360e Qz360f Qz30fc.
Import Qz1b3d Qz2018.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2008.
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
Qzef7.word_locals s ->word_value e=true ->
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
(forall p s,reached depth_prepare en p s ->Qzef7.word_locals s) ->depth_prepare_outcome_cells en a ->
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
End Qz36af.

Module Qz36b0.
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

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz13e8 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qzfc5 Qz26 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz1e Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qz7ca Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz31a0 Qz95c Qz1d0 Qza0 Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qzf Qz15 Qz6f Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Import Qz318d.
Import Qz31c0 Qz31bd Qz31bc.
Open Scope N_scope.

Local Opaque guest_table guestAst evaluate.

Import Qz1b99 Qz1ba1 Qz21d3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* cells *)
Theorem head_prologue_fields input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start cut ->saved_pair_words Qz15.entry_call start cut ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz15.entry_call start prologue en ->state_frame en=state_frame x ->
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
assert(Target:b=precompile_dispatch)by(rewrite(Qz125c.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt s0 k site y args ls rt ev a o z D
(Qz1e3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good).
Qed.

(* The depth, message and warm-table cells of the child at its launch. *)
Theorem start_call_cells input ctxt s0 k lower (x y:state 64 HostMemory.HostMemory) ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1+1) ->completed_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
reached Qz15.entry_call start process_launch_tail x ->active_child x ev ->lower+1<=clock y ->
evaluate(Qz312.start_call,x)=(None,y) ->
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
(Qz1e3.reached_trans _ _ _ _ _ _ At(Qz1e3.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
cbn in Ii;destruct Ii as[<-|[<-|[<-|[<-|[]]]]];[left;right;exists 16;split;[tauto|reflexivity]|right;exists 112;split;[tauto|reflexivity]|left;right;exists 168;split;[tauto|reflexivity]|left;right;exists 176;split;[tauto|reflexivity]]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qz36b0.

Module Qz36b1.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd.

Import Qz248 Qz34e.
Import Qz10f9 Qz342.
Import Qz1149 Qz15 Qzcf9 Qzcf0 Qz9b0.
Import Qz10fa.
Import Qz3ba Qz2c4.
Import Qz1159 Qz33f.
Import Qz2d0 Qz2e3 Qz340 Qz12c Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18bb Qz18c0 Qzf20 Qzdfe Qzda3 Qz15c2 Qz15c3 Qzd9f Qz312 Qz1d1 Qz3ba Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz26 Qzb Qz1a0 Qz9b Qz7ca Qz377 Qz136 Qz3bb Qz2c4 Qz5dd Qze0d Qz209 Qz2ef Qzede Qz819.

Import Qz1237 Qz1e33 Qz1e32 Qz369c Qz3676 Qz35a7 Qz30e8 Qz3596 Qz1810 Qz35a4 Qz3595 Qz359e Qzd6c Qz96.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz341 Qz1159.


Import Qz2c1 Qz1e2 Qz36ae Qz36ac Qz369a Qz36af Qz36b0 Qz32e0 Qz1f62 Qz3689 Qz9f5 Qz2dad Qz822 Qz257 Qzda0 Qzf1f Qz769 Qz2d0 Qz2e3 Qz340 Qz2659 Qz34c.
Import panLang.
Local Opaque evaluate guest_table guestAst.

Theorem creation_start_path input ctxt s0 k lower (post last head finish:S) child out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prepared post ->active_child post child ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->
reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
exists x y,reached Qz15.entry_call start process_launch_tail x /\active_child x child /\
evaluate(Qz312.start_call,x)=(None,y) /\state_frame head=state_frame y /\lower+1<=clock y /\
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
destruct(returning_sequence Qz312.start_call driver_tail s t _ eq_refl Actual)as(next & Call & Tail).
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
End Qz36b1.

Module Qz36b2.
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

Import Qz505 Qz85b Qz12c Qzd Qz257 Qz4f8 Qz788 Qzb Qz85c Qz1ffb Qz791 Qz1b3d Qz13c6 Qz793 Qz85a Qz2e6 Qz45f Qz12dc Qz37d Qz96 Qz2d0 Qz136 Qz9c Qzc4 Qz1b40 Qz256 Qzd9f Qz26 Qz30c Qz3c6 Qzef7 Qz1e Qz2c4 Qz864 Qzef8 Qz3ba Qz11fa Qz9f5 Qz1b3e Qz4c7 Qzef0 Qz2ef Qz7ca Qzeb Qz36b Qzec0 Qz79a Qz2018 Qz1dd Qz1b41 Qz31a0 Qz30f Qz1d0 Qza14 Qz489 Qza1 Qz31c0 Qz3622 Qz319d Qz319f Qz31bf Qz31c1 Qz785 Qz859 Qze6e Qza2 Qz1b3c Qz1e3 Qzf Qz1ca6 Qz876 Qz15 Qz6f Qz190 Qz1e2 Qz255.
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
Qzef7.word_locals s ->word_value e=true ->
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
(forall p s,reached depth_prepare en p s ->Qzef7.word_locals s) ->depth_prepare_outcome_cells en a ->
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
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_authorizations start lower ->
forall s en fin ev rec v,
reached Qz15.entry_call start preparation s ->active_child s ev ->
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
assert(Init:Qzef7.word_locals start).
{ change(Qzef7.word_locals s0);eapply declarations_keep_word_locals;[exact D|apply wl_empty]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i & Fits & ->);rewrite frame_slot_offset by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(link_field_offset _ _ Field)as(i & Fits & ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz1d0.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_link_field en fin ev msg v a Me A V Cells Fr Ext Field);[| |exact Run].
- intros p x At;exact(proj1(reached_word_locals Qz15.entry_call start p x (proj1 M) eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+ exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qz256.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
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
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->
reached Qz15.entry_call start preparation p ->opened_child_layout p ev ->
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
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->depth_operand_fields start lower.
Proof.
intros D start U P Setters (_ & Ret).
exact(return_guarded_depth_operands input ctxt s0 k lower D U P Setters
(return_preparation_field_authorizations input ctxt s0 k lower _(fun ev a H=>or_introl H)D
(return_prepared_authorization_fields input ctxt s0 k lower D U P Ret))).
Qed.
End Qz36b2.

Module Qz36b3.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd.

Import Qz248 Qz34e.
Import Qz10f9 Qz342.
Import Qz1149 Qz15 Qzcf9 Qzcf0 Qz9b0.
Import Qz10fa.
Import Qz3ba Qz2c4.
Import Qz1159 Qz33f.
Import Qz2d0 Qz2e3 Qz340 Qz12c Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18bb Qz18c0 Qzf20 Qzdfe Qzda3 Qz15c2 Qz15c3 Qzd9f Qz312 Qz1d1 Qz3ba Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz26 Qzb Qz1a0 Qz9b Qz7ca Qz377 Qz136 Qz3bb Qz2c4 Qz5dd Qze0d Qz209 Qz2ef Qzede Qz819.

Import Qz1237 Qz1e33 Qz1e32 Qz369c Qz3676 Qz35a7 Qz30e8 Qz3596 Qz1810 Qz35a4 Qz3595 Qz359e Qzd6c Qz96.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz341 Qz1159.


Import Qz2c1 Qz1e2 Qz36ae Qz36ac Qz369a Qz36af Qz36b0 Qz32e0 Qz1f62 Qz3689 Qz9f5 Qz2dad Qz822 Qz257 Qzda0 Qzf1f Qz769 Qz2d0 Qz2e3 Qz340 Qz2659 Qz34c.
Import panLang.
Local Opaque evaluate guest_table guestAst.


Import Qz36b1 Qz37d Qz2dad Qz1e34 Qzf20 Qzd80 Qz12c Qzd6c Qz32e0 Qz36b2 Qz318d Qz1b41 Qz31a0.
Theorem creation_head_cells input ctxt s0 k lower (p post last head finish:S) child out msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->payment_seeds start lower ->
reached Qz15.entry_call start process_child_tail p ->opened_child_layout p child ->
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
pose proof(run_keeps_key _ _ (proj1 active_writer_table)(Qz312.start_call,x)(proj1 Mx) eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Link|].
split;[|rewrite All by(cbn;auto);exact Zero].
destruct Links as(A & B);unfold child_message_links in *.
change(theWord(gas_cell p child 168)=theWord(gas_cell p msg 152))in A;change(theWord(gas_cell p child 176)=theWord(gas_cell p msg 160))in B.
change(theWord(gas_cell head child 168)=theWord(gas_cell head msg 152) /\theWord(gas_cell head child 176)=theWord(gas_cell head msg 160)).
rewrite !All,!Words by(cbn;auto);exact(conj A B).
Qed.
End Qz36b3.

Module Qz36b4.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz31eb Qz31a3 Qz30e7 Qz1b41 Qz2008 Qz1ee8 Qz1f62 Qz7ca Qz769 Qz1d0 Qz2c4 Qz15 Qz1e3 Qz2df Qz81c Qzf20 Qz2d8e Qz19b9 Qz30fc Qz18b7 Qz819.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3699 Qz3662 Qz3598 Qz369a Qz32e0 Qz1e Qz1dd Qz1e33 Qz35a7 Qz359e Qz365d Qz2b8d Qz2ba5 Qz360e Qz30e8 Qzd9f Qzf1f Qz352 Qza01 Qz30fc Qz18b3 Qz1518 Qz9b.


Import Qz369b Qz34c Qz19b1 Qz19b5 Qz1e32 Qz1e39 Qze8f Qz3ba Qz35bd.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz3676.
Import Qz369c Qz36ad Qz36ac Qzd7d Qzd77 Qz18d5 Qz45e Qz1847 Qz36a9.
Import Qz36b3 Qz1e34 Qz3689 Qz9f5 Qz1810 Qz136 Qzb Qzf.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall p q,reached process_child_tail after p q ->creation_journal_names q log) ->
reached Qz15.entry_call start process_child_tail after ->lower<=clock last ->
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
End Qz36b4.

Module Qz36b5.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.


Import Qz2b8d Qz1567 Qzdfe.

Import Qz2b82 Qz2b8e Qz2bc2.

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
End Qz36b5.

Module Qz36b6.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.


Import Qz2b8d Qz1567 Qzdfe.

Import HostMemory.
Import Qz190f Qzd6c Qz1566 Qz36b5 Qz1532 Qz1943 Qzd7d Qzd80 Qzf20 Qz1e3a Qzdfe Qz14fe.
Import Qz2b8d Qz14fd Qz14ff Qz1770 Qz1509 Qz1507 Qz160e Qz145a Qzf0f Qz1773 Qz18cb.
Import Qza12.
Import Qz1565.
Import Qzd81.
Import Qzc45.
Import Qz14d4.
Import Qza0c.
Import Qz81e.
Import Qz18ca.
Import Qz84d.
Import Qz89e.

(* The words that fix the account directory and its index at one state. *)
Definition frozen_piece (s:state 64 HostMemory.HostMemory) dir parts records zones index (b:word 64) len:=
exists hp,heap_ptr_at s hp /\(directory_read_piece s hp dir parts records zones b len \/instance_segments index b len).

Import Qz2b8e Qz2bc2.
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
unfold array_capacity,Qza12.table_stride in *;nia. }
pose proof(proj1(Idx index Name Ready b len P)).
pose proof(reusable_table_start p hp index b len ReadIx P).
lia.
Qed.
End Qz36b6.

Module Qz36b7.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.


Import Qz2b8d Qz1567 Qzdfe.

Import HostMemory.
Import Qz190f Qzd6c Qz1566 Qz36b5 Qz1532 Qz1943 Qzd7d Qzd80 Qzf20 Qz1e3a Qzdfe Qz14fe.
Import Qz2b8d Qz14fd Qz14ff Qz1770 Qz1509 Qz1507 Qz160e Qz145a Qzf0f Qz1773 Qz18cb.
Import Qza12.
Import Qz1565.
Import Qzd81.
Import Qzc45.
Import Qz14d4.
Import Qza0c.
Import Qz81e.
Import Qz18ca.
Import Qz84d.
Import Qz89e.


Import Qz36b6 Qz1869 Qzd8c Qzd7b Qz84b Qzd7f.
Import ListNotations.

Import Qz2b8e Qz2bc2.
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
End Qz36b7.

Module Qz36b8.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.


Import Qz2b8d Qz1567 Qzdfe.

Import HostMemory.
Import Qz190f Qzd6c Qz1566 Qz36b5 Qz1532 Qz1943 Qzd7d Qzd80 Qzf20 Qz1e3a Qzdfe Qz14fe.
Import Qz2b8d Qz14fd Qz14ff Qz1770 Qz1509 Qz1507 Qz160e Qz145a Qzf0f Qz1773 Qz18cb.
Import Qza12.
Import Qz1565.
Import Qzd81.
Import Qzc45.
Import Qz14d4.
Import Qza0c.
Import Qz81e.
Import Qz18ca.
Import Qz84d.
Import Qz89e.


Import Qz36b6 Qz1869 Qzd8c Qzd7b Qz84b Qzd7f.
Import ListNotations.


Import Qz348 Qz209 Qze0d Qzf Qz257 Qz172e Qz1d0 Qz3681.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition no_builder_init (f:mlstring):bool:=(no_fresh_tx f &&negb(bool_decide(f=strlit "bal_init")))%bool.
Example account_names_closed:List.forallb(Qz257.entry_ok (strlit "bal_accounts") no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_closed:List.forallb(Qz257.entry_ok (builder_index_name false) no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example account_names_route:keeps_key (strlit "bal_accounts") no_builder_init Qz348.route_site=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_route:keeps_key (builder_index_name false) no_builder_init Qz348.route_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_route_frozen (route t:S) q bs tx log msg fence first packet stop (owns:word 64->N->Prop) dir parts records zones index:
mapped route ->reached Qz348.route_site route q t ->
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
(Qze0d.reached_byte_order _ _ _ _ Path)
(proj2(reached_keeps_key _ _ account_names_closed _ _ _ _ (proj1 M) account_names_route Path))
(proj2(reached_keeps_key _ _ index_names_closed _ _ _ _ (proj1 M) index_names_route Path)) _).
intros b len Seg a W;apply Keep.
assert(R:piece b len)by(exists stop;auto).
destruct(Span b len R)as(Lo & Hi);unfold contained_word in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Qz36b8.

Module Qz36b9.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.


Import Qz2b8d Qz1567 Qzdfe.

Import HostMemory.
Import Qz190f Qzd6c Qz1566 Qz36b5 Qz1532 Qz1943 Qzd7d Qzd80 Qzf20 Qz1e3a Qzdfe Qz14fe.
Import Qz2b8d Qz14fd Qz14ff Qz1770 Qz1509 Qz1507 Qz160e Qz145a Qzf0f Qz1773 Qz18cb.
Import Qza12.
Import Qz1565.
Import Qzd81.
Import Qzc45.
Import Qz14d4.
Import Qza0c.
Import Qz81e.
Import Qz18ca.
Import Qz84d.
Import Qz89e.


Import Qz36b6 Qz1869 Qzd8c Qzd7b Qz84b Qzd7f.
Import ListNotations.


Import Qz348 Qz209 Qze0d Qzf Qz257 Qz172e Qz1d0 Qz3681.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz36b8 Qz2ba5 Qz1cd5 Qz265b.

(* All read addresses at the driver were already present before deployment. *)
Theorem creation_cached_layout (route head:S) q (bs tx log msg fence first packet stop:word 64) (owns:word 64->N->Prop) dir parts records zones index:
mapped route ->reached Qz348.route_site route q head ->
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
End Qz36b9.

Module Qz36ba.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz31eb Qz31a3 Qz30e7 Qz1b41 Qz2008 Qz1ee8 Qz1f62 Qz7ca Qz769 Qz1d0 Qz2c4 Qz15 Qz1e3 Qz2df Qz81c Qzf20 Qz2d8e Qz19b9 Qz30fc Qz18b7 Qz819.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3699 Qz3662 Qz3598 Qz369a Qz32e0 Qz1e Qz1dd Qz1e33 Qz35a7 Qz359e Qz365d Qz2b8d Qz2ba5 Qz360e Qz30e8 Qzd9f Qzf1f Qz352 Qza01 Qz30fc Qz18b3 Qz1518 Qz9b.


Import Qz369b Qz34c Qz19b1 Qz19b5 Qz1e32 Qz1e39 Qze8f Qz3ba Qz35bd.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz3676.
Import Qz369c Qz36ad Qz36ac Qzd7d Qzd77 Qz18d5 Qz45e Qz1847 Qz36a9.
Import Qz36b3 Qz1e34 Qz3689 Qz9f5 Qz1810 Qz136 Qzb Qzf.
Import Qz36b4 Qz36b9 Qz36b6 Qz2b8d Qz3681 Qz1cd5 Qz348 Qzdfe Qz1a0 Qz1e3 Qza0c Qz819 Qzd6c Qza12.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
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
mapped route ->reached Qz348.route_site route process_child_tail after ->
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
End Qz36ba.

Module Qz36bb.
(* Reads fixed before a preparation keep their words. They sit inside the
   protected regions, either between the journal and the transaction record or
   between the witness world and the block record. *)
Import Qz18b8.
Import Qz3637 Qz3639 Qz30fc Qz360e Qz360f Qz3109 Qzd7b Qz1bd Qz18c4 Qzf20 Qz2e71.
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
Import Qzd80 Qz18b7 Qz1a7b Qz13fc Qzd77 Qz12c Qzd Qzb Qz190f Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qzf0f Qz1a8a Qz1a91 Qz18bb Qz1907 Qz18c0 Qz1a7c Qzdf4 Qz819 Qz848 Qz1a0 Qz89e Qz18b3.
Import alignment.
Import Qz3611 Qza0.
Import lemmas.
Import Qz35a9 Qz3610 Qz30fc Qz360e Qzdec Qz281 Qzd6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz85b Qz12c Qzd Qz257 Qz4f8 Qze9e Qzb Qz791 Qzde1 Qz12dc Qzd7d Qz37d Qz96 Qz136 Qze0d Qz176e Qzd9f Qz18cb Qz483 Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz18d6 Qz18dd Qz2ef Qz36b Qze8f Qze16 Qzda3 Qz30f Qz1d0 Qza14 Qz489 Qza1 Qz18ce Qz1773 Qz18d5 Qz34c Qz1e3 Qzf20 Qzf Qz15 Qz9f4 Qz1a0 Qz209 Qz1e3b.
Import Qz2c90 Qz35a0 Qz35a8 Qz35a7 Qz30e8 Qz3595 Qz359e Qz9b.
Import HostMemory.
Import Qz316d Qz35d6 Qz1723 Qz1210 Qz819 Qz89e Qzf0f.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.
Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Import Qzdff.
Import Qzd.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.
Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Import Qz35ab Qz3614 Qzf8b Qz1f34 Qz1e Qz1dd Qz1e3 Qzb Qz3c6 Qz847.
Import Qz1a91 Qz3615 Qz1a8f Qz80b Qzf12 Qz1a69 Qz1210 Qz316d Qz1723 Qza0c Qz18c3 Qz84d.
Import Qz360e Qz360f Qz3610 Qz361a Qz3616 Qz3639 Qz363a Qz3622 Qz3649.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz36a9.
Import Qz1f62 Qz9b0 Qz130e.
Import Qz172e.
Import Qz9af.
Import Qz1cd1.
Import Qz26.
Import Qz342.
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
destruct(Qz3622.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F & U).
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
destruct(Qz3610.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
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
destruct(Qz361a.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe & U).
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
destruct(Qz3616.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe & U).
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
destruct(Qz3639.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe & U).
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
destruct(Qz3649.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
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
before_cut tail_marker ProofBatch0086.Qz1dcb.journal_entry_mark ProofBatch0086.Qz1dcb.before_journal_name p=false ->
reached Qz15.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->witness_cache_after_workspaces start w.
Proof.
intros D start Cut At W.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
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
End Qz36bb.

Module Qz36bc.
(* TransferJournal, for the reads fixed before the preparation. *)
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18e8 Qz9cc Qz13fc Qzd Qz257 Qz45f Qz45e Qz26 Qz1e Qz9f8 Qz7ca Qz1dd Qz1d0 Qz1a8a Qzc8c Qzf20 Qzf Qz15 Qz18e7 Qz18b3 Qzd22 Qzd2e.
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
Import Qzd80 Qz18b7 Qz13fc Qzd77 Qz12c Qzd Qz1908 Qz1909 Qzb Qz18c6 Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qz1a8a Qz1a91 Qz18bb Qz1907 Qzdf4 Qz1a0 Qz89e Qz18b3.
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
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qzb Qz18c6 Qzd85 Qzd7d Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qza1 Qz1a8b Qz34c9 Qz190a Qz18bb Qz18c0 Qz1e8d Qz1a0 Qzdfe Qz190b Qz18b3 Qz18c4.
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
Import Qzdfe Qz17aa Qz18ba Qzf20 Qz176e Qz1568 Qz13fc Qz1e Qzf Qzd Qzee5 Qz1574 Qz1572 Qzda3 Qz136 Qz96 Qz2d0 Qz819.
Import Qz18bb Qza1.
Import Qz1ee1 Qza0 Qza14 Qz489 Qz30f Qz12dc Qz1d0 Qz1dd Qz1e3 Qz959 Qz95a Qz1e2 Qz2ef Qz1a0 Qz9b Qzb.
Import panProps.
Import Qz35a3 Qz35a4 Qz359e Qz359d Qz30e8 Qz3595 Qz125c Qz375.
Import HostMemory.
Import Qz1ed3 Qz1ede Qz2db8 Qz190f Qz1e91 Qz18d5 Qz7ca Qz81c Qz1f0b Qz192c Qzd77 Qz15.


Import Qz30fc Qz360e Qz360f Qz2e71 Qz3610 Qz361a Qz3616 Qz35ab Qz363a Qz3639 Qz3622 Qzed2 Qz1ac2 Qze0e Qz18bb Qz3209 Qz3207 Qz34c9 Qz34ca Qz18e8 Qz18fe.
Import Qz36a9 Qz36bb.
Import Qz368f Qz3690 Qz3691 Qz3692 Qz3693.
Import Qz957.
Import Qz1847.
Import Qza01.
Import Qz2d98.
Import Qz130e.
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
Local Definition read_calls:=Eval vm_compute in call_closure 5000 [](Qz957.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qz257.entry_ok journal_key read_member)(functions guestAst)=true /\
Qz257.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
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
{ intros q x At;rewrite(proj2(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qz257.run_keeps_key _ _ (proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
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
{ destruct(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)Inside)as(Kb & _).
rewrite(Qz257.run_keeps_key _ _ (proj1 read_count_check)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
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
{ destruct(Qz257.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At)as(Kb & _).
exact(Qz257.run_keeps_key _ _ (proj1 read_count_check)(child,x)(proj1 Mx) Kb _ _ Ev). }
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
assert(K:Qz257.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qz257.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz15.entry_call start move en ->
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
End Qz36bc.

Module Qz36bd.
(* The fee links and the untouched storage row at the driver head of an ordinary message. *)
Import Qz1e4b Qz7a1.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.

Import Qz18dc.

Import Qzd80 Qzd77 Qza01.

Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.
Import Qz368f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Import Qz368f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.

Import alignment.
Import Qz340.
Import Qz35bd Qz3692.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz9b.
Import Qz9d.
Import Qzede.
Import Qzc4.
Import Qz9c.
Import Qz377.

Import Qzd6c.
Import Qz359e Qz30fc Qz360e Qz360f Qz3610 Qz361a Qzed2 Qze0e Qz261a Qz2629 Qz3694 Qz36a8.
Import Qz36a9 Qz36bb Qz36bc.

Import Qz1dd.
Import Qzda0.
Import Qz78f.
Import Qz1b7c.
Import Qz95a.
Import Qz36ac Qz369c Qz3676 Qz1e32.
Import Qz368f.
Section Reads.
Context {reads:ReadPieces}.
(* A precompile call at the root keeps every word from the witness cache up. *)
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached Qz15.entry_call start prologue p ->active_child p child ->frame_record child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->calls_here site(strlit "run_precompile")args ->
Qz1d0.entry_call x(strlit "run_precompile")args b ls rt ->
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
assert(B:b=precompile_dispatch)by(rewrite(Qz125c.entry_body x _ _ _ _ _ C Enter);reflexivity).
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


Import Qz1847 Qz45e.
Theorem creation_started_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (post x en mid head:state 64 HostMemory.HostMemory) child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
unpaired_releases_from Qz15.entry_call start cut ->saved_pair_words Qz15.entry_call start cut ->payment_seeds start cut ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Qz18d5.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post (function_body guestFn_modify_state_commit) q ->creation_journal_names q log) ->
reached Qz15.entry_call start prepared post ->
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
assert(RX:reached Qz15.entry_call start process_launch_tail x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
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
assert(O:Qz18d5.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qz35a6.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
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
assert(B0:b=function_body guestFn_move_ether)by(rewrite(Qz125c.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x0 y0 (strlit "move_ether") args _ ls rt v C ltac:(vm_compute;reflexivity) Enter Run0 Flow)as(value & ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr & sender & recipient & Sn & Rc & QS & QR).
assert(O0:Qz368f.wrapper_packet_origin start cut (function_body guestFn_move_ether) (set_locals ls(dec_clock x0)) msg packet).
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
assert(B0:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz125c.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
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
End Qz36bd.

Module Qz36be.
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
Import Qz1cd5 Qz21cc Qz26a9 Qz13fc Qz12c Qza0 Qzf0f Qz2ba6 Qzf20 Qzf Qz819 Qza12 Qz1a57 Qz1a0 Qza0c Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f5c Qz1f58 Qz96 Qz1bd Qzc46 Qz2bc3.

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
End Qz36be.

Module Qz36bf.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz31eb Qz31a3 Qz30e7 Qz1b41 Qz2008 Qz1ee8 Qz1f62 Qz7ca Qz769 Qz1d0 Qz2c4 Qz15 Qz1e3 Qz2df Qz81c Qzf20 Qz2d8e Qz19b9 Qz30fc Qz18b7 Qz819.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3699 Qz3662 Qz3598 Qz369a Qz32e0 Qz1e Qz1dd Qz1e33 Qz35a7 Qz359e Qz365d Qz2b8d Qz2ba5 Qz360e Qz30e8 Qzd9f Qzf1f Qz352 Qza01 Qz30fc Qz18b3 Qz1518 Qz9b.


Import Qz369b Qz34c Qz19b1 Qz19b5 Qz1e32 Qz1e39 Qze8f Qz3ba Qz35bd.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz3676.
Import Qz369c Qz36ad Qz36ac Qzd7d Qzd77 Qz18d5 Qz45e Qz1847 Qz36a9.
Import Qz36b3 Qz1e34 Qz3689 Qz9f5 Qz1810 Qz136 Qzb Qzf.
Import Qz36b4 Qz36b9 Qz36b6 Qz2b8d Qz3681 Qz1cd5 Qz348 Qzdfe Qz1a0 Qz1e3 Qza0c Qz819 Qzd6c Qza12.
Import Qz36ba Qz36bb Qz36bd.

Import Qz36be Qz2bc3 Qz1f5c Qz21cc Qza0 Qz35a4.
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
End Qz36bf.

Module Qz36c0.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz31eb Qz31a3 Qz30e7 Qz1b41 Qz2008 Qz1ee8 Qz1f62 Qz7ca Qz769 Qz1d0 Qz2c4 Qz15 Qz1e3 Qz2df Qz81c Qzf20 Qz2d8e Qz19b9 Qz30fc Qz18b7 Qz819.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3699 Qz3662 Qz3598 Qz369a Qz32e0 Qz1e Qz1dd Qz1e33 Qz35a7 Qz359e Qz365d Qz2b8d Qz2ba5 Qz360e Qz30e8 Qzd9f Qzf1f Qz352 Qza01 Qz30fc Qz18b3 Qz1518 Qz9b.


Import Qz369b Qz34c Qz19b1 Qz19b5 Qz1e32 Qz1e39 Qze8f Qz3ba Qz35bd.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz3676.
Import Qz369c Qz36ad Qz36ac Qzd7d Qzd77 Qz18d5 Qz45e Qz1847 Qz36a9.
Import Qz36b3 Qz1e34 Qz3689 Qz9f5 Qz1810 Qz136 Qzb Qzf.
Import Qz36b4 Qz36b9 Qz36b6 Qz2b8d Qz3681 Qz1cd5 Qz348 Qzdfe Qz1a0 Qz1e3 Qza0c Qz819 Qzd6c Qza12.
Import Qz36ba Qz36bb Qz36bd.
Import Qz36ab Qz36bf Qz36be Qz2bc3.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Theorem creation_directory_from_cache input ctxt s0 k (piece:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall p q,reached process_child_tail after p q ->creation_journal_names q log) ->
reached Qz15.entry_call start process_child_tail after ->lower<=clock last ->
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
End Qz36c0.

Module Qz36c1.
Import panLang.
Import Qz3598.
Import Qz3206.
Import Qz360b Qz3608 Qz35c1 Qz19b5 Qz19b1.
Import Qz3621.
Import Qz84f.
Import Qz361d Qz1755 Qz1518 Qzd71 Qzd6c.
Import Qz30f Qz791 Qz3611 Qz3622 Qz18d6 Qz483 Qz1d0 Qza1 Qz34c.
Import Qz3623 Qz2704.
Import Qz3109 Qz18b7.
Import Qz3498.
Import Qz360f.
Import Qz360e Qz30fc Qz18d2 Qzd81.
Import Qz3624 Qz3599 Qz1935 Qz1e37 Qze16 Qz3ba Qz2c4 Qz18b3 Qz359e Qzd9f Qzd77.
Import Qz3625.
Import Qz192c.
Import Qzd44.
Import Qz365a.
Import Qz3654.
Import Qz1847 Qz45e Qza01.
Import Qz18dd Qz1e3b Qz3620 Qz35a9.
Import Qz1583.
Import Qz1e3a.
Import Qz3596.
Import Qz35b5 Qz35a7.
Import Qz190f.
Import Qz32e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1dd Qz1d0 Qza0 Qz1e3 Qz1e Qz34c Qz9f4 Qz9f5 Qz1db Qz2c4 Qz1589 Qz18d5 Qz18c0 Qzf20 Qz176e Qz1568 Qzd80 Qzd7d Qzd77 Qz1839 Qz1a0 Qz17aa Qz18ba Qz12c Qz2ef Qz96 Qzdfe Qz15af Qz9b Qz7ca Qz1e33 Qz26 Qzd Qzf Qzb.
Import Qz848 Qza12 Qzd7b Qzd81 Qzdff Qze9e Qz18bb.
Open Scope N_scope.


Import HostMemory.
Import Qz1e34 Qz35a4 Qz30e8 Qz3595 Qz3597 Qz257 Qz9c3 Qz248 Qz150d.
Local Opaque evaluate guest_table guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init process_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem process_cache_from_tail (Post:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz15.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
(forall after last hp,reached process_body en process_child_tail after ->table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->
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

Import Qz349d Qz30f0 Qz13fc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35bd.
Import Qz334d Qz332d Qz340a.
Import Qz340b.
Import Qz35e3.
Import Qz3662.
Import Qz3663 Qz2d8b Qz2004.
Import Qz3674 Qz3600 Qz3677 Qz3668 Qz377 Qz45f Qz367a Qz2e77 Qz31ea Qz2d8e Qz2d8d Qz31cf Qz30e7 Qz30e6 Qz2e71 Qz31d6 Qz348 Qz2629 Qz156f Qz86e Qz351 Qz18c8 Qz18b7 Qz190f.
Import Qz367e Qz12dc Qz34d Qz367f Qz2dc7 Qz18b3 Qz18d2 Qz190d Qz2c4.
Import Qz3680 Qz369d Qz35a7 Qz1a8b.

Import Qz2d90 Qz1758 Qz1d1 Qzdaa Qz350 Qz265b.
Import Qz3676 Qz36a7 Qz3697.
Import Qz369c Qz36b4 Qz365d Qz19b9.
Import Qz36b6 Qz2b8d Qz36b5 Qz36b7.
Import Qz36b8 Qz3681.
Import Qz36ba.
Import Qz2b8e Qz2bc2 Qz36c0 Qz36ab Qz2bc3.
Section Children.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_tail (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz15.entry_call start process_body en ->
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
reached Qz15.entry_call start process_child_tail after ->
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->input_nibble_order start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
creation_journal_bounds bs tx log bo arr floor ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->more b len) ->
replay_sites_for start lower bo arr pl rows n bs ws ready msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->
Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->
process_cache_exit start finish bs arr tx msg fence first packet /\
((settled_root_entry head \/matched_empty_root head ->
Qz3673.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->
Qz3673.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish).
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
assert(Publish:forall en,reached driver head Qz33d.finish_body en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower history_setter_cells).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (Rx & Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(history_publication_high input ctxt s0 k lower Qz33d.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit) _
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit)))
(reached_trans _ _ _ _ _ _ AtAfter Hit) Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qz33d.finish_body en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower (history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (Rx & Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(history_publication_heap input ctxt s0 k lower Qz33d.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit) _
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit)))
(reached_trans _ _ _ _ _ _ AtAfter Hit) Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qz33d.finish_body en ->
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
refine(Qz36a4.reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->input_nibble_order start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
creation_journal_bounds bs tx log bo arr floor ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->more b len) ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->
Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->
prepared_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more post frame.
Proof.
intros D start M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live head finish out Visit Body Cut Current.
exact(proj1(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame (fun _=>True)
D M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live Logic.I head finish out Visit Body Cut Current)).
Qed.




Import Qz96 Qz18bb.
Lemma matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop
(base wide:word 64->N->Prop) frame (x h t:S) hp:
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,base b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start x ->
transfer_fields x msg tx fence frame wide ->
caller_table_links x ->payment_bag x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->state_frame h=state_frame x ->table_heap_frame h t hp hp ->
(forall k,List.In k Qz3683.reservoir_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Qz3673.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base t.
Proof.
intros Geo Inc Own Room Live (_ & _ & _ & key & Field & Query) Links Bag M Eq Heap Names.
pose proof(proj1(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x h Eq Live))as R.
pose proof(registered_table_heap_frame h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M R Own Room Heap
(Names _ ltac:(right;right;right;left;reflexivity))
(Names _ ltac:(right;right;right;right;left;reflexivity)))as(Tables & Reg).
split.
- refine(Qz366e.restore_input_heap _ _ _ _ _ _ _ _ _ _ _ _ _ Geo h t hp hp Heap _
(Qz366e.restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x h Eq (conj Links Bag))).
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
Qz3673.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base x).
assert(FrPost:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Eq (Q & R).
exact(conj(process_exit_frame start x y bs arr tx msg fence first packet Eq Q)
(Qz36a2.root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base (proj2 Journal) x y Eq R)). }
refine(process_cache_from_tail Post input ctxt s0 k lower bo arr pl rows n bs ws D U P
call z fr msg tx log buf dir floor fence first packet stop extended OriginCall
(reached_trans _ _ _ _ _ _ Root VisitCall) Eval Tz LocalMsg Room Span TablesCall CC PC
_ FrPost).
intros after last0 hp Visit0 HF Keys0 Orig0 At0 Run0 Cut0 Cur Child Named0 Layout0 Captured Link Handles Before0 Size Reg0 Cold1 Current.
destruct(creation_transfer_origin input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ProtectBase (proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg after hp fr HF Link)
as(wide & Inc & Group & Env & Empty0 & Zero0 & Placement & Transfer & MsgKeep & ReadKeep).
assert(WrapperKeep:forall a,Qz819.contained_word msg 176 a ->memory after a=memory s a).
{ intros a W;rewrite(MsgKeep a W),(DeployKeep a (or_introl W)).
destruct Prefix as[_ _ _ _ _ _ _ _ Older];apply Older;unfold Qz819.contained_word in W;lia. }
assert(BK:w2n bs+80<=w2n(block_key_address bs)).
{ apply block_key_above_record;destruct(proj1 Reg)as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _);lia. }
pose proof(creation_prefix_fee input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ProtectBase (proj2 Journal)
BK KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeCreation)as FeeCall.
assert(FeeOpened:nonce_fee tx log fence after).
{ refine(Qz3694.fee_rows_growth call after bs tx log msg fence first base hp hp
(proj1 TablesCall) _ HF ltac:(lia) _ FeeCall).
- apply ProtectBase;left;right;auto.
- apply Keys0;unfold opening_catalog_names_jstor;cbn;tauto. }
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len H;apply Inc,ProtectBase,H).
assert(Names0:forall p a,reached process_child_tail after p a ->creation_journal_names a log).
{ intros p a Hit;refine(creation_journal_reached Qz34d.creation_body en p a log (path_code _ _ (proj1 M) _ _ Root)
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
destruct(PieceBounds b len W)as(Lo & Hi);unfold Qz819.contained_word in A0.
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
Qz3673.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide head).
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
{ refine(creation_journal_reached Qz34d.creation_body en _ call log (path_code _ _ (proj1 M) _ _ Root) _ Hit Nm).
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
assert(Saved:forall a,creation_watch msg log packet base a ->exists b len,extended b len /\Qz819.contained_word b len a).
{ intros a [W|(_ & Hi & b & len & R & W)].
- exists fence,(w2n first-w2n fence);split;[left;left;left;right;auto|unfold Qz819.contained_word in *;lia].
- destruct R as[R|[-> _]];[now exists b,len|unfold Qz819.contained_word in W;lia]. }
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
refine(Qz3694.fee_rows_growth site route bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia) _ _).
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
End Qz36c1.

Module Qz36c2.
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
Import Qz2c1 Qzd Qzdf2 Qzb Qz10b7 Qz10b8 Qz96 Qz9d Qz3c6 Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qzc0 Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Import HostMemory.
Import Qz10b9 Qz3594 Qz30f0 Qz10b6 Qzd6a Qz9ca Qzd71 Qz150d Qzf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Clear.
Context (root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).
Local Abbreviation Found:=(after_receipt_lookup start bs arr).



End Clear.
End Qz36c2.

Module Qz36c3.
Import Qz30f.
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
Import Qz2c1 Qzd Qzdf2 Qz10b7 Qz3c6 Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz10b8 Qz3593 Qz30f0 Qz30f1 Qz10b6 Qzd6a Qz9ca Qzd71 Qz150d Qzf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3594 Qz36c2 Qz185f Qzfff Qz489 Qz487 Qz78e.
End Qz36c3.

Module Qz36c4.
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
Import Qzed Qzd Qz10b8 Qz383 Qz382 Qz3c6 Qz1e Qz2ef Qz1dd Qza0 Qz432 Qzc41 Qz7f8 Qzf Qz969 Qz1e2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation empty_body:=(function_body guestFn_acct_empty).
Local Abbreviation get_body:=(function_body guestFn_get_account).

Import HostMemory.
Import Qz10bc Qz3594 Qz30f0 Qz30f1 Qz150d Qz9d9 Qzd6a Qz9ca Qzd71 ProtectedGlobal Qz258 Qz257 Qz9d Qz9c.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Section Lookup.
Context (start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).
Local Abbreviation Found:=(after_receipt_lookup start bs arr).









End Lookup.
End Qz36c4.

Module Qz36c5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz3c6 Qz7f7 Qz7f8 Qz505 Qza2 Qza0 Qz95.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzffb Qz1e Qza1.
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
End Qz36c5.

Module Qz36c6.
Import Qz30f.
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
Import Qz2c1 Qzd Qzdf2 Qz10b7 Qz3c6 Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz10b8 Qz3593 Qz30f0 Qz30f1 Qz10b6 Qzd6a Qz9ca Qzd71 Qz150d Qzf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3594 Qz36c2 Qz185f Qzfff Qz489 Qz487 Qz78e.


Import Qz36c3 Qz36c4 Qz36c5 Qzffb Qz7f8 Qza1.
Section Mutations.
Context (start caller:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).








End Mutations.
End Qz36c6.

Module Qz36c7.
Import SourceSemantics.
Import Qzd69.
Import Qz84b.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2c1 Qz30f1 Qz19c4 Qz3d5 Qz1e2 Qz19ba Qz1e3.

Import Qz1866 Qz1865 Qz1839 Qzd7b Qz145a Qzc45 Qzd75 Qz819 Qz84d Qzc42 Qz3c6 Qz1459 Qz1448 Qzd78.
Import ListNotations.

Import Qz17f8 Qz1d4 Qz1006 Qzfff Qz78e Qz96 Qzd6a Qzd71.

Import Qzd08 Qza01 Qz84f Qz1b8 Qz1db.
(* The block table group reserves the full 64-byte storage key buffer.
   Construction writes the 52-byte address and storage key pair. *)
End Qz36c7.

Module Qz36c8.
Import Qz1569.
Import Qzffe Qzf0f Qza12 Qz145a Qz1210.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz2146 Qz2118 Qz2350 Qz9cc Qz12c Qzd Qz257 Qzb Qz2e83 Qz45e Qz200 Qz26 Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz31d7 Qz10d0 Qz30f0 Qz1db Qzd02 Qz9af Qz9b0 Qz342 Qz310 Qz10bb Qzfff Qzcac Qzeb9 Qzaff Qz8a5 Qzeba Qz9f7 Qzc7 Qz1d1.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Theorem receipt_optional_cache input ctxt initial k caller s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start message_continuation caller ->
reached receipt_prefix caller(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36c8.

Module Qz36c9.
Import Qz1569.
Import Qzffe Qzf0f Qza12 Qz145a Qz1210.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz2146 Qz2118 Qz2350 Qz9cc Qz12c Qzd Qz257 Qzb Qz2e83 Qz45e Qz200 Qz26 Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz31d7 Qz10d0 Qz30f0 Qz1db Qzd02 Qz9af Qz9b0 Qz342 Qz310 Qz10bb Qzfff Qzcac Qzeb9 Qzaff Qz8a5 Qzeba Qz9f7 Qzc7 Qz1d1.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36c8 Qz3594 Qz20f7 Qz848 Qzd75 Qzd7b Qz84d Qzc45 Qzd80 Qz84b Qza0c Qz3c6 Qzdff Qzc42 Qz9b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36c9.

Module Qz36ca.
Import Qz1569.
Import Qzffe Qzf0f Qza12 Qz145a Qz1210.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz2146 Qz2118 Qz2350 Qz9cc Qz12c Qzd Qz257 Qzb Qz2e83 Qz45e Qz200 Qz26 Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz31d7 Qz10d0 Qz30f0 Qz1db Qzd02 Qz9af Qz9b0 Qz342 Qz310 Qz10bb Qzfff Qzcac Qzeb9 Qzaff Qz8a5 Qzeba Qz9f7 Qzc7 Qz1d1.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36c8 Qz3594 Qz36c9 Qz10b8 Qzc46 Qz1866.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36ca.

Module Qz36cb.
Import Qz1569.
Import Qzffe Qzf0f Qza12 Qz145a Qz1210.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz2146 Qz2118 Qz2350 Qz9cc Qz12c Qzd Qz257 Qzb Qz2e83 Qz45e Qz200 Qz26 Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz31d7 Qz10d0 Qz30f0 Qz1db Qzd02 Qz9af Qz9b0 Qz342 Qz310 Qz10bb Qzfff Qzcac Qzeb9 Qzaff Qz8a5 Qzeba Qz9f7 Qzc7 Qz1d1.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36c8 Qz3594 Qz20f7 Qz848 Qzd75 Qzd7b Qz84d Qzc45 Qzd80 Qz84b Qza0c Qz3c6 Qzdff Qzc42 Qz9b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz36c9 Qz1a63 Qze02 Qze2a Qz9c3 Qzf2e.


Import Qzf95 Qz817 Qz1615 Qz1abe Qze32 Qze35.

Definition receipt_set_key r hp key:=
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
supported_set_key tab(array_order a)(array_capacity a)key hp size \/
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key size.
End Qz36cb.

Module Qz36cc.
Import Qz1569.
Import Qzffe Qzf0f Qza12 Qz145a Qz1210.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz2146 Qz2118 Qz2350 Qz9cc Qz12c Qzd Qz257 Qzb Qz2e83 Qz45e Qz200 Qz26 Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz31d7 Qz10d0 Qz30f0 Qz1db Qzd02 Qz9af Qz9b0 Qz342 Qz310 Qz10bb Qzfff Qzcac Qzeb9 Qzaff Qz8a5 Qzeba Qz9f7 Qzc7 Qz1d1.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36c8 Qz3594 Qz20f7 Qz848 Qzd75 Qzd7b Qz84d Qzc45 Qzd80 Qz84b Qza0c Qz3c6 Qzdff Qzc42 Qz9b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz36c9 Qz1a63 Qze02 Qze2a Qz9c3 Qzf2e.
End Qz36cc.

Module Qz36cd.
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
Import Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qzfff Qz348 Qz1e2 Qz7b5 Qz9e8.
Import Qz1001 Qz7cf Qz7ce Qz34b Qz2ef.
Import Qz1006 Qz10c5.
Import Qzff3 Qz9b0 Qz9af Qz9f7 Qz342 Qz84f Qz257 Qz1b8 Qzd5 Qz1dd.
Import Qz10c6 Qz5d4 Qz5d6 Qzd6c Qzd6e.
Import Qza0 Qz10d6 Qz10c7 Qzffb Qz7f8.
Local Opaque guestAst receipt_prefix.
Import Qz2214 Qz10d4.

Import HostMemory.
Import Qz30f0 Qz3593 Qz7f8 Qzdec Qz142d.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition journal_increment (p:prog 64):bool:=
match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
End Qz36cd.

Module Qz36ce.
Import SourceSemantics.
Import Qzd69.
Import Qz84b.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2c1 Qz30f1 Qz19c4 Qz3d5 Qz1e2 Qz19ba Qz1e3.

Import Qz1866 Qz1865 Qz1839 Qzd7b Qz145a Qzc45 Qzd75 Qz819 Qz84d Qzc42 Qz3c6 Qz1459 Qz1448 Qzd78.
Import ListNotations.

Import Qz17f8 Qz1d4 Qz1006 Qzfff Qz78e Qz96 Qzd6a Qzd71.

Import Qzd08 Qza01 Qz84f Qz1b8 Qz1db.
Import Qzdee Qzd6c Qzdec.
End Qz36ce.

Module Qz36cf.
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
Import Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qzfff Qz348 Qz1e2 Qz7b5 Qz9e8.
Import Qz1001 Qz7cf Qz7ce Qz34b Qz2ef.
Import Qz1006 Qz10c5.
Import Qzff3 Qz9b0 Qz9af Qz9f7 Qz342 Qz84f Qz257 Qz1b8 Qzd5 Qz1dd.
Import Qz10c6 Qz5d4 Qz5d6 Qzd6c Qzd6e.
Import Qza0 Qz10d6 Qz10c7 Qzffb Qz7f8.
Local Opaque guestAst receipt_prefix.
Import Qz2214 Qz10d4.

Import HostMemory.
Import Qz30f0 Qz3593 Qz7f8 Qzdec Qz142d.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz36cd Qz36ce Qz3594 Qz1459 Qzdf3 Qz1644 Qzdee.
End Qz36cf.

Module Qz36d0.
Import Qz1569.
Import Qzffe Qzf0f Qza12 Qz145a Qz1210.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz2146 Qz2118 Qz2350 Qz9cc Qz12c Qzd Qz257 Qzb Qz2e83 Qz45e Qz200 Qz26 Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
Import Qz8a6 Qz9f8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz31d7 Qz10d0 Qz30f0 Qz1db Qzd02 Qz9af Qz9b0 Qz342 Qz310 Qz10bb Qzfff Qzcac Qzeb9 Qzaff Qz8a5 Qzeba Qz9f7 Qzc7 Qz1d1.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz36c8 Qz3594 Qz20f7 Qz848 Qzd75 Qzd7b Qz84d Qzc45 Qzd80 Qz84b Qza0c Qz3c6 Qzdff Qzc42 Qz9b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz36c9 Qz1a63 Qze02 Qze2a Qz9c3 Qzf2e.


Import Qzf95 Qz817 Qz1615 Qz1abe Qze32 Qze35.


Import Qz36cb Qz36cc Qz2214 Qz36cf Qz3594 Qz7f8 Qza0 Qzc46 Qz1866 Qz36ca Qz150d.
End Qz36d0.

Module Qz36d1.
Import Qz30f.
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
Import Qz2c1 Qzd Qzdf2 Qz10b7 Qz3c6 Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz10b8 Qz3593 Qz30f0 Qz30f1 Qz10b6 Qzd6a Qz9ca Qzd71 Qz150d Qzf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3594 Qz36c2 Qz185f Qzfff Qz489 Qz487 Qz78e.


Import Qz36c3 Qz36c4 Qz36c5 Qzffb Qz7f8 Qza1.

Import SourceSemantics.
Import Qz36c6 Qz36c7 Qz1db Qz15.

Import Qz36ca Qz7ca Qzc7 Qz1d1.
Import Qz36d0 Qz36cf Qz2214 Qz10d6 Qz5d4 Qz5d6.
End Qz36d1.

Module Qz36d2.
Import Qz84b.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2c1 Qz30f1 Qz19c4 Qz3d5 Qz1e2 Qz19ba Qz1e3.

Import Qz1866 Qz1865 Qz1839 Qzd7b Qz145a Qzc45 Qzd75 Qz819 Qz84d Qzc42 Qz3c6 Qz1459 Qz1448 Qzd78.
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
End Qz36d2.

Module Qz36d3.
Import Qzc93.
Import Qz2ef Qz9b Qza0.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2c1 Qz30f1 Qz19c4 Qz3d5 Qz1e2 Qz19ba Qz1e3.

Import Qzaf Qz174e Qz1836 Qzbfc Qzbfd Qzc41 Qz157b Qz9c3.
Import ListNotations.

Import Qz96 Qz36d2 Qzbfe Qzb5 Qz1864 Qz1865 Qzd39.

Import Qzfff Qz10b0 Qz2dcb Qz10b4 Qz2dcd Qz1834 Qz489 Qzd71 Qz250 Qz1757 Qz348 Qz1db Qzd6a.

(* The installed descriptor and receipt pointers come from the same
   allocation. Matching the receipt index avoids a bound on arbitrary
   arithmetic expressions in the guest. *)
End Qz36d3.

Module Qz36d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Import Qz2bc5 Qz30f0 Qz257 Qz264c Qz9c3 Qz7af Qz7b0 Qzb Qzd Qz1d0 Qz1513 Qz7b1 Qz1dd Qz12c Qz20f7 Qza0c Qz1e3.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz248.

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
End Qz36d4.

Module Qz36d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Import Qz2bc5 Qz30f0 Qz257 Qz264c Qz9c3 Qz7af Qz7b0 Qzb Qzd Qz1d0 Qz1513 Qz7b1 Qz1dd Qz12c Qz20f7 Qza0c Qz1e3.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz248.

Import Qzc42 Qz45e Qz36d4 Qz150d Qzfff Qz1db Qz1e Qz15 Qz1e2 Qz10c0 Qz185a.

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
End Qz36d5.

Module Qz36d6.
Import Qz3119.
Import Qz1dd.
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
Import Qz2c1 Qzc93 Qz12c Qz10e2 Qz1d1 Qz1e Qz95b Qz348 Qz2ef Qz110f Qz1d0 Qz1104 Qz3479 Qzc41 Qz1db Qzf Qz15 Qzbfd Qz3d5 Qz1e2 Qzffe Qz110c.
Open Scope N_scope.

Local Example receipt_invoke_path:
prefix_target process_message_binding [] tx_body=Some invoke_message.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst message_wrapper descriptor_tail.

Import HostMemory.
Import Qzdaa Qz30f0 Qza0 Qz19ba Qz1e3.

Local Example wrapper_lookup:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz36d6.

Module Qz36d7.
Import Qz84b.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2c1 Qz30f1 Qz19c4 Qz3d5 Qz1e2 Qz19ba Qz1e3.

Import Qz1866 Qz1865 Qz1839 Qzd7b Qz145a Qzc45 Qzd75 Qz819 Qz84d Qzc42 Qz3c6 Qz1459 Qz1448 Qzd78.
Import ListNotations.

Import Qz150a.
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
End Qz36d7.

Module Qz36d8.
Import Qzd69.
Import Qz84b.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2c1 Qz30f1 Qz19c4 Qz3d5 Qz1e2 Qz19ba Qz1e3.

Import Qz1866 Qz1865 Qz1839 Qzd7b Qz145a Qzc45 Qzd75 Qz819 Qz84d Qzc42 Qz3c6 Qz1459 Qz1448 Qzd78.
Import ListNotations.

Import Qz17f8 Qz1d4 Qz1006 Qzfff Qz78e Qz96 Qzd6a Qzd71.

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
End Qz36d8.

Module Qz36d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.
Local Abbreviation body:=(function_body guestFn_encode_receipt).
Import HostMemory.
Import Qz185c Qz36d7 Qz3593 Qz30f0 Qz30f1 Qz36d8 Qz45e.

Example encoder_cache_key:forallb(Qz257.entry_ok (strlit "ws") encode_calls)(functions guestAst) &&
keeps_key (strlit "ws") encode_calls body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz36d9.

Module Qz36da.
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
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1c6.
Import Qzc4 Qz2c0 Qz22 Qz343 Qzcb Qz1c.
Import Qz1005 Qz257 Qz10af.
Import Qz1004 Qz10ae Qz1002 Qz1000 Qz1859 Qz1755 Qz17fa Qz150d Qz1003 Qz9d Qz96 Qzb1 Qz34b Qz1d5.
Import Qz3bd Qz185a Qzdaa Qz8e0 Qz2fc Qz10b2 Qz1757 Qz250 Qz24e Qz1d4.
Definition stable_push:=match find_binding(strlit "rl")receipt_prefix with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark stable_alloc_site receipt_prefix.




Import HostMemory.
Import Qz1b74 Qz30f1 Qz30f0 Qz3594 Qz9c3 Qze0d Qz110c Qz1e3 Qzffe Qz248 Qz489 Qz487.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36da.

Module Qz36db.
Import Qz248.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz30f1 Qz19c4 Qz3d5 Qz19ba.

Import Qz1865 Qzc45 Qz1bd Qza12 Qza0c Qz819 Qz12c Qz3c6 Qz1d1 Qz24e Qzdaa Qza14 Qz7b1 Qz1e3 Qz1d0 Qza0 Qz1db Qz7b0 Qzfff.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz2c1 Qz1757.

Import Qz185a Qz10c0.

Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz785.

Import Qz185b Qz1003 Qz1005 Qz10ae Qz3593 Qz36da.
Definition allocation_leaf p:=stable_alloc_site p ||receipt_leaf p.
Definition outside_copy p:=negb(stable_write_mark p ||stable_element_mark p).
End Qz36db.

Module Qz36dc.
Import Qz2dd1.
Import Qzc4 Qz150d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.

Import Qz185b Qz185c Qz10b0 Qz10be Qzfff Qz489 Qz1003 Qz1005.
Import Qz1d4 Qz785 Qz45d.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz185d Qz180e Qz157f Qz24e Qz10af Qz185b Qz10ae.
Import Qz185e Qz10b3 Qz10b4 Qz10b1 Qz1000 Qz10ba Qz10b2.
Import Qz10c4 Qz185f.
Import Qz1860 Qz1ba Qzc4 Qz17fe Qz10b0.

Import HostMemory.
Import Qz793 Qz1757 Qz3594 Qz30f0 Qz2dd4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz36dc.

Module Qz36dd.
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
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz2be Qzff8 Qz9d Qz9c Qzc4 Qz12c Qz45e Qz7ad Qz459 Qzff3 Qz257 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz428 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz7d2 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz1005 Qz1003 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qzb1.
Import Qz1b6f Qz5cd Qz2c0 Qz248.
Import Qz509.
Import Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz3c6.
Import Qz2dd4 Qz185d Qz2dd7 Qz2dd8 Qz17f3.
Import Qz2dd9 Qz1b75 Qz2dda Qz2dd3 Qz185b Qzfff Qz24e ProtectedGlobal Qz258 Qz348 Qz1b74 Qz1b72 Qze0d Qz150d.
Import Qz2ddb Qz10c3.
Import HostMemory.
Import Qz30f0 Qz1b70 Qz257.

Import Qz2de0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).













Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
End Qz36dd.

Module Qz36de.
Import Qzc46.
Import Qz84b.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz2c1 Qz30f1 Qz19c4 Qz3d5 Qz1e2 Qz19ba Qz1e3.

Import Qz1866 Qz1865 Qz1839 Qzd7b Qz145a Qzc45 Qzd75 Qz819 Qz84d Qzc42 Qz3c6 Qz1459 Qz1448 Qzd78.
Import ListNotations.

Import Qz150a.
Import Qz17fe.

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
End Qz36de.

Module Qz36df.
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
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz2be Qzff8 Qz9d Qz9c Qzc4 Qz12c Qz45e Qz7ad Qz459 Qzff3 Qz257 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz428 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz7d2 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz1005 Qz1003 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qzb1.
Import Qz1b6f Qz5cd Qz2c0 Qz248.
Import Qz509.
Import Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz3c6.
Import Qz2dd4 Qz185d Qz2dd7 Qz2dd8 Qz17f3.
Import Qz2dd9 Qz1b75 Qz2dda Qz2dd3 Qz185b Qzfff Qz24e ProtectedGlobal Qz258 Qz348 Qz1b74 Qz1b72 Qze0d Qz150d.
Import Qz2ddb Qz10c3.
Import HostMemory.
Import Qz30f0 Qz1b70 Qz257.

Import Qz2de0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz36dd Qz36de Qz819 Qza12 Qz30f0 Qzc46 Qz17fe.
Definition cache_loop_word (s:S)hp bs pl rows n bo arr a:=
cache_row_read s hp bs pl rows n bo arr a \/ w2n a+8<=w2n bs \/
exists world item b len,witness_storage_cache s hp world item /\instance_segments item b len /\
w2n arr+128<=w2n b /\contained_word b len a.

Definition loop_cache_layout (start caller:S)bo arr pl rows n bs:=
forall s,caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop)s(receipt_part false)caller ->
exists c raw stable read hp,receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\
heap_ptr_at s hp /\entry_cache start s bs arr /\
forall a,cache_loop_word s hp bs pl rows n bo arr a ->read a.
End Qz36df.

Module Qz36e0.
Import Qz248.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz30f1 Qz19c4 Qz3d5 Qz19ba.

Import Qz1865 Qzc45 Qz1bd Qza12 Qza0c Qz819 Qz12c Qz3c6 Qz1d1 Qz24e Qzdaa Qza14 Qz7b1 Qz1e3 Qz1d0 Qza0 Qz1db Qz7b0 Qzfff.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz2c1 Qz1757.

Import Qz185a Qz10c0.

Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz785.

Import Qz185b Qz1003 Qz1005 Qz10ae Qz3593 Qz36da.

Import Qz2dd4 Qz36dc Qz36db Qz10b2 Qz10b0 Qz185d.
Definition before_leaf p:=push_command p ||allocation_leaf p.

Import Qz2ddb Qz1758 Qz3594 Qz2dd9 Qz36df Qz36dd Qz2dda Qz1b6f.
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
exists c raw stable read hp,Qz2dd3.receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\
heap_ptr_at s hp /\forall a,cache_loop_word s hp bs pl rows n bo arr a ->read a.
End Qz36e0.

Module Qz36e1.
Import Qz248.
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
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz30f1 Qz19c4 Qz3d5 Qz19ba.

Import Qz1865 Qzc45 Qz1bd Qza12 Qza0c Qz819 Qz12c Qz3c6 Qz1d1 Qz24e Qzdaa Qza14 Qz7b1 Qz1e3 Qz1d0 Qza0 Qz1db Qz7b0 Qzfff.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz2c1 Qz1757.

Import Qz185a Qz10c0.

Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz785.

Import Qz185b Qz1003 Qz1005 Qz10ae Qz3593 Qz36da.

Import Qz2dd4 Qz36dc Qz36db Qz10b2 Qz10b0 Qz185d.
Import Qz36e0.


Definition tail_sites b:=invariant_sites receipt_leaf (vector_tail b).
End Qz36e1.

Module Qz36e2.
Import Qz30f.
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
Import Qz2c1 Qzd Qzdf2 Qz10b7 Qz3c6 Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz10b8 Qz3593 Qz30f0 Qz30f1 Qz10b6 Qzd6a Qz9ca Qzd71 Qz150d Qzf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3594 Qz36c2 Qz185f Qzfff Qz489 Qz487 Qz78e.


Import Qz36c3 Qz36c4 Qz36c5 Qzffb Qz7f8 Qza1.

Import SourceSemantics.
Import Qz36c6 Qz36c7 Qz1db Qz15.

Import Qz36ca Qz7ca Qzc7 Qz1d1.
Import Qz36d0 Qz36cf Qz2214 Qz10d6 Qz5d4 Qz5d6.

Import Qz36d1 Qz12c Qza01 Qzd6c.
(* The three writers share the same catalog requirement. The block
   pointer and storage scratch key at the reached site identify the
   journal's lower bound, even inside the marked receipt prefix. *)
End Qz36e2.

Module Qz36e3.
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
Import Qzcf0 Qz143c Qz13fa Qzd Qz257 Qzcef Qz13fc Qzd73 Qzcfa Qz7ca Qz1dd Qz1d0 Qza0 Qz10f8 Qzf Qz15 Qz1f70 Qz114a.
Open Scope N_scope.

Import Qz19bd Qzc94 Qz1e2 Qz10fa Qzce8 Qz351 Qz1d1 Qz4b6 Qz209 Qz208 Qz1e Qzd60 Qzaf Qz9b Qz1a0 Qz96 Qz26 Qz1db Qza1 Qz2ef Qz1e3 Qz45f Qz150d Qz14d4 Qz1459 Qz50f Qz432 Qz30c.

Local Example setup_route:unique_route [seq_second;seq_second] beacon_site_mark bal_initialization_site first_system_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example keys_ok:
forallb(fun k=>forallb(Qz257.entry_ok k after_builder_name)(functions guestAst) &&
keeps_key k after_builder_name first_system_site)
[strlit "bal_accounts";builder_key;builder_index_name true;builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma transaction_setup_origin {F}(start en:state 64 F):
mapped start ->reached Qz15.entry_call start tx_body en ->
exists s b,reached Qz15.entry_call start bal_initialization_site s /\
evaluate(bal_call,s)=(None,b) /\reached first_system_site b tx_body en.
Proof.
intros M At.
destruct(reached_transaction_history_path start en M At)as(init & head & ordinal & ls & val & last & Seen & ToEn & _).
destruct(systems_before_loop start init M Seen)as(call & Root & ToInit).
destruct(recover_route _ _ _ _ start call setup_route (proj1 M) Root)as(s & Visit & Path).
exists s,call;split;[exact Visit|split].
- rewrite bal_site_shape in Path.
cbn[Qz351.follows_route descend]in Path.
destruct Path as(p & u & Eq & First & Rest);injection Eq as <-.
cbn[Qz351.follows_route descend]in Rest.
destruct Rest as(q & v & Eq & Second & _ & ->);injection Eq as <-.
inversion First;subst;inversion Second;subst.
match goal with H:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end;assumption.
- exact(reached_trans _ _ _ _ _ _ (route_reaches _ _ _ _ _ ToInit) ToEn).
Qed.
Lemma transaction_setup_tables {F}(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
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
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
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
End Qz36e3.

Module Qz36e4.
Import Qz2ba6 Qz26a9.
Import Qz1a37.
Import Qza0.
Import Qz1a4f.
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
Import Qzd80 Qzc42 Qz1cd5 Qz26a9 Qz13fc Qz13fa Qzd77 Qz2689 Qz12c Qzd Qz257 Qz19f Qzd7d Qz96 Qz268c Qz1e Qz2ba4 Qz1dd Qz1d0 Qz2ba7 Qz2ba6 Qz1a3e Qz19cd Qzf Qz819 Qza12 Qz15 Qz2aa8 Qza01 Qz1a28 Qz1a57 Qz26d5 Qz2135 Qz19c5 Qz7af Qz118b.
Import Qz3575 Qz3570 Qz3569.
Import Qz1666.
Import Qz19ec.
Import Qz317a.
Import Qz3169.
Import Qz2b83.
Import Qz2ef.
Import Qz14fd.
Import Qz3574.
Import Qz2713.
Import Qz2bc1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2ba9 Qz2b92 Qz26ad Qz1661 Qz1665 Qz1a40 Qz1a56 Qz1a0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2baa Qz2bab Qz19c8 Qza0c Qz2ba6.

Import Qz2bac Qz3569 Qz356e Qz356f Qzd80 Qz9b Qz19e8 Qz2a6f Qz26d2 Qz166b.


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
End Qz36e4.

Module Qz36e5.
Import Base.
Import words.
Import panSem.
Import Qz1a39 Qz1a44 Qz769 Qzf20 Qz12c Qza12 Qzd7b Qzf0f Qz145a Qzd78 Qz848 Qz89e Qza01 Qzc45 Qz819 Qz1a0 Qz1bd Qz84d Qz118b Qz1a4f Qz1a3e Qz1a38 Qz1a18 Qz1a4a Qz19cd.
Open Scope N_scope.

Import finite_map.
Import Qzd81 Qz3162 Qz1a57 Qz1a4b Qz13fc Qz1a40 Qza0c Qz1ef8 Qz1a43.


Import Qz315e Qz3169 Qz317b Qz1773 Qz172b Qz2a34 Qz18ca Qz1457.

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
End Qz36e5.

Module Qz36e6.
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
Import alignment.
Import Qzdfc Qzd75.
Import Qz144b Qz13f7 ProtectedGlobal Qzc0 Qz14af Qz1455 Qz3c6.
Import Qz14bb Qz1523 Qz13fc.
Import Qza0.
Import Qz1446 Qz1508 Qz1531 Qz14eb Qz1507 Qz1505 Qz1445 Qz14d4 Qz1534 Qz1532.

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
End Qz36e6.

Module Qz36e7.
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
Import Qzd77 Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7 Qzdfc Qzd75 Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1 Qz14b4 Qz13fb Qz13fc Qz146e Qz14af Qz1456 Qz123c Qzd81 Qz146d Qz13f8 Qz1457 Qz14b6 Qz7db Qz7d2 Qz14b7 Qz14b9 Qzdff Qzd8d Qze0d Qz209 Qz14ba Qz152d Qz152e Qz152f Qzd74 Qz463 Qz5ed Qz7f2 Qz1530 Qz14bb Qz1523 Qz14fe Qz14fd Qz14d4 Qz1445 Qz143e Qz14eb Qz1505 Qz1507 Qz152a Qz1506 Qz80b Qzd8a Qzd97 Qz9a8 Qzd89 Qz1501 Qze0f Qz9a9 Qz1525 Qz152b Qz14f9 Qza14 Qza2a Qz7ca Qzb48 Qzb49 Qzb33 Qz1d1 Qz5d5 Qz7b5 Qz7b3 Qz7ce Qz7b0 Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qzc4 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz26 Qz462 Qz9e1 Qz847 Qz849 Qz7f3 Qz459 Qz988 Qz9ca Qz9d8 Qz81f Qz9d9 Qz45f Qzb0 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73 Qzd02 Qzcef Qzd69 Qzd6c Qz5bd Qz80c Qza11 Qzdfb Qz9f8 Qz9cc Qzd2d Qz155a Qz150e Qze78 Qz1510 Qz1559 Qz14ff Qz14b5 Qz1511 Qz1512 Qz13fa Qz1554 Qz1555 Qz1556 Qz1557 Qz1509 Qz13f7 Qzc0 Qz1532 Qz1558 Qz155b Qz155c Qz155d Qz1534 Qz1504 Qz1535 Qzd2e Qzd22 Qz145a Qzd0f Qz1531 Qz1508 Qz36e6.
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
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial alloc_body s ->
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
End Qz36e7.

Module Qz36e8.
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
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7 Qzdfc Qzd75 Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1 Qz7b0 Qz14a5 Qz14bb Qz1523 Qze00 Qz13fc Qz1456 Qzd77 Qz1547 Qz1509 Qz1552 Qz14eb Qz14d4 Qz1507 Qz1551 Qz153b Qz1541 Qz1546 Qz1539 Qz14d1 Qz14d2 Qz1501 Qz1506 Qz9a8 Qz847 Qz81f Qz525 Qz81b Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz1c0 Qz7e9 Qz7e7 Qz5bd Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz55b Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz9a9 Qz80b Qz989 Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qz1b8 Qzafb Qz34d Qz1d6 Qza27 Qzd13 Qza07 Qzd5 Qzd1f Qzd19 Qze82 Qze83 Qze0e Qze84 Qza01 Qz1522 Qz1524 Qz1526 Qze85 Qz1505 Qz14f9 Qz143a Qz1445 Qzc41 Qz152c Qza14 Qza2a Qz7ca Qzb48 Qzb49 Qzb33 Qz1d1 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz11 Qzc4 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz1db Qz26 Qz462 Qz9e1 Qz849 Qz459 Qz9ca Qz9d9 Qz45f Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c Qz80c Qza11 Qzd8a Qzd97 Qz152b Qz14b5 Qz13f7 Qzc0 Qz14af Qzdfb Qz9f8 Qzd2d Qz1548 Qz14b4 Qz13fb Qz146e Qz123c Qzd81 Qz146d Qz13f8 Qz1457 Qz14b6 Qz7db Qz14b7 Qz14b9 Qzdff Qzd8d Qze0d Qz209 Qz14ba Qz152d Qz152e Qz152f Qz463 Qz5ed Qz7f2 Qz1530 Qz14fe Qz14fd Qz143e Qz152a Qzd89 Qze0f Qz1525 Qz155a Qz150e Qze78 Qz1510 Qz1559 Qz14ff Qz1511 Qz1512 Qz13fa Qz1554 Qz1555 Qz1556 Qz1557 Qz1532 Qz1558 Qz155b Qz155c Qz155d Qz1534 Qz1504 Qz1535 Qzd2e Qzd22 Qz145a Qzd0f Qz1531 Qz1508 Qz36e6 Qz1553 Qz1537 Qz1536 Qz1533 Qz1549 Qz1529 Qz136f Qz36e7.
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
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Qze0e.active_key_region|].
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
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
assert(Full:List.In f Qz14a5.withdrawal_account_changes)by(cbn[Qz14a5.withdrawal_account_changes map List.In]in *;tauto).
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
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(cmd,u)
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
End Qz36e8.

Module Qz36e9.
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
Import Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7 Qz15d5 Qz1454 Qz144e Qz144c Qz15df Qz1564 Qz1509 Qz14eb Qz14d4 Qzd77 Qz2c1 Qz1507 Qz152a Qz1457 Qz13fc Qz15d4 Qz14fe Qz14fd Qz1505 Qz1445 Qz143e Qzdfc Qzd75 Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1 Qz14b4 Qz13fb Qz146e Qz14af Qz1456 Qz123c Qzd81 Qz146d Qz13f8 Qz14b6 Qz7db Qz7d2 Qz14b7 Qz14b9 Qzdff Qzd8d Qze0d Qz209 Qz14ba Qz152d Qz152e Qz152f Qzd74 Qz463 Qz5ed Qz7f2 Qz1530 Qz14bb Qz1523 Qz1506 Qz80b Qzd8a Qzd97 Qz9a8 Qzd89 Qz1501 Qze0f Qz9a9 Qz1525 Qz152b Qz14f9 Qza14 Qza2a Qz7ca Qzb48 Qzb49 Qzb33 Qz1d1 Qz5d5 Qz7b5 Qz7b3 Qz7ce Qz7b0 Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qzc4 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz26 Qz462 Qz9e1 Qz847 Qz849 Qz7f3 Qz459 Qz988 Qz9ca Qz9d8 Qz81f Qz9d9 Qz45f Qzb0 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73 Qzd02 Qzcef Qzd69 Qzd6c Qz5bd Qz80c Qza11 Qzdfb Qz9f8 Qz9cc Qzd2d Qz155a Qz150e Qze78 Qz1510 Qz1559 Qz14ff Qz14b5 Qz1511 Qz1512 Qz13fa Qz1554 Qz1555 Qz1556 Qz1557 Qz13f7 Qzc0 Qz1532 Qz1558 Qz155b Qz155c Qz155d Qz1534 Qz1504 Qz1535 Qzd2e Qzd22 Qz145a Qzd0f Qz1531 Qz1508 Qz36e6 Qz15d6 Qz15dd Qz1f9a Qz144a Qz36e7 Qz36e8.
Open Scope N_scope.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* Folding a table of the transaction into the table of the block. *)
Theorem region_group_union {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf br tr dst src ret:
let builder:=BuilderKeyBuffer buf in let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
88<=w2n bs ->mapped initial ->reached Qz15.entry_call initial union_body s ->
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
88<=w2n bs ->mapped initial ->reached Qz15.entry_call initial (union_field_call off)s ->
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
End Qz36e9.

Module Qz36ea.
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
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7 Qz14b5 Qz80b Qzd8a Qzd97 Qz9a8 Qzd89 Qz1501 Qze0f Qz9a9 Qz1455 Qz150e Qze78 Qz1456 Qz1510 Qz9cc Qz7ca Qz45e Qz9f8 Qz26 Qza14 Qz45f Qz14b6 Qz1511 Qz1512 Qz13fa Qz13fb Qz146e Qz1516 Qz14a4 Qz1519 Qz1517 Qz151a Qz8a5 Qzaff Qz7b2 Qz7b0 Qz7b1 Qz9f1 Qzb1b Qza1 Qz9af Qz1480 Qz1556 Qz1521 Qz14bb Qzd77 Qz14d4 Qz1509 Qz14ff Qz14eb Qz1506 Qz14a5 Qz1481 Qz1528 Qz151f Qz7f8 Qz1515 Qz1514 Qz1513 Qz1483 Qz144c Qz1537 Qz1553 Qz1563 Qz1562 Qzf0f Qza01 Qz14f9 Qz15d5 Qz1454 Qz144e Qz15df Qz15dd Qz2c1 Qz1559 Qz14fd Qz1554 Qz1555 Qz14ba Qz14b7 Qz1557 Qz13f7 Qz13f8 Qzdfc Qzd75 Qz144b Qz147d Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz30c Qz633 Qzd04 Qz248 Qz7b4 Qz1476 Qz14b3 Qz14b4 Qz13fc Qz14af Qz123c Qzd81 Qz146d Qz1457 Qz7db Qz7d2 Qz14b9 Qzdff Qzd8d Qze0d Qz209 Qz152d Qz152e Qz152f Qzd74 Qz463 Qz5ed Qz7f2 Qz1530 Qz1523 Qz14fe Qz1445 Qz143e Qz1505 Qz1507 Qz152a Qz1525 Qz152b Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz5d5 Qz7b5 Qz7b3 Qz7ce Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qzc4 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz7f3 Qz459 Qz988 Qz9ca Qz9d8 Qz81f Qz9d9 Qzb0 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd02 Qzcef Qzd69 Qzd6c Qz5bd Qz80c Qza11 Qzdfb Qzd2d Qz155a Qzc0 Qz1532 Qz1558 Qz155b Qz1534 Qz1504 Qz1535 Qzd2e Qzd22 Qz145a Qzd0f Qz1531 Qz1508 Qz36e6 Qz155e Qz1564 Qz1f9a Qz155c Qz155d Qz36e7 Qz36e8 Qz36e9.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* Reading the account before its entry is made: a mark, then the witness. *)
Theorem region_account_read(X:word 64->N->Prop) m0 input ctxt s0 k entry s t bs pl rows n bo arr tx log buf addr nib lower rv:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36ea.

Module Qz36eb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzdf0 Qzd8a Qzd89 Qzc42 Qzd Qzb Qz1e Qz15 Qz1a0 Qz9b Qzd75 Qza12 Qz819 Qz3c6 Qz848.
Open Scope N_scope.
Import Qz144f Qz1452 Qzd88 Qz89e Qz12c Qz1bd Qz96.
Import Qz1453 Qzdee Qzd71 Qzd6c.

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
End Qz36eb.

Module Qz36ec.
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
Import Qz1751 Qzd5b Qz1752 Qzd37 Qz208 Qz1e2 Qz953 Qz2ef Qz30c Qza14 Qza16 Qzd39 Qz432 Qz1509 Qz14d4 Qz1505 Qza0 Qzd17 Qz822 Qz9c9 Qz459 Qzcfb Qzcfa Qzcf9.
Import Qz1865 Qz1839 Qzd7b Qz1448 Qz1459 Qz3c6.
Import Qz1306 Qz20f7 Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz1dd Qz9ab Qz1d0 Qz30ef Qzf Qz9ca Qzd14 Qzc7.
Import Qzd8a Qzd89 Qzc42 Qza12 Qz819 Qzd75 Qz145a Qzd7f Qzd79 Qzd78 Qz89e Qz84d Qzc45 Qz1bd Qzdee Qzd6c Qzd71 Qz12c Qz96 Qz2be Qzd77 Qz15 Qz1e3.
Import Qz130e Qzc46 Qz1f5c Qz1f58 Qz1cd5 Qz30f0 Qz1866 Qza0c Qz1a0 Qz7ca Qz848 Qzd16 Qz847.
Import Qz36eb.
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
End Qz36ec.

Module Qz36ed.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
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
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz15 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz459 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb0 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qz208.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze7d Qze7e Qze80 Qze81 Qze85 Qz350.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qzd9b Qz349.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea3 Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qzd9f.
Import Qzedb.
Import Qz1160 Qz175b Qz11ad Qzfc5.
Import Qz115f Qz115c Qz115d Qzef0 Qz873 Qz788.
Import Qz175a.
Import Qz15a0.
Import Qzedc.
Import Qz175c.
Import Qz1230 Qzf0e.
Import Qz175d Qz11be.
Import Qz175e.
Import Qz136 Qz324.
Import Qze8d.

Import Qzdea Qze94.

Import Qzede Qzedf Qzedd Qz312 Qzdaa Qzb05 Qzda3 Qzee6.
Import Qzf1e.
Import Qzf55 Qz175f Qzf15 Qz2d0 Qz377.
Import Qz1760 Qz11c1.
Import Qz1761 Qzfc2.
Import Qz1762.
Import extra.
Import option.
Import Qz6f Qzeb Qzec Qz27c Qz1d5.
Import Qz3c6 Qz255 Qz256.
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz150d Qz1564 Qzd77 Qz4b2 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a Qzd7c Qz19f.
Import Qz178b.
Import Qz1029 Qz9d Qz340 Qzd9e Qz12e4 Qz9c.
Import asm.
Import list.
Import alist.
Import Qzc46 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qzf7b Qz27d.
Import Qz1790 Qza0f.
Import Qze32 Qze6a Qze6d Qz1607 Qz17d9 Qz17da.
Import Qz17db Qz17dc Qz17e0.

Import Qz17e1.
Import Qz1153.
Import Qz5e2 Qz9d6.
Import Qz1154.
Import Qz114c.
Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz2e4.
Import Qz34f.
Import Qz8e Qz352 Qzb4 Qz353 Qzd7 Qz355 Qz4b0 Qzd5 Qz2e2.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qzc0 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import Qzb15.
Import Qzb16 Qz820 Qz7da.
Import Qzb17.

Import Qz13c7 Qz87e Qz87a.
Import Qz17e2.

Import Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6.
Import Qz344.
Import Qz345 Qz25e.
Import Qz137 Qz346.
Import Qz347 Qza2.
Import Qz311 Qz112.
Import Qz34a Qz171.
Import Qz86e.
Import Qz5dd Qz9ea Qz9eb Qz373 Qz4ae Qz86f Qz375.
Import Qz2d2.
Import Qz769 Qzddd Qzda6.
Import Qze0b.
Import Qz191.
Import Qz209 Qz2d3.
Import Qzf66 Qzea0.

Import Qz1da.
Import Qz17e3.
Import Qzd9c.
Import Qza8 Qzf9.
Import Qz1eb Qzfc Qz116.
Import Qz4b7.
Import Qz9cf Qz9d1.
Import Qz9dc Qz9e3 Qz5dc.
Import Qze8b Qz9d7 Qzde5 Qzde6.
Import Qzb12 Qz9e7.
Import Qzde4.
Import Qzf1f Qz9e9.

Import Qzcfc.
Import Qza03 Qzcf4.
Import Qzafd Qzd03.
Import Qz9e8.
Import Qzd07 Qzd04.
Import Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13.
Import Qzcbc Qz7a6.
Import Qzcff Qzcfe Qz5d1 Qzcac.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd1b.
Import Qz17e8.
Import Qz17e9.
Import Qzea1.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c.
Import Qz7d6 Qz5ed Qz7d9.
Import Qz5ec.
Import ffi.
Import Qz33b.
Import Qzd9d Qze87.
Import Qze88.
Import Qz89f Qz9ab Qz9ad Qz9ae.
Import Qz818.
Import Qzaf9.
Import Qzafa.
Import Qzafc.
Import Qz9cd Qz989.
Import Qzb01 Qz9db.
Import Qzb13 Qzb14 Qz5f7.
Import Qz508 Qz641 Qz1df Qzb00.
Import Qz795 Qz5ca.
Import Qzb1a.
Import Qzd05 Qzcf3.
Import Qze7f.
Import Qz8e7.
Import Qz381 Qzff Qz9a Qz2e9 Qz382 Qzed.

Import Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6.
Import Qz343 Qz250.
Import Qz3de.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz76 Qz3e3 Qz3d6 Qz32d.
Import Qz3e4 Qzf0.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz428 Qz45c Qz45a.
Import Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz465 Qz464.
Import Qz30b Qz30d Qz30e.
Import Qz5ce Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef.
Import Qz79e Qz7a0.

Import Qz506 Qz1ee Qz3d4.
Import Qz507 Qz1f2 Qzc1 Qzc8.
Import Qz1f0 Qz1f4 Qz3cd.
Import Qz50b Qz50c Qz423.
Import Qz50e.

Import Qzd14.
Import Qzcf7.
Import Qzd15.
Import Qz19b Qz7b2.
Import Qz7d8.

Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz51e.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c.


Import Qz9a7.
Import Qzd76.
Import Qz17eb Qz17ea.
Import Qzd7e.
Import Qzdfb Qzd22 Qzd2e Qzd2d.
Import Qzcf2 Qzcf5.
Import Qzcf6.

Import Qz17ec.
Import Qz17ed.

Import Qzd81 Qzf2c Qz9f1 Qz993.
Import Qzcaa.
Import Qz17ee.
Import Qz1448 Qz1458 Qz1457 Qz13fc.

Import Qz14d4 Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzc9d Qzca8 Qz3ce Qz7cd Qz957 Qzd16 Qza07 Qzd0b.
Import Qz1509 Qzd6e Qz1505.
Import Qz150c.
Import Qz14bb.
Import Qz17ef.

Import Qz9b4.
Import Qz145a Qzf0f.
Import Qz17f1.
Import Qzd09 Qzd17.
Import Qzd35 Qzd36.
Import Qz1751 Qz953.
Import Qz1306.
Import Qz2c86 Qzd37 Qz1752 Qz1753.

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
End Qz36ed.

Module Qz36ee.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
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
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz15 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz459 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb0 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qz208.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze7d Qze7e Qze80 Qze81 Qze85 Qz350.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qzd9b Qz349.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea3 Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qzd9f.
Import Qzedb.
Import Qz1160 Qz175b Qz11ad Qzfc5.
Import Qz115f Qz115c Qz115d Qzef0 Qz873 Qz788.
Import Qz175a.
Import Qz15a0.
Import Qzedc.
Import Qz175c.
Import Qz1230 Qzf0e.
Import Qz175d Qz11be.
Import Qz175e.
Import Qz136 Qz324.
Import Qze8d.

Import Qzdea Qze94.

Import Qzede Qzedf Qzedd Qz312 Qzdaa Qzb05 Qzda3 Qzee6.
Import Qzf1e.
Import Qzf55 Qz175f Qzf15 Qz2d0 Qz377.
Import Qz1760 Qz11c1.
Import Qz1761 Qzfc2.
Import Qz1762.
Import extra.
Import option.
Import Qz6f Qzeb Qzec Qz27c Qz1d5.
Import Qz3c6 Qz255 Qz256.
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz150d Qz1564 Qzd77 Qz4b2 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a Qzd7c Qz19f.
Import Qz178b.
Import Qz1029 Qz9d Qz340 Qzd9e Qz12e4 Qz9c.
Import asm.
Import list.
Import alist.
Import Qzc46 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qzf7b Qz27d.
Import Qz1790 Qza0f.
Import Qze32 Qze6a Qze6d Qz1607 Qz17d9 Qz17da.
Import Qz17db Qz17dc Qz17e0.

Import Qz17e1.
Import Qz1153.
Import Qz5e2 Qz9d6.
Import Qz1154.
Import Qz114c.
Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz2e4.
Import Qz34f.
Import Qz8e Qz352 Qzb4 Qz353 Qzd7 Qz355 Qz4b0 Qzd5 Qz2e2.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qzc0 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import Qzb15.
Import Qzb16 Qz820 Qz7da.
Import Qzb17.

Import Qz13c7 Qz87e Qz87a.
Import Qz17e2.

Import Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6.
Import Qz344.
Import Qz345 Qz25e.
Import Qz137 Qz346.
Import Qz347 Qza2.
Import Qz311 Qz112.
Import Qz34a Qz171.
Import Qz86e.
Import Qz5dd Qz9ea Qz9eb Qz373 Qz4ae Qz86f Qz375.
Import Qz2d2.
Import Qz769 Qzddd Qzda6.
Import Qze0b.
Import Qz191.
Import Qz209 Qz2d3.
Import Qzf66 Qzea0.

Import Qz1da.
Import Qz17e3.
Import Qzd9c.
Import Qza8 Qzf9.
Import Qz1eb Qzfc Qz116.
Import Qz4b7.
Import Qz9cf Qz9d1.
Import Qz9dc Qz9e3 Qz5dc.
Import Qze8b Qz9d7 Qzde5 Qzde6.
Import Qzb12 Qz9e7.
Import Qzde4.
Import Qzf1f Qz9e9.

Import Qzcfc.
Import Qza03 Qzcf4.
Import Qzafd Qzd03.
Import Qz9e8.
Import Qzd07 Qzd04.
Import Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13.
Import Qzcbc Qz7a6.
Import Qzcff Qzcfe Qz5d1 Qzcac.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd1b.
Import Qz17e8.
Import Qz17e9.
Import Qzea1.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c.
Import Qz7d6 Qz5ed Qz7d9.
Import Qz5ec.
Import ffi.
Import Qz33b.
Import Qzd9d Qze87.
Import Qze88.
Import Qz89f Qz9ab Qz9ad Qz9ae.
Import Qz818.
Import Qzaf9.
Import Qzafa.
Import Qzafc.
Import Qz9cd Qz989.
Import Qzb01 Qz9db.
Import Qzb13 Qzb14 Qz5f7.
Import Qz508 Qz641 Qz1df Qzb00.
Import Qz795 Qz5ca.
Import Qzb1a.
Import Qzd05 Qzcf3.
Import Qze7f.
Import Qz8e7.
Import Qz381 Qzff Qz9a Qz2e9 Qz382 Qzed.

Import Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6.
Import Qz343 Qz250.
Import Qz3de.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz76 Qz3e3 Qz3d6 Qz32d.
Import Qz3e4 Qzf0.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz428 Qz45c Qz45a.
Import Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz465 Qz464.
Import Qz30b Qz30d Qz30e.
Import Qz5ce Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef.
Import Qz79e Qz7a0.

Import Qz506 Qz1ee Qz3d4.
Import Qz507 Qz1f2 Qzc1 Qzc8.
Import Qz1f0 Qz1f4 Qz3cd.
Import Qz50b Qz50c Qz423.
Import Qz50e.

Import Qzd14.
Import Qzcf7.
Import Qzd15.
Import Qz19b Qz7b2.
Import Qz7d8.

Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz51e.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c.


Import Qz9a7.
Import Qzd76.
Import Qz17eb Qz17ea.
Import Qzd7e.
Import Qzdfb Qzd22 Qzd2e Qzd2d.
Import Qzcf2 Qzcf5.
Import Qzcf6.

Import Qz17ec.
Import Qz17ed.

Import Qzd81 Qzf2c Qz9f1 Qz993.
Import Qzcaa.
Import Qz17ee.
Import Qz1448 Qz1458 Qz1457 Qz13fc.

Import Qz14d4 Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzc9d Qzca8 Qz3ce Qz7cd Qz957 Qzd16 Qza07 Qzd0b.
Import Qz1509 Qzd6e Qz1505.
Import Qz150c.
Import Qz14bb.
Import Qz17ef.

Import Qz9b4.
Import Qz145a Qzf0f.
Import Qz17f1.
Import Qzd09 Qzd17.
Import Qzd35 Qzd36.
Import Qz1751 Qzd37 Qz953.
Import Qz1752 Qz1306.
Import Qz2c86 Qz1753.

Import Qz15ac Qz112f.
Import Qz114a Qz131b Qz1301 Qzebb.
Import Qz1508 Qz1532 Qz14f9.
Import Qz7e7.
Import Qz987 Qz5c2 Qz5c6 Qz5c0.
Import Qz1a1.
Import Qz9a9.


Import Qza04 Qza05.
Import Qza06.
Import Qza08 Qza0a.
Import Qzd08.
Import Qzd6a Qzd6f.
Import Qzd84 Qzd86.
Import Qzd87 Qzd88.
Import Qzd89.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4.
Import Qzdf5 Qzdf6 Qzdf7.
Import Qzdf8.
Import Qzdf9 Qzd85 Qz505.
Import Qz1453 Qz1f7f Qz1f7e.
Import Qz1f80.
Import Qz1f82 Qz156b.
Import Qz1f85.
Import Qz1f89 Qz1f87 Qz1f86.
Import Qz10b6 Qzdf2.
Import Qz10b7 Qz1f8f.
Import Qz1f90 Qz1f91 Qz1490 Qz8b Qz6a6 Qz5cd.
Import Qz1f8a Qz1f97 Qz1f92.
Import Qz14b5.
Import Qzdfa Qzd0f.
Import Qzd67.
Import Qz1484 Qz1485.
Import Qz1486 Qz1487 Qzafe.
Import Qzdf1 Qza2d Qz19d Qz1b8 Qzfe Qz13b.
Import Qz1488.
Import Qz148b.
Import Qz148c Qz148d Qz148e.
Import Qz148f.
Import Qz1491.
Import Qz1492.
Import Qz1493.
Import Qz14a4 Qz1f93.
Import Qz1f94.
Import Qz151a Qz13fa.

Import Qz157a Qz1f98 Qz1455 Qzd5e.


Import Qz10d5 Qz1750.
Import Qz36ed Qz15ae Qz15ad.
Import Qz1710.
Import Qzeb9 Qz8a6.
Import Qz1f99 Qzeba Qzaff.
Open Scope N_scope.
Local Opaque guest_table guestAst.

Example tail_keeps_nibble:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true /\
keeps_key nibble_key after_mpt_calls withdrawal_stmt=true.
Proof. vm_compute;split;reflexivity. Qed.

(* The nibble buffer at a reached withdrawal call is the startup one. *)



(* NIBPL of withdrawal_call_catalog_early / request_system_catalog_early from the startup nibble order
   (the body of ValidationNibbleBeforePayload.input_nibble_order start pl). *)
End Qz36ee.

Module Qz36ef.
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
Import Qz2be Qz36eb.
(* The region starts above the sponge area and the nibble buffer. *)
Definition kept_floor {F}(start:state 64 F)(X:word 64->N->Prop):=
forall out p en nib b n,reached Qz15.entry_call start output_init out ->reached output_init out p en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->X b n ->w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b.
Theorem withdrawal_witness_kept X m0 input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->kept_withdrawal X m0 en w bo arr ->
(forall b n,X b n ->w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36ef.

Module Qz36f0.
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
Import Qz36eb.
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
End Qz36f0.

Module Qz36f1.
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
Import Qz36eb Qz36f0.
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
End Qz36f1.

Module Qz36f2.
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
Import Qz36eb.
Theorem withdrawal_empty_kept {F} X m0 (start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->kept_withdrawal X m0 s w bo arr ->evaluate(empty_sender_call,s)=(None,t) ->kept_withdrawal X m0 t w bo arr.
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
apply(journal_kept X m0 s t w bo arr hp next Pass Hp Pt Size Dom Byte).
intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz36f2.

Module Qz36f3.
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
Import Qz36f1 Qz1f8c.
Import Qz1f80.
Import Qze78.
Import Qz36eb.
Import Qz36ef Qz36f2.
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
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36f3.

Module Qz36f4.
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
Import Qz36f3 Qz1487 Qzafe Qzc41.
Import Qz1f8e Qz36f1.
Import Qz1f80.
Import Qz156c.
Import Qz36eb.
Import Qz36ef Qz36f2.
Section Complete.
Context (X:word 64->N->Prop)(m0:word 64->word_lab 64).
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in kept_floor start X ->
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36f4.

Module Qz36f5.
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
Import Qz10b7 Qz36f4 Qz36f1 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Import Qz36eb.
Import Qz36ef Qz36f2.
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
reached Qz15.entry_call start output_init out ->reached output_init out credit_body s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36f5.

Module Qz36f6.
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
Import Qz10b7 Qz36f4 Qz36f1 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz36f5 Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3.
Import Qz36eb.
Import Qz36ef Qz36f2.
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
reached Qz15.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
reached Qz15.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
(withdrawal_complete_tables_layout X m0) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
reached Qz15.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36f6.

Module Qz36f7.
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


Import Qz17ec.
Import Qzd6e.
Import Qz14bb.

Import Qz1532.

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
Import Qz1f9c Qz1f93 Qzaff Qz15af Qz1f9d.
Import Qz1751 Qzd5b Qz1752 Qzd37 Qz208 Qz1e2 Qz953 Qz2ef Qz30c Qza14 Qza16 Qzd39 Qz1509 Qz14d4 Qz1505 Qza0 Qzd17 Qz822 Qz9c9 Qz459 Qzcfb Qzcfa Qzcf9.
Import Qz1865 Qz1839 Qzd7b Qz1448 Qz1459 Qz3c6.
Import Qz1306 Qzd Qz257 Qzb Qz150d Qz45e Qzd35 Qz1e Qz1dd Qz9ab Qz1d0 Qzf Qz9ca Qzd14 Qzc7.
Import Qzd8a Qzd89 Qza12 Qz819 Qzd75 Qz145a Qzd7f Qz89e Qz84d Qzc45 Qz1bd Qzdee Qzd6c Qzd71 Qz12c Qz96 Qz2be Qzd77 Qz15 Qz1e3.
Import Qz130e Qzc46 Qz1f5c Qz1f58 Qz30f0 Qz1866 Qza0c Qz1a0 Qz7ca Qz848 Qzd16 Qz847.
Import Qz8a6 Qz222d Qz248 Qz9af Qzc42 Qz1cd5 Qz20f7 Qzd79 Qzd78 Qz8a5 Qz9b Qz9c3 Qz30f1 Qz30ef Qz1857 Qz432 Qz30a Qz3174 Qz150b Qz19be Qz1fdd Qz36ee Qzeba Qz9b0.
Import HostMemory.
Import Qz36eb Qz36ef Qz36ec.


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
reached Qz15.entry_call start output_init out ->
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
End Qz36f7.

Module Qz36f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzdf0 Qzd8a Qzd89 Qzc42 Qzd Qzb Qz1e Qz15 Qz1a0 Qz9b Qzd75 Qza12 Qz819 Qz3c6 Qz848.
Open Scope N_scope.
Import Qz144f Qz1452 Qzd88 Qz89e Qz12c Qz1bd Qz96.
Import Qz1453 Qzdee Qzd71 Qzd6c.
Import Qze68 Qze6a Qze32 Qze6d Qz116e Qz145a Qz80b Qz136f Qze35 Qzd81 Qzdff.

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
End Qz36f8.

Module Qz36f9.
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
Import Qz116e Qz36f8.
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
End Qz36f9.

Module Qz36fa.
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
Import Qz116e Qz36f8 Qz36f9.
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
refine(complete_tables_at_frame_layout last (Qz8a.leave_local u last(strlit "e")) bo arr idx w eq_refl _);apply(complete_tables_at_frame_layout z last _ _ _ _(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.

End PassiveCommit.
End Qz36fa.

Module Qz36fb.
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
Import Qz2be Qz36f8.
Theorem withdrawal_witness_linked input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->linked_withdrawal en w ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36fb.

Module Qz36fc.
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
Import Qz36f8.
Theorem withdrawal_empty_linked {F} (start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->linked_withdrawal s w ->evaluate(empty_sender_call,s)=(None,t) ->linked_withdrawal t w.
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
apply(journal_linked s t w bo arr idx hp next St Pass Hp Pt Size Dom Byte).
intros x _ Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz36fc.

Module Qz36fd.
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
Import Qz36fa Qz1f8c.
Import Qz1f80.
Import Qze78.
Import Qz36f8.
Import Qz36fb Qz36fc.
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
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36fd.

Module Qz36fe.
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
Import Qz36fd Qz1487 Qzafe Qzc41.
Import Qz1f8e Qz36fa.
Import Qz1f80.
Import Qz156c.
Import Qz36f8.
Import Qz36fb Qz36fc.
Section Complete.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36fe.

Module Qz36ff.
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
Import Qz10b7 Qz36fe Qz36fa Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Import Qz36f8.
Import Qz36fb Qz36fc.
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
reached Qz15.entry_call start output_init out ->reached output_init out credit_body s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz36ff.
