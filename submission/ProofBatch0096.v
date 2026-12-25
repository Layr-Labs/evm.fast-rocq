From Candidate Require Import ProofBatch0083 ProofBatch0094 ProofBatch0006 ProofBatch0000 ProofBatch0075 ProofBatch0034 ProofBatch0002 ProofBatch0001 ProofBatch0055 ProofBatch0021 ProofBatch0038 ProofBatch0059 ProofBatch0004 ProofBatch0062 ProofBatch0056 ProofBatch0051 ProofBatch0007 ProofBatch0064 ProofBatch0039 ProofBatch0089 ProofBatch0088 ProofBatch0040 ProofBatch0010 ProofBatch0053 ProofBatch0044 ProofBatch0071 ProofBatch0095 ProofBatch0054 ProofBatch0057 ProofBatch0092 ProofBatch0067 ProofBatch0024 ProofBatch0073 ProofBatch0065 ProofBatch0066 ProofBatch0011 ProofBatch0069 ProofBatch0003 ProofBatch0058 ProofBatch0093 ProofBatch0063 ProofBatch0045 ProofBatch0012 ProofBatch0081 ProofBatch0072 ProofBatch0052 ProofBatch0029 ProofBatch0014 ProofBatch0060 ProofBatch0091 ProofBatch0025 ProofBatch0035 ProofBatch0078 ProofBatch0023 ProofBatch0082 ProofBatch0036 ProofBatch0022 ProofBatch0068 ProofBatch0084 ProofBatch0031 ProofBatch0030 ProofBatch0013 ProofBatch0080 ProofBatch0076 ProofBatch0085 ProofBatch0070 ProofBatch0041 ProofBatch0077 ProofBatch0090 ProofBatch0027 ProofBatch0009 ProofBatch0037 ProofBatch0043 ProofBatch0028 ProofBatch0048 ProofBatch0087 ProofBatch0074.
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
From Stdlib.Sorting Require Permutation.

Module Qz2280.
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
Import Qz1c13 Qz21de Qzd4 Qz3 Qz1850 Qz44f Qz4a Qz23 Qze2e Qz18 Qz2ac Qz5d5 Qz1067 Qz81 Qz11c8 Qzed2 Qzc54 Qze3 Qz12cb Qze99 Qz5 Qz670 Qzc08 Qz1e Qz1f29 Qz1ef6 Qz1077 Qz6a5 Qz159 Qzd60 Qz129d Qz8c5 Qzeed Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem linked_read_witness input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first ws item kb lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
apart_from(fun b n=>(b=tx /\n=72) \/(b=msg /\n=176))item ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
call_records s t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work ((h & Ptr & _ & _ & _ & Ready) & _ & _ & hp & old & fresh & warm & Lay & Sep) Gap Run Time.
pose proof Lay as(H & Al & Limit & BT & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(X:=fun b len=>(b=tx /\len=72) \/(b=msg /\len=176) \/
exists r,List.In r fresh /\instance_segments r b len).
assert(Sites:storage_cache_sites s X).
{ refine(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower X D Sys At U Pair H Limit Work Ready _ _).
- intros b len c count [A|[A|(r & In & Seg)]] Other;try solve[apply(Gap b len c count);auto].
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
apply(apart_instances item r);[intros a sz d l E F;apply(Sep r I a sz d l);[now right|exact F]|exact Seg|exact Other].
- rewrite Run;exact Time. }
destruct Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(W:forall b len a,X b len ->contained_word b len a ->w2n bs<=w2n b ->24<=len ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros b len a I C Lo Size End.
assert(Low:88<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;lia).
pose proof(Order nib Nib)as N;pose proof C as Bounds;unfold contained_word in Bounds.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X D Sys At U Pair H Limit (eq_trans Eq Nib) ltac:(lia) ltac:(lia)).
- exists b,len;repeat first[assumption|split|lia].
- exact Sites.
- exact Run.
- exact Time. }
pose proof(w2n_lt hp)as Max.
split.
- unfold gas_cell;apply(W msg 176);[right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia].
- assert(Pass:forall spec,call_mark spec ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Kind(q & r & Hq & Slot & Tr).
unfold heap_ptr_at in Hq;rewrite H in Hq;injection Hq as <-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & actual & rest & E & Sl & _).
assert(In:List.In actual fresh)by(rewrite E;apply in_elt).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2 Sl)as Read;rewrite Slot in Read;injection Read as Id.
pose proof(reusable_address_unique s hp hp r actual (proj1 Tr)(proj1(proj1 Group actual I))Id)as Same;subst actual.
exists top,r;split;[exact P|split].
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite <-Slot;unfold gas_cell;apply(W tx 72);[left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia].
- apply(truncate_row_raise_bound t hp top r);[|exact(proj1 Span)].
refine(truncate_row_segments s t hp r Tr Dom Byte _).
intros b len a Seg Cell.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & Size & End).
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg)as Lo.
apply(W b len a);[right;right;exists r;auto|exact Cell|lia|exact Size|exact End]. }
intros(A & B);split;[exact(Pass _ (or_introl eq_refl) A)|exact(Pass _ (or_intror eq_refl) B)].
Qed.
End Qz2280.

Module Qz2281.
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
Import Qz1f0d Qz1c13 Qz21de Qz2219 Qz227f Qz2280 Qz1f20 Qz1c11 Qz1f24 Qz1f3a Qz3 Qz1 Qz44f Qz23 Qz18 Qzdf7 Qz185f Qz1c4f Qz2ac Qz5d5 Qz1067 Qz630 Qz81 Qz11c8 Qzf19 Qze3 Qze97 Qz5 Qzc08 Qz1010 Qz1e Qz8f2 Qz6ac Qz129f Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem linked_read_body input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys read_storage_body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
apart_from(fun b n=>(b=tx /\n=72) \/(b=msg /\n=176))item ->
has_word c(strlit "addr")addr ->account_block_key c bs addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
transaction_fields_after_record c tx ->remaining_links c tx ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
call_records c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Sk Ord Fields Links Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
destruct(linked_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb Mc Addr Sk Ord R Fields Links Cache Key Run)
as(mid & last & L & End & Close & A & Km & Cm & Rm & Same & Lm).
refine(call_records_trans c mid t tx msg (conj Same(fun _=>Lm)) _).
refine(call_records_trans mid last t tx msg _ (call_records_frame last t tx msg Close)).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ Mc Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(call_records_frame mid last tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) Mm K Write)as Ck.
assert(Rk:runtime_message_tables marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
refine(call_records_trans mid mark last tx msg (call_records_frame mid mark tx msg Entry) _).
refine(call_records_trans mark marked last tx msg (call_records_block mark marked bs pl rows n bo arr tx log builder msg fence first value
(runtime_msg_state_frame mid mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Rm) Rk Mm Write) _).
refine(call_records_trans marked before last tx msg (call_records_frame marked before tx msg Next) _).
refine(call_records_trans before done_ last tx msg _ (call_records_frame done_ last tx msg Exit)).
refine(linked_read_witness input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v
D Sys (reached_trans _ _ _ _ _ _ At AtWitness) U Pair Sponge PL Order Work
(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gap Read _).
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End Qz2281.

Module Qz2282.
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
Import Qz1f0d Qz1c13 Qz21de Qz2219 Qz2280 Qz20d7 Qz1f20 Qz3 Qz1 Qz44f Qz23 Qz18 Qz185f Qz1c4f Qz2ac Qz5d5 Qz1067 Qz630 Qz81 Qz11c8 Qzf19 Qze3 Qze97 Qz5 Qzc08 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem linked_original_read input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
apart_from(fun b n=>(b=tx /\n=72) \/(b=msg /\n=176))item ->
has_word c(strlit "addr")addr ->account_block_key c bs addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
call_records c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 Mc) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(call_records_frame c t tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) Mm K Write)as Ck.
assert(Rk:runtime_message_tables marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
refine(call_records_trans c mark t tx msg (call_records_frame c mark tx msg Entry) _).
refine(call_records_trans mark marked t tx msg (call_records_block mark marked bs pl rows n bo arr tx log builder msg fence first value
(runtime_msg_state_frame c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry R) Rk Mm Write) _).
refine(call_records_trans marked before t tx msg (call_records_frame marked before tx msg Next) _).
refine(call_records_trans before done_ t tx msg _ (call_records_frame done_ t tx msg Exit)).
refine(linked_read_witness input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v
D Sys (reached_trans _ _ _ _ _ _ At AtWitness) U Pair Sponge PL Order Work
(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gap Read _).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End Qz2282.

Module Qz2283.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz54 Qz81 Qz3 Qz5 Qz64e Qz64f Qz1010 Qze3 Qze1.
(* Site form of checked_normal_frame_control: the frame predicate holds at every lexically reached state
   of a checked phrase, up to the entry of a special phrase. *)
Lemma frame_dec_clock {F}(x:state 64 F):state_frame(dec_clock x)=state_frame x.
Proof. destruct x;reflexivity. Qed.
Lemma frame_set_var {F}(x:state 64 F) k v:state_frame(set_var k v x)=state_frame x.
Proof. destruct x;reflexivity. Qed.
Lemma frame_set_locals {F}(x:state 64 F) l:state_frame(set_locals l x)=state_frame x.
Proof. destruct x;reflexivity. Qed.
Section Sites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Variables (special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:returning_frame_calls root start P allow.
Hypothesis Special:forall p,special p=true ->normal_frame root start P p.


End Sites.

Import Qz1454.
(* Site form of checked_lexical_frame_control: the frame predicate along every lexical path of a checked root. *)
Section LexicalSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Variables (special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:lexical_frame_calls root start P allow.
Hypothesis Special:forall p,special p=true ->lexical_frame root start P p.


End LexicalSites.

Import Qz318 Qz31e.
(* A marked call site reached from a root is lexical when every function callable from the root is clean. *)
End Qz2283.

Module Qz2284.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1453 Qz2283 Qz1454 Qz54 Qz64f Qz5 Qz1010.
Open Scope N_scope.

(* Follow the spine until the cut. For a left sibling require the full
   frame check, since that sibling can finish before the next site. *)
Section Cut.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Variables (mark:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:lexical_frame_calls root start P allow.
Local Abbreviation clean:= (checked_frame_control (fun _=>false) allow).
Local Abbreviation pre:= (contextual_prefix_check (fun _=>false) mark allow).

Theorem lexical_cut_sites:pre root=true ->P(state_frame start) ->
forall q x,lreach root start q x ->
P(state_frame x) \/ exists p y,mark p=true /\lreach p y q x.
Proof.
intros Check Pin q x L.
assert(A:(P(state_frame x) /\ (clean q=true \/pre q=true)) \/exists p y,mark p=true /\lreach p y q x).
2:{ tauto. }
induction L as[|q x q' x' L IH Step];[left;auto|].
destruct IH as[(Px & Test)|(p & y & Hit & R)].
2:{ right;exists p,y;split;[exact Hit|econstructor;eassumption]. }
destruct(mark q)eqn:Cut.
{ right;exists q,x;split;[exact Cut|econstructor;[constructor|exact Step]]. }
left.
assert(Full:forall a,clean a=true ->lexical_frame root start P a).
{ exact(checked_lexical_frame_control root start P Code (fun _=>false) allow Env
ltac:(intros p Bad;discriminate)). }
destruct Step;cbn[checked_frame_control contextual_prefix_check]in Test;rewrite Cut in Test;
repeat rewrite Bool.andb_true_iff in Test;try rewrite frame_set_var;try rewrite frame_set_locals;try rewrite frame_dec_clock.
- tauto.
- tauto.
- split;[apply(Full p ltac:(tauto)s u None (lrs _ _ _ _ _ _ L(l_seql _ _ _))H I Px)|tauto].
- destruct(negb _);intuition discriminate.
- intuition discriminate.
- assert(C:clean p=true)by intuition discriminate.
pose proof(Full p C _ _ _ (lrs _ _ _ _ _ _ L(l_wbody _ _ _ _ H H0 H1))H2)as Keep.
split;[|left;exact C].
destruct H3 as[->| ->];refine(Keep I _);rewrite frame_dec_clock;exact Px.
- destruct dst as[[[] ?]|];intuition discriminate.
- split;[exact(Env _ _ _ _ _ _ _ L(conj eq_refl eq_refl)ltac:(tauto) H _ val H0 Px)|tauto].
Qed.
End Cut.
End Qz2284.

Module Qz2285.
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
Import Qz1c13 Qz21de Qz227c Qz1f14 Qzd4 Qz4a Qzdf7 Qz1765 Qz9d Qz185f Qze97 Qz8f2 Qz6a5 Qz129f Qz8c5 Qz4f.
Open Scope N_scope.

Lemma storage_buffer_records {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order x msg ->transaction_fields_after_record x tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
call_records x y tx msg /\message_warm_order y msg /\transaction_fields_after_record y tx /\
(forall addr,account_block_key x bs addr ->account_block_key y bs addr) /\
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache Warm Fields G D B Foot.
assert(W:forall a,w2n a+8<=w2n heap_limit ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
pose proof(cache_prefix_frame x y ws cache kb bs pl rows n bo arr tx log builder msg fence first Cache Low High Ord G D B W)as Post.
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
assert(Ry:runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
pose proof Rx as(hp & _ & _ & _ & H & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Ord)as Gap.
split.
- destruct Foot as[A|[A|A]].
+ apply(call_records_heap x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;lia.
+ apply(call_records_heap x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;right;lia.
+ exact(key_buffer_records x y bs pl rows n bo arr tx log builder msg fence first (proj1 Ord) Gap G D B A Rx).
- split;[|split;[|split]].
+ apply(message_warm_order_frame x y msg ltac:(lia));[intros a [Start End];apply W;lia|exact Warm].
+ apply(transaction_field_floor_frame x y tx Fields);intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia.
+ intros addr;exact(sload_key_frame x y bs pl rows n bo arr tx log builder msg fence first addr kb Rx Low High Ord G D B W).
+ exact Post.
Qed.
End Qz2285.

Module Qz2286.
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
Import Qzd65 Qz1f1a Qz1f0a Qz1f0d Qz1c13 Qz21de Qz2219 Qz227c Qz1f19 Qz1f18 Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qzf18 Qz16a Qz1388 Qz1531 Qz138a Qz4a Qzde Qzf20 Qz18 Qzdf7 Qzdf2 Qz1765 Qz67 Qz185f Qz1c4f Qz40 Qz54 Qz6f5 Qzefe Qze97 Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz1530 Qz6a5 Qzf83 Qzc06 Qz129f Qz8c5 Qz8f.
Import Qz137b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Lemma storage_warm_records {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order c msg ->transaction_fields_after_record c tx ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
call_records c t tx msg /\message_warm_order t msg /\transaction_fields_after_record t tx /\
(forall addr,account_block_key c bs addr ->account_block_key t bs addr) /\
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Warm0 Fields Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
assert(Rx:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Prefix as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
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
pose proof Layout as(_ & _ & _ & _ & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:message_warm_order e msg).
{ apply(message_warm_order_frame c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold contained_word in Cptr;lia|exact Warm0]. }
assert(Q:supported_set_key(table_address b)(array_order(table_arrays_at b))(array_capacity(table_arrays_at b))
(block_key_address bs)hp(table_bytes b)).
{ destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B.
left;left;rewrite Wb0;lia. }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Post:cache_prefix u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix) Order G1 D1 B1 U1)as Cz.
exact(cache_supported_set e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(cache_frame_eq z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl)) Field Tb2 Hp Al Lim Q Me T K V Run2).
}
assert(Ru:runtime_message_tables u2 bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
split.
- refine(call_records_trans c e _ tx msg (key_buffer_records c e bs pl rows n bo arr tx log builder msg fence first
(proj1 Order) Gap G1 D1 B1 U1 Rx) _).
refine(call_records_trans e u2 _ tx msg _ (call_records_frame u2 _ tx msg Final)).
assert(Bwarm:List.In b warm)by(rewrite Warm;right;now left).
exact(call_records_set e u2 e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b _ _ v2
Layout Ru (or_intror(or_introl Bwarm)) Me eq_refl eq_refl T K V Run2).
- split.
{ apply(message_warm_order_frame e _ msg ltac:(lia));[|exact WarmOrder].
intros ptr Cell.
change(memory(state_frame (leave_local c u1(strlit "k")))ptr=memory e ptr);rewrite Final.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence (w2n first-w2n fence))by(right;auto).
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b ((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
exact(reusable_set_segment e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(apart_as_segments _ _)Sep _ _ Own) ltac:(unfold contained_word in *;lia)). }
split;[|split].
+ apply(transaction_field_floor_frame c _ tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
change(gas_cell(state_frame (leave_local c u1(strlit "k")))tx(record_offset spec)=gas_cell c tx(record_offset spec));rewrite Final.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b ((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
change(gas_cell u2 tx(record_offset spec)=gas_cell c tx(record_offset spec));unfold gas_cell.
rewrite(reusable_set_segment e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ (tx+n2w(record_offset spec))%w Lb Sz Top
(proj1(apart_as_segments _ _)Sep _ _ Own) ltac:(unfold contained_word;rewrite frame_slot_offset by lia;lia)).
apply U1;right;rewrite frame_slot_offset by lia;lia.
+ intros addr Key.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
apply(account_block_key_frame_k u2 _ bs addr Final).
exact(warm_block_key e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (account_block_key_frame_k z1 e bs addr eq_refl Kz) Me T K V Run2).
+ exact(cache_frame_eq u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final Post).
Qed.
End Qz2286.

Module Qz2287.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0d Qz1c13 Qz21de Qz1453 Qz2284 Qz212c Qz212f Qz2130 Qz2285 Qz2286 Qz3 Qz2b5 Qzf18 Qz1218 Qz1383 Qz1531 Qzde Qz11ff Qz1454 Qzf21 Qz18 Qzdf7 Qz1765 Qz185f Qz1c4f Qz2ac Qz31e Qz81 Qz54 Qz55 Qze97 Qz5 Qz1010 Qz8f2 Qz6ac Qz129f Qz4f.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_before_records {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order h msg ->transaction_fields_after_record h tx ->
(forall x site args,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
call_records h x tx msg /\message_warm_order x msg /\transaction_fields_after_record x tx /\
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr) /\site=original_phrase) /\
(forall x site args body ls rt v z,lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
Qz81.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->call_records h z tx msg) /\
(forall x site f args body ls rt v z,lreach opcode h site x ->calls_here site f args ->
(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
call_records h z tx msg /\globals z=globals x).
Proof.
intros M Links Ev Fr Kb K88 Kpl Order PL All Ch Wh Fh.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\call_records h u tx msg /\
message_warm_order u msg /\transaction_fields_after_record u tx /\cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,account_block_key h bs addr ->account_block_key u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (E & R & W & Fld & Cu & K).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(call_records_trans h u z tx msg R(call_records_frame u z tx msg Eq))|].
split;[change(message_warm_order(state_frame z)msg);rewrite Eq;exact W|].
split;[change(transaction_fields_after_record(state_frame z)tx);rewrite Eq;exact Fld|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(account_block_key_frame_k u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(call_records_frame h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
set(Q:=fun u:state 64 F=>P u /\exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->calls_here q f argv ->
prefix_call f=true ->Qz81.entry_call u f argv bdy ls rt ->
evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->
P z /\(forall c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d ->
exists c' d',linked_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run (E & R & W & Fld & Cu & K).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(storage_buffer_records u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu W Fld Gl D B)
as(Rz & Wz & Fz & Kz & Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split.
+ exact(conj(eq_trans(f_equal (fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj(call_records_trans h u z tx msg R Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))).
+ intros c d Lu.
assert(Tables:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
exact(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ (state_frame u) u eq_refl Pre)as(Pu & c & d & Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz & Lz).
exact(MoveQ z (state_frame z) eq_refl(conj Pz(Lz c d Lu))). }
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move (state_frame u) u eq_refl Pre)as Pu.
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z (state_frame z) eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(E & R & W & Fld & Cu & K).
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as(_ & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(storage_warm_records en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) W Fld Run)
as(Rz & Wz & Fz & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev en z _ (proj1 Mu) Run)E)|].
refine(conj(call_records_trans h u z tx msg R (call_records_trans u en z tx msg (call_records_frame u en tx msg eq_refl) Rz))
(conj Wz(conj Fz(conj Cz _)))).
intros addr A;exact(Kz addr(account_block_key_frame_k u en bs addr eq_refl(K addr A))). }
split.
2:{ split.
2:{ intros u q f argv bdy ls rt v z Visit Call Kind En Run.
set(cut:=fun p=>forallb(fun stmt=>negb(is_call_to f stmt))(subs p)).
assert(Test:contextual_prefix_check (fun _=>false) cut prefix_call opcode=true).
{ unfold cut;destruct Kind as[->| ->];vm_compute;reflexivity. }
destruct(lexical_cut_sites opcode h Q (proj1 M) cut prefix_call Calls Test
(MoveQ h (state_frame h) eq_refl Qh) q u Visit)as[End|(p & y & Hit & Tail)].
2:{ exfalso;exact(ncall_reach _ _ _ _ _ _ Hit Tail Call). }
pose proof(proj1(MoveQ (state_frame u) u eq_refl End))as Pu.
assert(Allowed:prefix_call f=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as((_ & Post & _) & _).
split;[exact Post|].
exact(proj1(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb
Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run (proj1 Pu) (All q u Visit))). }
intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u (strlit "warm_storage_key") argv bdy ls rt Visit Call eq_refl En z v Run (proj1 Ready))as Post.
exact(proj1(proj2(Move (state_frame z) z eq_refl Post))). }
intros x site args At Here.
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Whole At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(_ & Rx & Wx & Fx & Cx & Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cx(conj Kx Shape))))).
Qed.
End Qz2287.

Module Qz2288.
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
Import Qz1f0d Qz1c13 Qz21de Qz2282 Qz227b Qz2287 Qz2134 Qz105f Qzd4 Qz3 Qz44f Qzde Qzf21 Qz18 Qzdf7 Qz1765 Qz185f Qz1c4f Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qze3 Qz5 Qzc08 Qz1010 Qz1e Qz8f2 Qz6ac Qz129f Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem sstore_original_records input ctxt s0 k lower sys h x t bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
apart_from(fun base len=>(base=tx /\len=72) \/(base=msg /\len=176))cache ->
message_warm_order h msg ->transaction_fields_after_record h tx ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz81.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
call_records h t tx msg.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache Sep Warm Fields At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(proj1(sstore_before_records h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl Order PL All Cache Warm Fields) x site args At Here)
as(Rx & _ & _ & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
refine(call_records_trans h x t tx msg Rx _).
refine(call_records_trans x c t tx msg (call_records_frame x c tx msg eq_refl) _).
exact(linked_original_read input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v
D Sys (reached_trans _ _ _ _ _ _ Hit Body) U P Sponge PL Nib Work
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep Addr
(account_block_key_frame_k x c bs target eq_refl (Keys target Key)) Run Time).
Qed.
End Qz2288.

Module Qz2289.
Import Qz1ef8.
Import Qz8e9 Qz927.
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
Import Qzd65 Qz1f0d Qz1c13 Qz21de Qz2139 Qz1f38 Qz2281 Qz227b Qz20f7 Qz212e Qz182c Qz184b Qz1f31 Qz212c Qz212d Qz2288 Qz2133 Qz2134 Qz1c32 Qz1f1e Qz1f2a Qz1f3a Qz105f Qz6aa Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz184e Qzde Qz1281 Qzd52 Qz184 Qzf21 Qz18 Qzdf7 Qz185f Qzc0c Qz1c4f Qz2ac Qz5d5 Qzd5d Qz31e Qz81 Qz11c8 Qz129a Qz54 Qzed2 Qze3 Qz1293 Qze97 Qz5 Qzc08 Qz1010 Qz1e Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qzd60 Qzebc Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Lemma located_index_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
linked_block_index s bs ->
(w2n key+27<=w2n bs+80 \/ (w2n heap_limit<=w2n key /\ w2n key+20<=dimword 64)) ->
account_block_key s bs key.
Proof.
intros RM Index [Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct Index as(hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_current_records input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
(w2n target+27<=w2n bs+80 \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
read_indexes x bs tx ->remaining_links h tx ->(G t /\R t) /\read_indexes t bs tx /\call_records h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Marks.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
destruct(beacon_get_storage_original input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr (All _ _ Visit) Order PL Gap After O BA Low
(account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep OriginHead InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(located_index_key z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(read_indexes_state_frame x z bs tx (eq_sym Close) Ix)) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
split.
{ exact(beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ OriginHead (cache_input_gap pl bs msg next ltac:(lia) ltac:(lia) LocZ)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
split.
{
exact(beacon_get_storage_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(read_indexes_state_frame x c bs tx eq_refl Ix) Run Time). }
pose proof(account_block_key_frame_k z c bs target Close Kz)as Kc.
pose proof(proj2(proj1(proj2 Gh)))as Fh.
pose proof(sstore_original_records input ctxt s0 k lower sys h u z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target original_phrase read_args _ ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache
ltac:(intros base len r l I;apply(Sep base len r l);tauto) (proj1(proj1(proj2 Gh))) Fh
Visit Called Enter Read Tz)as Orig.
assert(Prev:call_records h c tx msg)by exact(call_records_trans h z c tx msg Orig (call_records_frame z c tx msg Close)).
refine(call_records_trans h c t tx msg Prev _).
refine(linked_read_body input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws next kb lower v
D Sys (reached_trans _ _ _ _ _ _ Hit Body) U P Sponge PL Nib Work
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
_ Ax Kc (All _ _ At) Order _ (proj2 Prev Marks) Run Time).
- intros base len r l I;apply(GapZ base len r l);tauto.
- change(transaction_fields_after_record(state_frame x)tx);rewrite Close;exact(proj2(proj1(proj2 Gz))).
Qed.
End Qz2289.

Module Qz228a.
Import Qz8e9 Qz927 Qzc08 Qz1ef7.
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
Import Qz1f0d Qz1c13 Qz227b Qz2136 Qz212e Qz182c Qz184b Qz212c Qz2133 Qz2134 Qz1c32 Qz1f1e Qz105f Qz101e Qz8b7 Qzd4 Qz3 Qz1 Qz138d Qz144e Qz44f Qz184e Qzde Qzd52 Qz1b3d Qzf21 Qz18 Qzdf7 Qz185f Qz1c4f Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz129a Qz11fb Qze3 Qz138e Qz5 Qz1010 Qz1e Qz215c Qz8f2 Qz6ac Qz1631 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma located_write_entry {F}(h x:state 64 F) ev cm target kb site args p ls rt:
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Qz81.entry_call x(strlit "set_storage")args p ls rt ->
p=function_body guestFn_set_storage /\
has_word(set_locals ls(dec_clock x))(strlit "addr")target /\
has_word(set_locals ls(dec_clock x))(strlit "key")kb.
Proof.
intros M Fr Ev Kb Fit Safe Ptr Cell At Here En.
assert(T:has_word x(strlit "target")target).
{ destruct(first_mark_run original_binding (strlit "set_storage") opcode
original_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(sstore_located_target h mid ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell
(caller_path_lexical _ _ _ _ _ Prefix))as T.
unfold has_word;rewrite(lreach_lkeep (strlit "target") original_phrase _ _ _ ltac:(vm_compute;reflexivity)Rest);exact T. }
assert(K:has_word x(strlit "key")kb).
{ destruct(first_mark_run binds_storage_key (strlit "set_storage") opcode
(Dec(strlit "key")One(Var Global evm_key_name)key_bound_code) h x site args eq_refl At Here)as(mid & Prefix & Rest).
destruct evm_startup_checks as(_ & _ & Closed & _).
pose proof(proj2(lreach_keeps_key _ _ Closed _ _ _ _ (proj1 M)(proj2(proj2 sstore_key_check))
(caller_path_lexical _ _ _ _ _ Prefix)))as G.
apply lreach_dec_inv in Rest;destruct Rest as[[-> _]|(v & E & _ & Next)];[contradiction|].
change(FLOOKUP(globals mid)evm_key_name=Some v)in E;rewrite G in E;unfold evm_key_name in E;rewrite Kb in E;injection E as <-.
unfold has_word;rewrite(lreach_lkeep (strlit "key") key_bound_code _ _ _ ltac:(vm_compute;reflexivity)Next).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Args.
change(List.In args [storage_actual_args])in Args;destruct Args as[<-|[]].
destruct En as(vs & A & Look & _).
unfold has_word in T,K;cbn[storage_actual_args OPT_MMAP eval]in A;rewrite T,K in A.
destruct(FLOOKUP(locals x)(strlit "new_value"))as[value|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(lreach_code _ _ _ _ (proj1 M) At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
repeat split;reflexivity.
Qed.

Theorem located_original_post input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz81.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(beacon_original_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(read_indexes_state_frame x c bs tx eq_refl Ix) Run Time).
Qed.
End Qz228a.

Module Qz228b.
Import Qz1ef8.
Import Qz8e9 Qz927.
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
Import Qz1f0d Qz1c13 Qz213a Qz227a Qz1f38 Qz227b Qz20f7 Qz182c Qz184b Qz1f31 Qz212c Qz2289 Qz212d Qz228a Qz2133 Qz2134 Qz1c32 Qz1f1e Qz105f Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz184e Qzde Qzd52 Qzf21 Qz18 Qzdf7 Qz185f Qz1c4f Qz2ac Qz5d5 Qze93 Qz31e Qz81 Qz11c8 Qz129a Qz54 Qz12c5 Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem located_current_word input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
(w2n target+27<=w2n bs+80 \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
read_indexes x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
scratch_value sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->
startup_stack x ev rec ->startup_stack t ev rec /\memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(located_original_post input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & _).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(located_index_key z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(read_indexes_state_frame x z bs tx (eq_sym Close) Ix)) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
split.
- exact(current_storage_stack input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia) Fr (startup_stack_data x c ev rec eq_refl Live)
Ax (All _ _ At) Order PL Gap After O BA Low
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(account_block_key_frame_k z c bs target Close Kz)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
- exact(current_storage_word input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb sp watch D Map Base Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia) HighPtr High Below Ax (All _ _ At) Order PL Gap After O BA Low
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(account_block_key_frame_k z c bs target Close Kz)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End Qz228b.

Module Qz228c.
Import Qz8e9 Qz927.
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
Import Qz2128 Qz182c Qz184b Qz1c32 Qz8b7 Qz3 Qz1 Qz44f Qz184e Qzd52 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz146d Qz146f Qz1631.
Import Qz2109 Qz2129 Qz1f11 Qze93 Qzde.
Import Qz210a.
Import Qz1c59 Qz12c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_set_storage).

Theorem sstore_lookup_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin,(four_word_value s ->four_word_value en) /\(forall ev rec,frame_record ev ->startup_stack s ev rec ->startup_stack en ev rec) /\(forall sp watch,scratch_value sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->memory en watch=memory s watch) /\
mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
evaluate(initial_inner_lookup,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qze3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qze3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(startup_stack_frame_eq after en ev rec Frame).
exact(optional_startup_stack input ctxt s0 k account after target v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec
D Map (Qze3.reached_trans _ _ _ _ _ _ (Qze3.reached_trans _ _ _ _ _ _ Sys Path) At)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase) Arg Fr
(startup_stack_frame_eq s account ev rec Entry Live) U P Read ltac:(lia)). }
split.
{ intros sp watch Ptr Below High.
rewrite(f_equal (@memory 64 _) Frame:memory en=memory after),<-(f_equal (@memory 64 _) Entry:memory account=memory s).
exact(optional_high_ga input ctxt s0 k account after target v watch sp lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ (Qze3.reached_trans _ _ _ _ _ _ Sys Path) At)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase) Arg
ltac:(rewrite(f_equal (@globals 64 _) Entry:globals account=globals s);exact Ptr) Below High U P Read ltac:(lia)). }
refine(conj _(conj (MoveG after en Frame Ga)(conj (MoveR after en Frame Ra)
(conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End Qz228c.

Module Qz228d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2109 Qz1f21 Qz210b Qz210a Qz3 Qz1 Qzde Qzd52 Qz1f22 Qz18 Qz2ac Qze93 Qz81 Qzeff Qz11ab Qz11ae Qz11a9 Qz12cb Qz5 Qz670 Qzc08 Qz1522 Qz1469 Qz159 Qzeed Qzebc Qz16c3 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import ListNotations.

Theorem journal_word {F}(s t:state 64 F)hp log inner key value ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->truncate_row s hp inner ->
w2n log+journal_bytes<=w2n(table_address inner) ->w2n log+journal_bytes<=w2n hp ->

FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address inner) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Lim Row Far Room J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(typed_jset_writer_frame _ s s t hp log inner key value ret Row M H Lim ltac:(lia) J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=heap_next hp(n2w(table_bytes inner)))in *.
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:truncate_row en top inner).
{ apply(truncate_row_raise_bound en hp top inner);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp inner Row De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp inner b len Row Seg).
pose proof(journal_before_linked_row s hp log inner Row Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
intros a High;rewrite(f_equal (@memory 64 _) Fr:memory t=memory fin).
change scratchStart with (w2n heap_limit)in High.
rewrite(reusable_set_high en fin top inner key value rv (proj1 R) Hen (proj2 Span)
(path_mapped _ _ _ _ M At) Te Ke Ve Ev a High).
apply Jf;lia.
Qed.

Theorem value_word {F}(s t:state 64 F)hp log target key ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->truncate_row s hp target ->
w2n log+journal_bytes<=w2n(table_address target) ->w2n log+journal_bytes<=w2n hp ->
four_word_value s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "inner")(table_address target) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Tr Far Room Width J Cap T K Run.
destruct(bounded_value_jset_frame s t hp target key ret Width M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
intros a High;rewrite(f_equal (@memory 64 _) Exit:memory t=memory fin).
rewrite(journal_word en fin h log target key hp rv Me He (proj2 Span) Re Far ltac:(lia) Je C Tab Key Val Ev a High).
apply Old;right;change scratchStart with (w2n heap_limit)in High;lia.
Qed.
End Qz228d.

Module Qz228e.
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
Import Qz1f21 Qz3 Qz17c Qzde Qz1c23 Qz17b Qzcf8 Qz6a3 Qz3a0 Qz18 Qz145e Qz67 Qze93 Qz81 Qz54 Qz679 Qz5 Qz159 Qz17a Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Theorem constructor_word {F}(s t:state 64 F)name hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(named_inner_constructor name,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Run.
destruct(returning_local_call s t (Some name) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
pose proof(table_input_shapes (dec_clock s) vs ls rt body (proj1 M) Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
intros a High;change(memory(state_frame t)a=memory s a);rewrite Frame.
change(function_body guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(av & pc & ll & sh & val & u & last & A & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
assert(C:code en=guest_table)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 88) val C eq_refl Call)as(p & Ptr & Room & Lim & -> & Mem & G)end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n hp+88<=w2n(heap_next hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
pose proof(proj1(mapped_preserved _ _ _ _ Call M))as Cu.
assert(W:table_writes_separate table_fields bound a).
{ apply(table_field_writes bound hp a);[exact Cu|reflexivity| |change scratchStart with (w2n heap_limit)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold slot_shape;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(run_memory_cell table_fields bound a Cu W (table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity) _ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz228e.

Module Qz228f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz228e Qz228d Qz2109 Qz1 Qzde Qzd52 Qz1524 Qz18 Qz145e Qz1468 Qze93 Qz54 Qz11ae Qz11a9 Qz5 Qz670 Qzc08 Qz1465 Qz159 Qzeed Qzebc.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Lemma storage_miss_word {F}(s t:state 64 F)tx hp log kb target registry addr:
mapped s ->transaction_storage_directory s tx hp log kb target registry ->w2n log+journal_bytes<=w2n hp ->
has_word s(strlit "outer")(table_address target) ->
has_word s(strlit "addr")addr ->evaluate(storage_write_miss,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M (_ & _ & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _) Bound T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
intros a High;rewrite(f_equal (@memory 64 _) Exit:memory t=memory fin).
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G by(cbn;tauto);exact J).
assert(Cen:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,G by(cbn;tauto);exact Cap).
rewrite(journal_word en fin h log target addr hp rv Me He (proj2 Span) Re Far ltac:(lia) Jen Cen Tab Key Val Ev a High).
rewrite(f_equal (@memory 64 _) Entry:memory en=memory mid).
exact(constructor_word s mid (strlit "inner") hp M H Fit Alloc a High).
Qed.
End Qz228f.

Module Qz2290.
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
Import Qz1c6 Qz2112 Qzd54 Qzd4 Qz3 Qz17c Qz1 Qz1471 Qz158 Qz156c Qz1667 Qz156e Qz4a Qzed5 Qz137b Qz6ad Qzd52 Qz184 Qz18 Qz145e Qz1468 Qz2ac Qzf82 Qz81 Qz54 Qzeef Qzdd3 Qz11ab Qz11ae Qz11a9 Qze99 Qze97 Qz5 Qz670 Qz10bf Qzc08 Qz64c Qz146b Qz146c Qz1465 Qz159 Qzeed Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Permutation.
Import lemmas.
Theorem scratch_journal_frame {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
w2n heap_limit<=w2n key ->w2n key+table_bytes outer<=dimword 64 ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->segment_apart b n log journal_bytes ->
apart_from(fun c len=>c=b /\len=n)outer ->contained_word b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away High KeyFit M T K V Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,table_address r=table_address outer /\table_bytes r=table_bytes outer /\truncate_row fin top r /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)r)).
{ destruct(public_set_high_key en fin next outer key (Word value) rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[Same|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj eq_refl(conj eq_refl(conj(raise_row_bound fin next top outer Same More)(fun b n _ D=>D)))).
+ unfold heap_ptr_at in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(relocated_row_keeps_segment_apart fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r & Id & Width & Done & Disjoint);exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(truncate_row_frame fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(state_frame t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(separated_row_set_word en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(apart_as_segments _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold contained_word in Cell;unfold segment_apart in ApartLog;lia.
Qed.


Theorem scratch_jset_group {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->w2n heap_limit<=w2n key ->w2n key+table_bytes target<=dimword 64 ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate((function_body guestFn_jset),s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr High KeyFit T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:apart_from(fun b n=>b=log /\n=journal_bytes)target).
{ intros b n c k [-> ->] D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_ & _ & End).
destruct(scratch_journal_frame s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap Away High KeyFit M T K V Run)
as(top & row & P & A & Grow & Id & Width & Done & Apart & Keep).
assert(Each:forall q b len,List.In q peers ->instance_segments q b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\segment_apart b len log journal_bytes /\
apart_from(fun c k=>c=b /\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base & W & Wide & Rep) & Gap).
split;[exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold segment_apart in *;tauto|].
intros x n c k [-> ->] D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L & N & E) & Gap & S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply group_cons.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(runtime_group_data_frame s t hp top owns peers
(group_sub s hp owns (target::peers) peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+ exact(proj1 Done).
+ intros b n c k O D.
refine(Apart b n (proj2(proj2(Bounds _ _ O))) _ b n c k (conj eq_refl eq_refl) D).
intros x m d l [-> ->] S;exact(Safe _ _ _ _ O S).
+ intros q I _.
assert(Gap:apart_from(instance_segments q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_ & _ & E) & _ & S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L & N & E).
refine(Keep b len a L N E Gap _ W);intros x m c k [-> ->] S;exact(Safe _ _ _ _ O S).
Qed.

Theorem scratch_outer_group {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->w2n heap_limit<=w2n key ->w2n key+table_bytes target<=dimword 64 ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\root_known_empty t(table_address src) /\
has_word t(strlit "inner")(table_address src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group
(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Ge:reusable_instance_group en h owns(target::src::peers)).
{ eapply(runtime_group_data_frame mid en h h owns _ (group_same mid h owns(src::target::peers) (target::src::peers) ltac:(intros;cbn;tauto) Peers) (N.le_refl _)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Entry). }
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
assert(Ne':forall q,List.In q(src::peers) ->table_address target<>table_address q).
{ intros q [<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(scratch_jset_group en fin h log target key hp rv owns (src::peers) Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap) Re High KeyFit Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Ev)
as(top & row & P & At & Grow & Id & Size & Done & Gf & Keep & Rest).
assert(Same:forall b len a,instance_segments src b len ->contained_word b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(state_frame t)a=memory(state_frame mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid h src Ready Z)as(Src & Empty & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exists top,row,src;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(raise_row_bound t h top src(truncate_row_segments mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold root_known_empty,gas_cell;rewrite(Same(table_address src)88);[exact Empty|left;auto|].
unfold contained_word;rewrite Addr,frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- split;[unfold has_word;rewrite(Qz137b.kl _ _ (strlit "inner") _ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(Qz137b.kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+ eapply(runtime_group_data_frame fin t top top owns _ (group_same fin top owns(row::src::peers) (src::row::peers) ltac:(intros;cbn;tauto) Gf) (N.le_refl _)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)).
* intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Exit).
+ split.
* intros q [<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
* split.
-- intros b len a O Gap W;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold contained_word in W;lia))).
-- intros q b len a I Seg W;change(memory(state_frame t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq & Wq & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold contained_word in W;lia))).
Qed.

Theorem scratch_miss_group {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->w2n heap_limit<=w2n key ->w2n key+table_bytes target<=dimword 64 ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->has_word s(strlit "key")valuekey ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(scratch_outer_group s u hp log target key owns peers M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Sel)
as(h & row & src & Ptr & A & Grow & Id & Width & Addr & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_group u t h log src valuekey ret owns (row::peers) (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Tail)
as(top & updated & Pt & At & Span & Eq & W & Rt & Gt & Keep' & Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End Qz2290.

Module Qz2291.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd65 Qz1c6 Qz210c Qz228d Qz210e Qz228f Qz2109 Qz2110 Qz2290 Qz2121 Qz2120 Qz211c Qz210a Qzd54 Qz8b7 Qzd4 Qz17c Qz1 Qz156e Qz1669 Qz184e Qzde Qz6ad Qzd52 Qz18 Qze93 Qz64 Qzed2 Qze97 Qz5 Qzc08 Qz146c Qz1465 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz4f.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Import panProps.
Import Parameters.
Theorem selected_stack_word {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n log+journal_bytes<=w2n tx ->(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
four_word_value s ->frame_record ev ->startup_stack s ev rec ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec /\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M (prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice) After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+journal_bytes<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
assert(SizeOuter:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell s tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique s hp hp outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
assert(Use:w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+table_bytes outer<=dimword 64))by(now rewrite SizeOuter).
destruct (match Use with
| or_introl Early => outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro
(storage_early_query s tx hp log kb outer registry target Live Early) Table Addr Group Diff Bounds Log Sel
| or_intror Hi => scratch_outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro
(proj1 Hi) (proj2 Hi) Table Addr Group Diff Bounds Log Sel
end)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Checked;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
split.
2:{ intros watch High.
rewrite <-(storage_miss_word s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(value_word u t h log src kb ret (mapped_preserved _ _ _ _ Sel M) PtrU (proj2 Grow) Ready ltac:(rewrite New;lia) ltac:(lia)
_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(value_stack u t h log src kb ret ev rec (mapped_preserved _ _ _ _ Sel M) PtrU (proj2 Grow) Ready ltac:(rewrite New;lia) ltac:(lia) Fr
(storage_miss_stack s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel) _
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(value_word u t hp log r kb ret M H Fit (truncate_row_frame s u hp r eq_refl Tr) Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(value_stack u t hp log r kb ret ev rec M H Fit (truncate_row_frame s u hp r eq_refl Tr) Far Room Fr (startup_stack_frame_eq s u ev rec eq_refl Stack) _ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qz2291.

Module Qz2292.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qz8c3 Qzd65 Qz6aa Qz8b7 Qzd4 Qz3 Qz1 Qz8d5 Qz4a Qz1298 Qz1281 Qz184 Qz18 Qzdf2 Qzf19 Qz54 Qz128c Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qzebc.

Open Scope N_scope.

Definition table_repeat_key_at {F}(s:state 64 F)base off bytes key:=
exists hp row,heap_ptr_at s hp /\leaf_table_slot s base off(table_address row) /\
truncate_row s hp row /\table_bytes row=bytes /\repeat_read_key s hp row key.




Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)
(msg fence first:word 64)(owner:message_table_owner)(spec:record_table)
(record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>table_repeat_key_at st base (record_offset spec)bytes key).



End RuntimeMark.
End Qz2292.

Module Qz2293.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz8b7 Qz8c3 Qz1c6 Qz8d7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzf19 Qz81 Qz54 Qze97 Qz5 Qz6a5 Qz4f Qz8c5 Qzd65 Qze99 Qz7.
Import Qz203d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Import Qz1e86 Qzf51 Qzef6 Qzf0c Qz12cb Qzf01 Qzf19 Qzde Qzf0d Qz6f5.
Import Parameters.
Import Qz203e Qzcdb Qz1296 Qz1297 Qz1281 Qz185d Qz1c52 Qz670.
Import finite_map.
Import Qz1c55 Qzf79.
Section BlockRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation Tables:=(@optional_child_tables F bs pl rows n bo arr tx log builder msg fence first child).
Theorem block_child_rows_until_witness_scratch(s t:state 64 F) key rv:
frame_record child ->mapped s ->Tables s ->has_word s(strlit "addr")key ->
(((linked_block_index s bs /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/ heap_block_read s bs key) \/table_resident_key_at s bs 72 20 key) ->
(forall en last,reached block_lookup_tail s after_block_read en ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Tables en ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->Tables last) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros Fr M Seed Key Query Witness Run.
destruct(block_lookup_frame_reached_read _ _ s t key rv (reached_root _ _) (proj1 M) Key Run)
as[Eq|(en & fin & before & last & v & Site & Frame & K & Record & Next & Kb & Wsite & Read & Exit)].
- exact(optional_child_tables_frame _ _ _ _ _ _ _ _ _ _ _ _ _ s t Eq Seed).
- pose proof(optional_child_tables_frame _ _ _ _ _ _ _ _ _ _ _ _ _ s en Frame Seed)as(R & Links & floor & a & b & Room & Rows).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
destruct(rebase_child_rows en bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows (proj1 Links)(proj2 Links))as(hp & H & Al & Fit & Rebased).
pose proof(block_read_mark_child_rows en fin bs pl rows n bo arr tx log builder msg fence first hp child a b key v Me R H Fr Rebased (proj1 Links)(proj2 Links) K Record)as Preserved.
assert(Rt:runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first).
{ destruct Query as[[(Index & High & End)|Heap]|Resident].
- exact(proj1(high_block_read_mark en fin bs pl rows n bo arr tx log builder msg fence first key v R
(block_index_frame s en bs Frame Index) High End Me K Record)).
- exact(heap_block_read_mark en fin bs pl rows n bo arr tx log builder msg fence first key v R
(heap_block_read_frame s en bs key Frame Heap) Me K Record).
- exact(proj1(returning_block_mark_keeps_resident_key en fin bs pl rows n bo arr tx log builder msg fence first key v Me R (table_resident_key_frame s en bs 72 20 key Frame Resident) K Record)). }
assert(Lt:child_message_links fin child msg).
{ pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Lo & Hi & _).
apply(two_region_links en fin child msg fence first Fr Lo Hi);[| |exact Links].
- exact(block_read_mark_high en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record).
- intros addr Low End;exact(block_read_mark_owned en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record
fence (w2n first-w2n fence) addr (or_intror(conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)). }
assert(Post:Tables fin)by(split;[exact Rt|split;[exact Lt|exists hp,a,b;auto]]).
assert(Scratch:FLOOKUP(globals before)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ change(FLOOKUP(globals(state_frame before))(strlit "scratch_ptr")=FLOOKUP(globals(state_frame s))(strlit "scratch_ptr"));rewrite Next,<-Frame.
apply(proj1(block_read_mark_layout en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record));unfold setter_layout_keys;cbn[List.map List.In];tauto. }
exact(optional_child_tables_frame _ _ _ _ _ _ _ _ _ _ _ _ _ last t Exit
(Witness before last Wsite Kb Scratch (optional_child_tables_frame _ _ _ _ _ _ _ _ _ _ _ _ _ fin before Next Post) Read)).
Qed.


End BlockRows.
End Qz2293.

Module Qz2294.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz8b7 Qz8c3 Qz1c6 Qz8d7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzf19 Qz81 Qz54 Qze97 Qz5 Qz6a5 Qz4f Qz8c5 Qzd65 Qze99 Qz7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Import Qz1e86 Qzf51 Qzef6 Qzf0c Qz12cb Qzf01 Qzf19 Qzde Qzf0d Qz6f5.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1e Qz5d5 Qz203e Qz12ad Qz187b Qz159 Qz129b Qze99 Qzf0d Qz1285 Qz8d7 Qz16e6 Qzeed Qzebc Qzc06 Qz44f Qz8e9 Qz31e Qz454 Qz330 Qz4a Qzc08.
Local Opaque guestAst.
Theorem witness_optional_child_tables input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first child nib sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached Qz1e.entry_call start after_block_read en ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock last ->
optional_child_tables bs pl rows n bo arr tx log builder msg fence first child en ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
frame_record child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
(forall off,off=168 \/ off=176 ->w2n bs<=w2n(load_table(memory en)child off)) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->
optional_child_tables bs pl rows n bo arr tx log builder msg fence first child last.
Proof.
intros D start Site U P Time (Tables & Links & floor & a & b & Room & Rows) Sponge Nib Below Fr Sp Cap Order Run.
destruct(rebase_child_rows en bs pl rows n bo arr tx log builder msg fence first child floor a b Tables Rows (proj1 Links)(proj2 Links))as(hp & Ptr & Al & Fit & Reb).
pose proof Tables as(h & old & fresh & warm & H & _ & _ & Bs & Tx & Fence & Msg & Top & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib rv D Site U P Time Ptr Al ltac:(lia) Sponge Nib Below Run)
as(next & Stop & Align & Span & Block & Ts & Dom & Byte & Cells).
pose proof(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Block Ts Dom Byte Cells)as Rt.
assert(High:forall addr,w2n child<=w2n addr ->memory last addr=memory en addr).
{ intros addr Bound;pose proof(proj1 Fr)as Low.
exact(reached_witness_high_cell input ctxt initial k en last rv nib addr hp sp lower D Site ltac:(lia) Ptr Fit Sp ltac:(lia) U P Time Nib ltac:(change(w2n heap_limit)with scratchStart in Fit;lia) Run). }
assert(C:forall f,f<=176 ->load_table(memory last)child f=load_table(memory en)child f).
{ intros f Fld;unfold load_table;f_equal;apply High;rewrite frame_slot_offset by lia;lia. }
assert(MsgCell:forall f,f<=160 ->load_table(memory last)msg f=load_table(memory en)msg f).
{ intros f Fld;unfold load_table;f_equal;apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof Reb as(Pa & Pb & Wa & Wb & Ra & Rb & Apart).
assert(Keep:forall r,w2n bs<=w2n(table_address r) ->truncate_row en hp r ->truncate_row last hp r).
{ intros r Low R;apply(truncate_row_segments en last hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros p size addr Seg (Lo & Hi).
pose proof(storage_segment_above_header en hp r p size R Seg).
pose proof(reusable_table_contents_segments en hp _ _ _ _ Rep Base Wide p size Seg)as(_ & _ & End).
apply Cells;lia. }
split;[exact Rt|split].
- unfold child_message_links in *;rewrite !C,!MsgCell by lia;exact Links.
- exists hp,a,b;split;[exact Room|]. unfold child_access_rows;rewrite !C by lia.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Keep a ltac:(rewrite Pa;apply Order;auto) Ra)(conj(Keep b ltac:(rewrite Pb;apply Order;auto) Rb) Apart)))))).
Qed.
End Qz2294.

Module Qz2295.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd4 Qzef0 Qz3 Qz1 Qz4a Qz184 Qz18 Qz2292 Qzefe Qze99 Qze97 Qz670 Qzc08 Qzf79 Qz159 Qzc06 Qzddd Qzeed Qzebc Qz4f.

Import Qz1379 Qz203d.
Open Scope N_scope.

Theorem table_resident_key_segments {F}(s t:state 64 F)hp stop base off bytes key:
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->gas_cell t base off=gas_cell s base off ->
(forall row,leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
forall b len a,instance_segments row b len ->contained_word b len a ->memory t a=memory s a) ->
table_resident_key_at s base off bytes key ->table_resident_key_at t base off bytes key.
Proof.
intros Ptr Next Grow Domain Byte Field Keep (h & row & H & Slot & Ready & Size & Query).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
specialize(Keep row Slot Ready).
exists stop,row;split;[exact Next|split;[split|]].
- rewrite Domain;exact(proj1 Slot).
- rewrite Field;exact(proj2 Slot).
- split.
+ exact(widen_truncate_row t hp stop row Grow
(truncate_row_segments s t hp row Ready Domain Byte Keep)).
+ exact(conj Size(widen_resident_read_key hp stop row key Query Grow)).
Qed.



Theorem peer_set_keeps_table_resident_key {F}(s t:state 64 F)hp selected set_key value ret
base record_bytes off bytes key:
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
reusable_instance_ready s hp selected ->mapped s ->
has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")set_key ->
has_word s(strlit "value")value ->
88<=w2n base ->24<=record_bytes ->w2n base+record_bytes<=w2n hp ->off+8<=record_bytes ->
apart_from(fun b len=>b=base /\len=record_bytes)selected ->
(forall peer,leaf_table_slot s base off(table_address peer) ->truncate_row s hp peer ->
apart_from(instance_segments peer)selected) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
table_resident_key_at s base off bytes key ->table_resident_key_at t base off bytes key.
Proof.
intros Ptr Align Limit Ready Map T K V Low Size Bound Off RecordApart Peers Run Query.
destruct(setter_layout_globals s t hp ret Map Ptr Align Limit Run)as(_ & stop & Next & _ & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(reusable_set_segment s t hp selected set_key value ret Ready Ptr Limit Map T K V Run)as Frame.
refine(table_resident_key_segments s t hp stop base off bytes key Ptr Next (proj1 Span)Domain Byte _ _ Query).
- unfold gas_cell;apply(Frame base record_bytes _ Low Size Bound
((proj1(apart_as_segments _ _))RecordApart base record_bytes(conj eq_refl eq_refl))).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros peer Slot Row b len a Segment Cell.
destruct(proj1 Row)as(Floor & Width & Stride & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Floor Stride b len Segment)
as(PeerLow & PeerSize & PeerTop).
exact(Frame b len a PeerLow PeerSize PeerTop
((proj1(apart_as_segments _ _))(Peers peer Slot Row)b len Segment)Cell).
Qed.
End Qz2295.

Module Qz2296.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8c3 Qzd65 Qz6aa Qzd4 Qz3 Qz1 Qz4a Qz184 Qz18 Qz67 Qzf19 Qz54 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz4f.

Open Scope N_scope.

Import Qz8d5 Qz1296 Qzdf2 Qz1293 Qzf84.



Import Qzed2 Qz203d Qz2295.
Theorem transaction_set_keeps_block_repeat {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_resident_key_at s bs 72 20 addr ->
List.In row tx_rows ->gas_cell s tx(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->table_resident_key_at t bs 72 20 addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & r & post & Ef & ((_ & Cell) & _));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(Low & Len & Top).
apply(peer_set_keeps_table_resident_key s t hp r key value ret bs 80 72 20 addr H Al Lim Ready M T K V Low Len Top ltac:(lia));[| |exact Run|exact Idx].
- intros b len b' len' [-> ->] Seg;exact(Away bs 80 b' len' O Seg).
- intros q Slot Row.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address(old++pre))(map table_address(post++warm))(table_address r) ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
Theorem transaction_read_keeps_block_repeat {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_resident_key_at s bs 72 20 key ->
List.In row tx_rows ->mapped s ->has_word s(strlit name)key ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->table_resident_key_at t bs 72 20 key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(table_resident_key_frame fin t _ _ _ _ Exit).
exact(transaction_set_keeps_block_repeat en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(table_resident_key_frame s en _ _ _ _ Entry C) Member SlotE Me T K V Body).
Qed.
End Qz2296.

Module Qz2297.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz8b7 Qz8c3 Qz1c6 Qz8d7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzf19 Qz81 Qz54 Qze97 Qz5 Qz6a5 Qz4f Qz8c5 Qzd65 Qze99 Qz7.
Import Qz203d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Import Qz1e86 Qzf51 Qzef6 Qzf0c Qz12cb Qzf01 Qzf19 Qzde Qzf0d Qz6f5.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1e Qz5d5 Qz203e Qz12ad Qz187b Qz129b Qze99 Qzf0d Qz1285 Qz8d7 Qz16e6 Qzeed Qzebc Qzc06 Qz44f Qz8e9 Qz31e Qz454 Qz330 Qz4a Qzc08.
Local Opaque guestAst.
Import Qz1878 Qz1ee3 Qz2293 Qz2294 Qz1296 Qz1281 Qz8b8 Qze3 Qz23 Qz450.
Import panProps.
Import Qz1297 Qz1295 Qz12be Qzf79 Qz1c55.
Import Qz2296.
Definition optional_block_query {F}(s:state 64 F)bs key:=
((linked_block_index s bs /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/heap_block_read s bs key) \/table_resident_key_at s bs 72 20 key.
Theorem optional_child_rows_from_entry input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first child key sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
frame_record child ->optional_child_tables bs pl rows n bo arr tx log builder msg fence first child s ->
optional_account_query tx s key ->has_word s(strlit "addr")key ->optional_block_query s bs key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
live_child_table_layout t child /\nested_child_rows t child.
Proof.
intros D start Site U P Lower Fr Tables Phase Key Query Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(Q:=fun u:state 64 HostMemory.HostMemory=>optional_block_query u bs key /\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
apply(optional_tables_live_layout bs pl rows n bo arr tx log builder msg fence first child t).
apply(optional_child_rows_until_block_with bs pl rows n bo arr tx log builder msg fence first child Q s t key ret).
- intros u v Frame [Qu Su];split.
+ destruct Qu as[[(I & Low & End)|Heap]|Repeat];[left;left;exact(conj(block_index_frame u v bs Frame I)(conj Low End))|left;right;exact(heap_block_read_frame u v bs key Frame Heap)|right;exact(table_resident_key_frame u v bs 72 20 key Frame Repeat)].
+ change(FLOOKUP(globals(state_frame v))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Frame;exact Su.
- intros u v Mu (R & _) Ku Mark [Qu Su];split.
+ destruct Qu as[[(I & Low & End)|Heap]|Repeat].
* left;left;split;[|exact(conj Low End)]. exact(transaction_read_keeps_block_index u v bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32)"addr" key R I (or_introl eq_refl)Mu Ku Mark).
* left;right;exact(transaction_read_keeps_heap_block u v bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32)"addr" key R Heap (or_introl eq_refl)Mu Ku Mark).
* right;exact(transaction_read_keeps_block_repeat u v bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32)"addr" key R Repeat (or_introl eq_refl)Mu Ku Mark).
+ rewrite(transaction_read_mark_layout u v bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32)"addr" key R (or_introl eq_refl) Mu Ku Mark);[exact Su|unfold setter_layout_keys;cbn[List.map List.In];tauto].
- exact(conj Query Sp).
- exact Fr.
- exact Ms.
- exact Tables.
- exact Phase.
- exact Key.
- intros block last v At [Qb Sb] K R Body.
apply(block_child_rows_until_witness_scratch bs pl rows n bo arr tx log builder msg fence first child block last key v
Fr (path_mapped _ _ _ _ Ms At) R K Qb);[|exact Body].
intros en fin Visit K' Keep R' Read;pose proof(reached_trans _ _ _ _ _ _ At Visit)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
destruct(initialized_witness_workspace_order input ctxt initial k en after_block_read en D Root (reached_root _ _))as(owner & nib & B & Nib & Below & Sponge).
pose proof R' as(Tables' & Links' & Warm').
pose proof Tables' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bg & _);rewrite Bg in B;injection B as <-.
assert(Order:forall off,off=168 \/ off=176 ->w2n bs<=w2n(load_table(memory en)child off)).
{ intros off O;pose proof(runtime_warm_tables_above_block en bs pl rows n bo arr tx log builder msg fence first child Tables' Links' off O);lia. }
pose proof(reached_return_time _ _ _ _ Hit)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
exact(witness_optional_child_tables input ctxt initial k en fin v lower bs pl rows n bo arr tx log builder msg fence first child nib sp D
Root U P ltac:(lia) R' Sponge Nib Below Fr (eq_trans Keep Sb) Cap Order Read).
- exact Run.
Qed.
End Qz2297.

Module Qz2298.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz8b7 Qz8c3 Qz1c6 Qz8d7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzf19 Qz81 Qz54 Qze97 Qz5 Qz6a5 Qz4f Qz8c5 Qzd65 Qze99 Qz7.
Import Qz2292.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Import Qz1e86 Qzf51 Qzef6 Qzf0c Qz12cb Qzf01 Qzf19 Qzde Qzf0d Qz6f5.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1e Qz5d5 Qz203e Qz12ad Qz187b Qz129b Qze99 Qzf0d Qz1285 Qz8d7 Qz16e6 Qzeed Qzebc Qzc06 Qz44f Qz8e9 Qz31e Qz454 Qz330 Qz4a Qzc08.
Local Opaque guestAst.
Import Qz2293 Qz2294 Qz1296 Qz1281 Qz8b8 Qze3 Qz23 Qz450.
Import panProps.
Import Qz2297.
Import finite_map.
Import Qz1e87 Qz1e82 Qz467 Qz1e84 Qzf4e Qzf47 Qzd4 Qz8c Qz325 Qz8b1.
Import alignment.
Import Qz203d Qzed2 Qzc08 Qz670 Qzd60 Qz54 Qz1282 Qz6a5 Qz1 Qzc0c Qz184 Qzebc Qz6aa Qz159 Qz1281.
Lemma resident_key_in_owned_region {F}(s:state 64 F)hp owns members specs items base spec key b len:
reusable_instance_group s hp owns members ->
(forall r,List.In r items ->List.In r members) ->
List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
owns b len ->w2n b<=w2n key ->w2n key+24<=w2n b+len ->w2n b+len<=w2n hp ->aligned 3 key ->
(exists h item,heap_ptr_at s h /\leaf_table_slot s base(record_offset spec)(table_address item) /\truncate_row s h item /\table_bytes item=20) ->
heap_ptr_at s hp ->table_resident_key_at s base(record_offset spec)20 key.
Proof.
intros Group Members Bind Member Own Lo Hi End Al (h & r & H & Slot & R & Bytes) Ptr.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s base specs items spec Bind Member)as(pre & actual & post & Ord & (Field & _)).
assert(I:List.In actual members)by(apply Members;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Apart).
assert(Eq:r=actual)by(apply(reusable_address_unique s hp hp r actual(proj1 R)Ready);pose proof(proj2 Slot)as A;pose proof(proj2 Field)as B;rewrite A in B;now injection B).
subst actual;apply(allocated_read_key_at s base (record_offset spec)20 key hp r Ptr Slot R Bytes Al ltac:(lia) ltac:(lia)).
intros q sz c n [-> ->] Seg;specialize(Apart b len c n Own Seg);unfold segment_apart in *;lia.
Qed.
End Qz2298.

Module Qz2299.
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
Import Qz2298 Qz203d Qzf0d Qz129a Qz8c5 Qz6a5 Qz6aa Qz203e Qz2297 Qzc0c.
Open Scope N_scope.

(* The sender read can grow either index. Use the current arrays and the
   reservation, without imposing any order on the arrays relative to ca. *)
Theorem address_queries {F}(s:state 64 F)bs tx msg fence first ca:
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns ca 24) ->
aligned 3 ca ->read_indexes s bs tx ->
table_resident_key_at s tx 8 20 ca /\table_resident_key_at s bs 72 20 ca.
Proof.
intros(owns & (hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Group & _ & Bounds) & Own) Al (Acc & Block).
destruct(Bounds ca 24 Own)as(_ & _ & End).
split.
- refine(resident_key_in_owned_region s hp _ _ tx_rows fresh tx (Build_record_table 8 20 24 32)ca ca 24 Group _ T
(or_introl eq_refl) Own (N.le_refl _) (N.le_refl _) End Al Acc Ptr).
intros r I;apply in_or_app;left;apply in_or_app;auto.
- refine(resident_key_in_owned_region s hp _ _ _ old bs account_index_table ca ca 24 Group _ B _
Own (N.le_refl _) (N.le_refl _) End Al Block Ptr).
+ intros r I;apply in_or_app;left;apply in_or_app;auto.
+ apply in_or_app;right;now left.
Qed.
End Qz2299.

Module Qz229a.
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
Import Qz21bc Qz2299 Qz182f Qzd4 Qz1386 Qz1ebf Qz19a8 Qz129a Qzed2 Qz1379 Qz203d Qze97 Qzf0d Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5.
Open Scope N_scope.



(* The contract address is allocated after the message. It need not
   precede the current arrays of a table that has since grown. *)
Definition created_key {F}(x:state 64 F)bs tx msg fence first ca:Prop:=
aligned 3 ca /\w2n msg+176<=w2n ca /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24.

Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>created_key z bs tx msg fence first ca).

Lemma created_key_allocated pl rows n bo arr log builder:
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x ca ->aligned 3 ca ->
(exists owns,runtime_tables_owning y bs tx msg fence first owns /\owns ca 24) ->
Key y.
Proof.
intros(hp & _ & _ & _ & Hp & _ & _ & _ & _ & _ & Mf & Fh & _) Ptr Al R.
pose proof(heap_fold x ca hp Ptr Hp)as Eq;subst hp;split;[exact Al|split;[lia|exact R]].
Qed.

Lemma created_key_regions:preserves_regions x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass (Al & Low & owns & R & Own);destruct(Pass owns R)as(more & T & Grow).
split;[exact Al|split;[exact Low|exists more;exact(conj T(Grow ca 24 Own))]].
Qed.

Lemma created_key_keep:preserves_reservations x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass (Al & Low & owns & R & Own);split;[exact Al|split;[exact Low|exists owns;auto]].
Qed.

Lemma created_key_in_heap:Key x ->~separated_block_account_key bs ca.
Proof.
intros(_ & Low & owns & (hp & _ & _ & _ & _ & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & Own).
destruct(Bounds ca 24 Own)as(_ & _ & End);intros [A|[A _]];lia.
Qed.

Lemma created_key_reads:Key x ->read_indexes x bs tx ->
table_resident_key_at x tx 8 20 ca /\table_resident_key_at x bs 72 20 ca.
Proof. intros(Al & _ & R) Ix;exact(address_queries x bs tx msg fence first ca R Al Ix). Qed.

(* Includes the account, storage directory and created-account rows. *)
Lemma created_key_row spec hp row:
Key x ->List.In spec tx_rows ->record_key_size spec=20 ->
gas_cell x tx(record_offset spec)=panSem.Word(table_address row) ->
heap_ptr_at x hp ->reusable_instance_ready x hp row ->resident_read_key hp row ca.
Proof.
intros(Al & _ & owns & (top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _ & Group & _ & Bounds) & Own)
Member Size Slot H Ready.
pose proof(heap_fold x hp top H Ptr)as Eq;subst top.
destruct(row_binding_member x tx tx_rows fresh spec T Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R & Apart).
assert(Eq:row=actual)by(apply(reusable_address_unique x hp hp row actual Ready R);
pose proof(proj2 Field)as B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_ & _ & End).
refine(allocated_region_supplies_resident_query hp row ca 3 Al ltac:(lia) End _).
intros b len c n [-> ->] Seg;exact(Apart ca 24 c n Own Seg).
Qed.
End Keys.
End Qz229a.

Module Qz229b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd65 Qz1c6 Qz210c Qz228d Qz210e Qz228f Qz2109 Qz2110 Qz2290 Qz2121 Qz2120 Qz211c Qz210a Qzd54 Qz8b7 Qzd4 Qz17c Qz1 Qz156e Qz1669 Qz184e Qzde Qz6ad Qzd52 Qz18 Qze93 Qz64 Qzed2 Qze97 Qz5 Qzc08 Qz146c Qz1465 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz4f.
Import Qz229a Qz1470.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Import panProps.
Import Parameters.
Lemma created_outer_query {F}(s:state 64 F)bs tx msg fence first hp outer target:
created_key s bs tx msg fence first target ->gas_cell s tx 32=Word(table_address outer) ->
heap_ptr_at s hp ->truncate_row s hp outer ->storage_query_at s hp outer target.
Proof.
intros Key Slot H Row;right.
exact(created_key_row s bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
Key ltac:(cbn[tx_rows List.In];tauto) eq_refl Slot H (proj1 Row)).
Qed.

Theorem created_stack_word {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n log+journal_bytes<=w2n tx ->created_key s bs tx msg fence first target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
four_word_value s ->frame_record ev ->startup_stack s ev rec ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec /\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M (prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice) After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+journal_bytes<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro
(created_outer_query s bs tx msg fence first hp outer target Low (proj2 Slot) H Ro)
Table Addr Group Diff Bounds Log Sel)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Checked;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
split.
2:{ intros watch High.
rewrite <-(storage_miss_word s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(value_word u t h log src kb ret (mapped_preserved _ _ _ _ Sel M) PtrU (proj2 Grow) Ready ltac:(rewrite New;lia) ltac:(lia)
_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(value_stack u t h log src kb ret ev rec (mapped_preserved _ _ _ _ Sel M) PtrU (proj2 Grow) Ready ltac:(rewrite New;lia) ltac:(lia) Fr
(storage_miss_stack s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel) _
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(value_word u t hp log r kb ret M H Fit (truncate_row_frame s u hp r eq_refl Tr) Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(value_stack u t hp log r kb ret ev rec M H Fit (truncate_row_frame s u hp r eq_refl Tr) Far Room Fr (startup_stack_frame_eq s u ev rec eq_refl Stack) _ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qz229b.

Module Qz229c.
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
Import Qzd65 Qz21de Qz2113 Qz211b Qz2290 Qz2121 Qz2120 Qz211c Qz2f2 Qzd4 Qz1 Qz156e Qz1669 Qz1665 Qz184e Qz4a Qzd52 Qz1521 Qz18 Qzed2 Qz12cb Qze97 Qz5 Qz670 Qzc08 Qz146c Qz185a Qz6a5 Qz159 Qzd60 Qz129d Qz8c5 Qzeed Qz4f.
Import Qz229a Qz229b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem selected_records {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
heap_in_range t /\call_records s t tx msg.
Proof.
intros M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _ & G & ND & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:forall stop,heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
(forall q b len a,List.In q active ->table_address q<>table_address outer ->
instance_segments q b len ->contained_word b len a ->memory t a=memory s a) ->
heap_in_range t /\call_records s t tx msg).
{ intros stop Pt Align Grow Keep Peer.
split;[exists stop;refine(conj Pt(conj _(conj(proj2 Grow)Align)));lia|].
split.
- unfold gas_cell;apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Pass:forall spec,call_mark spec ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Kind(h & r & Ph & ReadSlot & Tr).
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
exists stop,r;split;[exact Pt|split].
+ assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;rewrite(Keep tx 72);[exact ReadSlot|left;right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(truncate_row_raise_bound t hp stop r);[|lia].
refine(truncate_row_segments s t hp r Tr D B _).
intros b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q active)by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite ReadSlot in Read;injection Read as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr) (proj1(proj1 G q I)) Same)as IdR;subst r.
refine(Peer q b len a I _ Seg Cell).
unfold active in ND;rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
exact(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))spec (Build_record_table 32 20 24 8) _ _
Member ltac:(cbn[tx_rows List.In];tauto) ltac:(destruct Kind as[->| ->];cbn;discriminate) (proj1 Binding) Slot). }
intros(A & C);exact(conj(Pass _ (or_introl eq_refl) A)(Pass _ (or_intror eq_refl) C)). }
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell s tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique s hp hp outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+ destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro (created_outer_query s bs tx msg fence first hp outer target Created (proj2 Slot) H Ro)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
+ destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro (storage_early_query s tx hp log kb outer registry target Live Early)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
+ destruct(scratch_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro High ltac:(lia) Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & Aln & Grow & Id & _ & _ & Gt & Keep & Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End Qz229c.

Module Qz229d.
Import Qz8e9 Qz927.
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
Import Qz221a Qz21de Qz2128 Qz1f11 Qz182c Qz184b Qz229c Qz2289 Qz211c Qz1c32 Qz210a Qz8b7 Qz2f2 Qz3 Qz1 Qz44f Qz184e Qz319 Qzd52 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qz129a Qz54 Qzf13 Qze3 Qz1293 Qze97 Qzf0d Qz12ad Qz5 Qzc08 Qz1e Qz146c Qz6a5 Qz129f Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem sstore_selection_records input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\call_records s en tx msg /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qze3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qze3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:call_records s after tx msg).
{ refine(call_records_trans s account after tx msg (call_records_frame s account tx msg Entry) _).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Path)as Visit.
refine(proj2(records_optional bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first body s M _
account after target v At (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read)).
intros x y rv AtW Rm Wit.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(returning_witness_block_heap_effect input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) ltac:(lia) Nib Before Wit)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(records_heap_words bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt s0 k x y lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first nib rv
D Where U P ltac:(lia) Rm ltac:(lia) Nib Before Wit) H Dom Be Keep). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(call_records_trans s after x tx msg Save (call_records_frame after x tx msg E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem located_storage_keys {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->read_indexes s bs tx ->w2n addr+27<=w2n bs+80 ->
account_key_phase true s tx addr /\account_block_key s bs addr.
Proof.
intros R Floor Ix Early.
pose proof Ix as((hp & r & H & Slot & Row & Size) & (top & q & P & Cell & Tr & Width)).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & Order & _).
split;[right|exact(located_index_key s bs pl rows n bo arr tx log builder msg fence first addr R (proj2 Ix) (or_introl Early))].
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor (Build_record_table 8 20 24 32)(table_address r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold heap_read_key,first_read_key,relative_table_key;left;rewrite Size;lia.
Qed.

Theorem set_storage_records input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->(w2n target+27<=w2n bs+80 \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
w2n tx+72<=w2n address ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records y z tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Older Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|High].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)High)|exact(conj(proj2 Iy)High)]. }
destruct Keys as(Phase & Block).
destruct(sstore_selection_records input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(selected_records en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia) After A K T ltac:(right;destruct Position;[left;lia|now right]) Update)as(Hf & Post).
split;[apply(same_heap_range fin z);[now rewrite(f_equal (@globals 64 _) Frame:globals z=globals fin)|exact Hf]|].
exact(call_records_trans y en z tx msg Save (call_records_trans en fin z tx msg Post (call_records_frame fin z tx msg Frame))).
Qed.
End Qz229d.

Module Qz229e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz76 Qz3 Qz1 Qz12c7 Qz334 Qz18 Qz67 Qz12c5 Qz5 Qz4d Qz8f Qzf5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import Qz1bf9 Qz2142 Qz2144 Qz81.
Import ListNotations.

Definition write_helpers:=storage_helpers++List.map strlit ["st_be32";"st_be64";"htab_has";"jset";"htab_new";"get_pre_state_account_optional";"get_account_optional"]++sstore_writers.
Definition write_calls:=Eval vm_compute in fold_left add_arena_routine write_helpers storage_seed.
Lemma write_checked:forallb write_calls sstore_writers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem write_scratch {F}(x z:state 64 F) sp f args body ls rt v:
mapped x ->List.In f sstore_writers ->scratch_value sp(globals x) ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->scratch_value sp(globals z).
Proof.
intros M I0 Ptr (vs & _ & Lk & _) Run.
rewrite(proj1 M)in Lk.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) write_helpers storage_seed (storage_seed_env sp))as Env.
exact(Env f (proj1(forallb_forall _ _)write_checked f I0) vs body ls rt Lk (dec_clock x) z v M Ptr Run).
Qed.
End Qz229e.

Module Qz229f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz2142 Qz2144 Qz2162 Qz2273 Qz2163 Qz105f Qz3 Qzde Qz50 Qz2c8 Qz473 Qz477 Qz1715 Qz18 Qz186f Qz2ac Qz123e Qze93 Qz31e Qz81 Qz54 Qz55 Qz1483 Qz5 Qz1010.
Import Qz2143 Qz229e Qz12c5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_leaf_word {F}(h x z:state 64 F) ev q r watch:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
sstore_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->sstore_word ev watch ->memory z watch=memory x watch.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz55.read_only Qz54.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
apply Away;destruct In as[<-|[]];cbn;auto 8.
Qed.

Theorem sstore_word_flow {F}(h t:state 64 F) ev rec r lower watch sp:
scratch_value sp(globals h) ->
mapped h ->frame_record ev ->sstore_word ev watch ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->scratch_value sp(globals x) ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec /\memory z watch=memory x watch) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec /\memory t watch=memory h watch.
Proof.
intros Ptr M Fr Away Write Init Run Good Time.
set(P:=fun x:state 64 F=>scratch_value sp(globals x) /\startup_stack x ev rec /\memory x watch=memory h watch).
enough(P t)by exact(proj2 H).
refine(mapped_lexical_check opcode h P sstore_leaf sstore_calls M _ _ _ sstore_checked r t (conj Ptr(conj Init eq_refl)) Run _).
- intros x y Mx Eq D B (Sx & St & Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(startup_stack_data x y ev rec Eq St)|now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L (Sx & Px & Old) Body Flow.
split;[rewrite(proj1(sstore_leaf_heap h x z ev q o (proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(sstore_leaf_stack h x z ev rec q o (proj1 M)(proj1 Px)Fr Check L Body Flow Px)|rewrite <-Old].
exact(sstore_leaf_word h x z ev q o watch (proj1 M)(proj1 Px)Fr Check L Body Flow Away).
- intros site f args Check Here x body ls rt o z L (Sx & Px & Old) En Body Flow.
unfold P;rewrite <-Old.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(startup_stack_data x z ev rec Eq Px)|now rewrite(f_equal fst Eq:memory z=memory x)].
+ split;[rewrite(proj1(sstore_frame_call x z ev f args body ls rt o Mx Fr (proj1 Px) Gas En Body Flow));exact Sx|].
split;[|exact(sstore_frame_word x z ev f args body ls rt o Mx Fr (proj1 Px) Gas En Body Flow watch Away)].
exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(write_scratch x z sp f args body ls rt v Mx W Sx En Body)|].
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz229f.

Module Qz22a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2162 Qz2273 Qz2164 Qz229f Qz1c24 Qzd4 Qz3 Qz1531 Qz4a Qzde Qz11ff Qz473 Qz18 Qz9d Qze93 Qz31e Qz81 Qz5 Qz1010 Qz8f2 Qz6ac.
Import Qz12c5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).


Theorem sstore_word_tables {F}(h t:state 64 F) ev rec r lower kb bs watch sp:
scratch_value sp(globals h) ->
sstore_word ev watch ->scratchStart<=w2n watch ->
mapped h ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->scratch_value sp(globals x) ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec /\memory z watch=memory x watch) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec /\memory t watch=memory h watch.
Proof.
intros Ptr Away High M Fr Key Fit Room Sk Write Init Run Good Time.
refine(sstore_word_flow h t ev rec r lower watch sp Ptr M Fr Away _ Init Run Good Time).
intros site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(block_key_address bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) \/ startup_stack z ev rec /\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C (Sk site x L) NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(sstore_stack_cells_keep x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold gas_cell;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qz22a0.

Module Qz22a1.
Import Qz1ef8.
Import Qz8e9 Qz927.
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
Import Qz2141 Qz1c13 Qz21de Qz1f12 Qz1f38 Qz227c Qz227b Qz1cfe Qz1f11 Qz182c Qz184b Qz1f15 Qz1f31 Qz2287 Qz2289 Qz212f Qz2144 Qz2130 Qz228a Qz2288 Qz2133 Qz1c32 Qz1f1e Qz1f3a Qz215f Qz8b7 Qzd4 Qz3 Qz3e4 Qz44f Qz184e Qzde Qzd52 Qz1b3d Qzf21 Qz18 Qzdf7 Qz185f Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz129a Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(w2n target+27<=w2n bs+80 \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
remaining_links h tx ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx /\call_records h x0 tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx /\call_records h u tx msg).

pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh(conj Ih(call_records_frame h h tx msg eq_refl)))) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix & Cx).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj(read_indexes_state_frame x y bs tx Eq Ix)(call_records_trans h x y tx msg Cx(call_records_frame x y tx msg Eq))))).
- intros x y Mx Op (Gx & Rx & Ix & Cx).
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy;split;[exact Gy|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
+ pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(call_records_trans h x y tx msg Cx (call_records_heap x y bs pl rows n bo arr tx log builder msg fence first hp
(RM x Gx)(RM y Gy) H Dm B _)).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix & Cx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->call_records h z tx msg ->Inv z)
by(intros ((A & B) & F) C;exact(conj A(conj B(conj(F Ix)C)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
refine(call_records_trans h x z tx msg Cx _).
pose proof(RM x Gx)as(cursor & _ & _ & _ & H & _ & Lim0 & _).
destruct Eff as[S|[W|W]].
+ apply(call_records_heap x z bs pl rows n bo arr tx log builder msg fence first cursor (RM x Gx)(RM z Gz) H Dom Byte).
intros ptr A B;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
+ apply(call_records_heap x z bs pl rows n bo arr tx log builder msg fence first cursor (RM x Gx)(RM z Gz) H Dom Byte).
intros;apply W;right;lia.
+ exact(key_buffer_records x z bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order) Gl Dom Byte W (RM x Gx)). }
+ apply Keep.
* destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(conj Post Iwarm).
* exact(proj1(proj2(sstore_before_records h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M
Links Ev Fr Kb K88 Kpl Order PL All Cache (proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh))))) x site args p ls rt v z At Here En Body).
+ apply Keep.
* exact(located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(sstore_original_records input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto)
(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh))) At Here En Body Bound).
+ destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A & B) & Iz & Cz).
exact(conj A(conj B(conj Iz Cz))).
Qed.
End Qz22a1.

Module Qz22a2.
Import Qz1ef8 Qze2e.
Import Qz8e9 Qz927.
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
Import Qz47f Qz2145 Qz1f0d Qz1c13 Qz21de Qz1f38 Qz228b Qz227b Qz228c Qz1bf4 Qz1f11 Qz20f7 Qz2109 Qz2278 Qz182c Qz184b Qz2291 Qz229d Qz1f31 Qz212c Qz212d Qz2273 Qz228a Qz2133 Qz215b Qz211c Qz2134 Qz1f21 Qz22a0 Qz22a1 Qz1c32 Qz1f1e Qz1c10 Qz1f3a Qz210a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz1 Qz138d Qz2ee Qz3c9 Qz1388 Qz138b Qz1531 Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz8b1 Qz1aac Qz11ff Qzd52 Qz138f Qz473 Qzf21 Qz18 Qz2c Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz10 Qze93 Qze1 Qz8c7 Qz81 Qz8b8 Qz11c8 Qz129a Qz54 Qz55 Qz165f Qze3 Qz138e Qz5 Qz1c5c Qz1010 Qz1e Qzc Qz8f2 Qz6ac Qze63 Qz1631 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Lemma sstore_route:exists n,dispatch_route(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP guest_table(strlit "op_sstore")=Some([], (function_body guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma located_word_call {F} main(start a out:state 64 F)ev rec watch:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec watch ->
(forall h y r,reached main start (function_body guestFn_op_sstore)h ->
state_frame h=state_frame a ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\memory y watch=memory h watch) ->
evaluate(frame_dispatch_call,a)=(None,out) ->active_child out ev /\memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=dispatch_entry a(n2w 85)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,state_frame y=state_frame x ->
startup_stack x ev rec /\memory x watch=memory a watch ->
startup_stack y ev rec /\memory y watch=memory a watch).
{ intros x y SF (St & Mem);split;[exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St)|].
now rewrite(f_equal (@memory 64 _) SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\memory z watch=memory a watch).
2:{ destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as((V & _) & Equal);exact(conj V Equal).
- destruct(Transfer z _ Run eq_refl)as((Ev & Cur & Empty & _) & Az).
pose proof(mapped_preserved _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] ltac:(vm_compute;reflexivity) Mz Empty Ev Cur Fe Gap Arg Act)as(Keys & Keep2).
split;[unfold active_child;rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Ev|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.

Theorem located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(w2n target+27<=w2n bs+80 \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->handler_outside ev rec watch ->
active_child t ev /\memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(located_word_call main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(ArgsKeys:forall x,state_frame x=state_frame s ->beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
read_indexes x bs tx ->account_key_phase true x tx target /\account_block_key x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(located_storage_keys x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx))) Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh (read_indexes_state_frame s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(located_current_word input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(sstore_write_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Position PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix & _).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\account_block_key c bs target).
{ pose proof(read_indexes_state_frame x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(located_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc))) Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(selected_stack_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right]) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update)as(St & Words).
split;[exact(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish) St)|].
rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qz22a2.

Module Qz22a3.
Import Qz1ef8.
Import Qz8e9 Qz927.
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
Import Qz2145 Qz1c13 Qz21de Qz1f38 Qz2210 Qz227b Qz1f11 Qz182c Qz184b Qz229d Qz1f31 Qz212c Qz2287 Qz2289 Qz212d Qz2144 Qz228a Qz2288 Qz2133 Qz215b Qz22a1 Qz1c32 Qz1f1e Qz1f3a Qz105f Qz8b7 Qz2f2 Qzd4 Qz3 Qz44f Qz184e Qzde Qz319 Qzd52 Qz473 Qzf21 Qz18 Qzdf7 Qz185f Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qz54 Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(w2n target+27<=w2n bs+80 \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
remaining_links h tx ->
G h ->R h items ->
read_indexes h bs tx ->w2n tx+72<=w2n address ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->heap_in_range t /\call_records h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Range:forall y,G y ->heap_in_range y).
{ intros y Gy;pose proof(RM y Gy)as(hp & _ & _ & _ & H & Al & Lim & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Lim.
exists hp;split;[exact H|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
pose proof(proj2(sstore_before_records h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M
Links Ev Fr Kb K88 Kpl Order PL All Cache (proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))as(Warm & Prefix).
refine(sstore_flow h t ev (fun u=>heap_in_range u /\call_records h u tx msg) r lower M Ev Fr _ _
(conj (Range h Gh)(call_records_frame h h tx msg eq_refl)) Run Good Time).
- intros x y Mx (Gl & Dom & Byte & W) (Hx & Cx).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Lim.
split;[apply(same_heap_range x y);[now rewrite Gl|exact Hx]|].
exact(call_records_trans h x y tx msg Cx(linked_low x y tx msg ltac:(lia) ltac:(lia) Hx Dom Byte
ltac:(now rewrite Gl) W)).
- intros site f args x p ls rt v z In At Here (Hx & Cx) En Body Bound.
cbn[sstore_writers List.map List.In]in In.
assert(Split:(f=strlit "u256_to_be32" \/ f=strlit "is_warm_storage_key") \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage")by (destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto 8).
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ destruct(Prefix x site f args p ls rt v z At Here Allowed En Body)as(Post & Gl).
split;[apply(same_heap_range x z);[now rewrite Gl|exact Hx]|exact Post].
+ split.
* destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(Range z(proj1 Post)).
* exact(Warm x site args p ls rt v z At Here En Body).
+ split.
* apply(Range z);exact(proj1(proj1(located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound))).
* exact(sstore_original_records input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto)
(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh))) At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A & B) & Iz & Cz).
exact(conj (Range z A) Cz).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(sstore_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as(Gx & R0 & Ix & _).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(storage_buffer_rows y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia) Ry)as Wy.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(read_indexes_state_frame x y bs tx eq_refl Ix)as Iy.
pose proof(set_storage_records input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr KeyArg Older Body Bound)as Post.
exact(conj(proj1 Post)(call_records_trans h x z tx msg Cx(call_records_trans x y z tx msg (call_records_frame x y tx msg eq_refl)(proj2 Post)))).
Qed.
End Qz22a3.

Module Qz22a4.
Import Qze2e.
Import Qz8e9 Qz927.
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
Import Qz1c5b Qz1f0d Qz21de Qz227b Qz1bf4 Qz20f7 Qz21c2 Qz182c Qz184b Qz2211 Qz22a3 Qz1c32 Qz1f39 Qz1f3a Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz1899 Qz138b Qz1529 Qz1527 Qz44f Qz1a9 Qzde Qz1aac Qzd52 Qz12bc Qz138f Qzf21 Qz18 Qz1c4f Qz2ac Qz5d5 Qze1 Qz8c7 Qz81 Qz8b8 Qz129a Qz55 Qze3 Qz138e Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem sstore_dispatch_records input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
target_location s ev msg bs ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->remaining_links s tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
call_records s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Loc)
as(cm & target & Ptr & Cell & Safe & Lookup).
pose proof(proj2(key_facts_of_lookup s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(sstore_linked_dispatch main sys s t ev rec tx msg (proj1(proj1 Live)) Path Fetch Ms Fr Gap
(executing_stack_floor s ev rec(proj1 Live)) ltac:(lia) ltac:(lia) _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:remaining_links h tx)by(exact(proj2(call_records_frame s h tx msg Eq)Marks)).
destruct(sstore_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(lreach_reached _ _ _ _ A)) Safe Ptr Cell
(account_block_key_frame_k s h bs target Eq Account) Ch Sep Position PW (cache_placed_eq s h ws bs Eq Placed) Location Hm
HereG
(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia) After Eq Rows)
(read_indexes_state_frame s h bs tx Eq (proj2(proj2 Ix))) Older Eval Good End)as(Range & Records).
exact(conj(call_records_trans s h y tx msg (call_records_frame s h tx msg Eq) Records) Range).
Qed.
End Qz22a4.

Module Qz22a5.
Import Qz8e9 Qz927.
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
Import Qz21de Qz22a2 Qz227b Qz1bf4 Qz21c2 Qz182c Qz22a4 Qz1f39 Qz1f3a Qz8b7 Qzd4 Qz3 Qz138d Qz3c9 Qz1899 Qz44f Qz1a9 Qz4a Qzde Qz8b1 Qzd52 Qz12bc Qzf21 Qz18 Qz5d5 Qz81 Qz5 Qz1e Qz8f2 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem sstore_message_records input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
target_location s ev msg bs ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->remaining_links s tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
call_records s t tx msg /\active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call.
split;[exact(sstore_dispatch_records input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call)|].
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Loc)
as(cm & target & Ptr & Cell & Safe & Lookup).
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->active_child t ev /\memory t x=memory s x).
2:{ destruct(Watch _ (or_introl eq_refl))as(A & W);exact(conj A(conj W(fun x H=>proj2(Watch x (or_intror H))))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Lo.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache x D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL GapK After O BA LowF Marks
(proj2(proj2 Ix)) Fr Gap Live R K Safe Ptr Cell Position Work PW Placed Location Prefix Sep Rows Gs Fetch Call _ ltac:(lia) ltac:(lia) Hd).
intros i I;apply Ne;cbn in I;lia.
Qed.
End Qz22a5.

Module Qz22a6.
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
Import Qz1f08 Qz1bf4 Qz20c7 Qz1eea Qz2235 Qz20c8 Qz1ee9 Qz1d25 Qz1d26 Qz1d24 Qz3 Qz17c Qz138d Qz2ee Qz3c9 Qz1899 Qz138b Qz1529 Qz1527 Qz1a9 Qzde Qz152c Qz1aac Qz138f Qz473 Qz1582 Qz1aff Qzf21 Qz18 Qz2c Qz2ac Qz5d5 Qz10 Qze1 Qz8c7 Qz81 Qz8b8 Qz54 Qze3 Qz138e Qz5 Qz1e Qzc Qz1895 Qz1595 Qze63.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Theorem initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
kept_class ev rec watch ->w2n rec<=w2n watch ->handler_outside ev rec watch ->
cellP s ev rec watch(memory s watch) ->memory t watch=memory s watch.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Class High Hand Initial.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & _ & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "op_sload")=Some([],(function_body guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body main sys s t _ _ _ sload_route Fn Path Fetch Ms Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 84)))).
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(get_from_cache_head start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Ms Ready (proj1(proj1(proj1 Live))) Fr Key ltac:(change sourceBase with 2701131776 in Low;lia) Hi (proj2(All _ _ Path)) Order Head)as Entry.
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
set(en:=dispatch_entry s(n2w 84)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec watch(memory s watch)).
{ intros z r Eval Good.
refine(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec watch(memory s watch))r sload_route
(nullary_lookup _ _ Fn)eq_refl Ms (fun x y=>cellP_data x y ev rec watch(memory s watch)) _ Eval Good).
intros u o B0 Flow.
refine(sload_body_cell h u bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o watch
Ms Ready (proj1(proj1(proj1 Live))) Fr Gap Key ltac:(change sourceBase with 2701131776 in Low;lia) Hi
_ Order Frames Live B0 Flow Class High Initial).
intros p u0 At;exact(proj2(All p u0(reached_trans _ _ _ _ _ _ Body At))). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t(n2w(84))kk(proj1 Ms)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Act)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 watch Hand);exact Az.
Qed.
End Qz22a6.

Module Qz22a7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c09 Qz20c8 Qz1f39 Qz8b7 Qzd4 Qz138d Qz1321 Qz54 Qz5 Qz670.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.




Lemma layout_head_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.
Proof.
intros Key (ws & item & L & Work & _ & Placed & Loc & Prefix & Gap & _) k H.
change(FLOOKUP(globals s)evm_key_name=Some(ValWord k))in H.
rewrite Key in H;injection H as <-.
exists ws,item;split;[exact Work|split;[|]].
2: { destruct Prefix as(Live & Clear & Buf & hp & old & fresh & warm & Lay & Sep).
split;[exact(live_cache_same s (state_frame s) ws item Live eq_refl eq_refl eq_refl)|].
split;[exact Clear|split;[exact Buf|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Lay as(P & Al & Lim & _).
exact(runtime_lookup_layout_frame s (state_frame s) bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay
P Al (conj(N.le_refl _)Lim) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)). }
intros b len [(-> & ->)|Seg].
- destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Ptr & Bound & _).
destruct Prefix as((_ & _ & _ & _ & _ & _ & (_ & Slot) & _ & Span & _) & _).
unfold gas_cell in Slot;rewrite Slot in Ptr;injection Ptr as <-;left;lia.
- pose proof(Gap bs 80 b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in *;tauto.
Qed.
End Qz22a7.

Module Qz22a8.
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
Import Qz21de Qz2210 Qz2f2 Qz3 Qz1 Qz2ee Qz1a9 Qzde Qz319 Qz473 Qz18 Qz2c Qz10 Qze93 Qz81 Qz54 Qz55 Qz1576 Qz165f Qz5 Qz1c5c Qzc.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma linked_dispatch {F} main(start a out:state 64 F)ev rec op tx msg:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
let Q:=fun y=>call_records a y tx msg /\heap_in_range y /\startup_stack y ev rec in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
Q y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->call_records a out tx msg.
Proof.
intros Byte Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (I & R & St).
split;[exact(call_records_trans a x y tx msg I(call_records_frame x y tx msg SF))|].
split;[apply(same_heap_range x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj1(Pcl z (set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz & Range & Ez & Cz & Bz & Sz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(call_records_trans a z out tx msg Qz _).
refine(call_records_trans z u out tx msg _ (call_records_frame u out tx msg End)).
refine(linked_low z u tx msg Tx Msg Range D B _ _).
+ apply Keys;cbn;tauto.
+ intros loc Hi;apply Words;lia.
Qed.
End Qz22a8.

Module Qz22a9.
Import Qz1218 Qz1453.
Import Qz2284 Qz1383.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0d Qz1c13 Qz21de Qz1cfe Qz1c14 Qz1d0d Qz1c15 Qz2285 Qz1c24 Qz2286 Qz8b7 Qz3 Qz2b5 Qzf18 Qz1531 Qz1387 Qz4a Qzde Qz11ff Qz1454 Qzf21 Qz18 Qzdf7 Qz1765 Qz9d Qz185f Qz1c4f Qz2ac Qz18e Qz31e Qz81 Qz54 Qz5 Qzc08 Qz1010 Qz8f2 Qz6ac Qz129f Qz4f.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)).
Hypothesis Order:storage_key_order bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.

Local Abbreviation Cx:=(fun x:state 64 F=>cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma sload_before_records_call (x y:state 64 F)site f args body ls rt v:
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
Qz81.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Cx x ->message_warm_order x msg ->transaction_fields_after_record x tx ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\
call_records x y tx msg /\message_warm_order y msg /\transaction_fields_after_record y tx /\
(forall addr,account_block_key x bs addr ->account_block_key y bs addr) /\Cx y.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Fields.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev c y _ C Run)Ex)|].
destruct(storage_warm_records c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L Order
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Warm Fields Run)
as(Keep & Wy & Fy & Key & Cy).
exact(conj(call_records_trans x c y tx msg (call_records_frame x c tx msg eq_refl) Keep)
(conj Wy(conj Fy(conj(fun addr K=>Key addr(account_block_key_frame_k x c bs addr eq_refl K))Cy)))). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n heap_limit ->memory y u=memory x u) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(binding_heap x ev (strlit "stack_pop") args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1387.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W);split;[now rewrite Gl|].
exact(storage_buffer_records x y bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cache Warm Fields Gl D B W).
Qed.

Theorem sload_early_records (x:state 64 F)site fn args:
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
Cx h ->message_warm_order h msg ->transaction_fields_after_record h tx ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site fn args ->(before_storage_calls fn=true \/fn=strlit "get_storage") ->
call_records h x tx msg /\message_warm_order x msg /\transaction_fields_after_record x tx /\Cx x /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr).
Proof.
intros All Ch Wh Fh At Here AllowedSite.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\call_records h u tx msg /\
message_warm_order u msg /\transaction_fields_after_record u tx /\Cx u /\
forall addr,account_block_key h bs addr ->account_block_key u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (E & R & W & Fld & Cu & K).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(call_records_trans h u z tx msg R(call_records_frame u z tx msg Eq))|].
split;[change(message_warm_order(state_frame z)msg);rewrite Eq;exact W|].
split;[change(transaction_fields_after_record(state_frame z)tx);rewrite Eq;exact Fld|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(account_block_key_frame_k u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(call_records_frame h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
assert(Calls:lexical_frame_calls (function_body guestFn_op_sload) h P before_storage_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Ru & Wu & Fu & Cu & K).
destruct(sload_before_records_call u z q f argv bdy ls rt v Visit Call Allowed En Run E (All q u Visit) Cu Wu Fu)
as(Ez & Rz & Wz & Fz & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
exact(conj Ez(conj(call_records_trans h u z tx msg Ru Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))). }
assert(End:P(state_frame x)).
{ destruct AllowedSite as[AllowedSite| ->].
2:{ exact(proj1(sload_before_get h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Calls At Here)). }
set(cut:=fun p=>forallb(fun q=>negb(is_call_to fn q))(subs p)).
assert(Test:contextual_prefix_check (fun _=>false) cut before_storage_calls (function_body guestFn_op_sload)=true).
{ unfold cut;apply existsb_exists in AllowedSite as(g & In & E);apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
destruct(lexical_cut_sites (function_body guestFn_op_sload) h P (proj1 M)
cut before_storage_calls Calls Test (Move h (state_frame h) eq_refl Initial) site x At)
as[End|(p & y & Hit & Tail)];[exact End|exfalso;exact(ncall_reach _ _ _ _ _ _ Hit Tail Here)]. }
destruct(Move (state_frame x) x eq_refl End)as(_ & Rx & Wx & Fx & Cache & Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cache Kx)))).
Qed.
End Prelude.
End Qz22a9.

Module Qz22aa.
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
Import panLang.
Import Qze6b Qz4f5 Qz1f0d Qz1c13 Qz21de Qz2210 Qz2281 Qz227b Qz21dd Qz1bf8 Qz1bf4 Qz1c48 Qz1d0d Qz22a9 Qz1c28 Qz1f1d Qz2285 Qz1c24 Qz1f3a Qz105f Qz2f2 Qzd4 Qz3 Qz450 Qz44f Qzde Qz319 Qz455 Qz473 Qz1454 Qzf21 Qz18 Qz186f Qzdf7 Qz1765 Qz1aee Qze89 Qz185f Qz1c4f Qz2ac Qz5d5 Qz123e Qze93 Qz31e Qz81 Qz11c8 Qz55 Qze3 Qz5 Qzc08 Qz1010 Qz1e Qz1577 Qz8f2 Qz6ac Qz129f Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem sload_records input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Qzc08.apart_from(fun base len=>(base=tx /\len=72) \/(base=msg /\len=176))cache ->
message_warm_order h msg ->transaction_fields_after_record h tx ->remaining_links h tx ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
call_records h t tx msg /\heap_in_range t /\startup_stack t ev rec.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache Sep Warm Fields Marks Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
pose proof(proj1 Links)as(hp & _ & _ & _ & HeadHp & Al & Lim & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Lim.
assert(Range:heap_in_range h).
{ exists hp;split;[exact HeadHp|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
set(Q:=fun y=>call_records h y tx msg /\heap_in_range y).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Keep & Hp).
split;[refine(call_records_trans h x y tx msg Keep _)|apply(same_heap_range x y);[now rewrite(f_equal snd Eq:globals y=globals x)|exact Hp]].
split;[unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x)|exact(mark_links_data x y tx Eq Dom Byte)]. }
assert(Post:Q t);[|exact(conj(proj1 Post)(conj(proj2 Post)(proj1(proj1 Bank))))].
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj(call_records_frame h h tx msg eq_refl)Range) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (Pre & Hx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Early:before_storage_calls f=true \/f=strlit "get_storage" ->
call_records h x tx msg /\message_warm_order x msg /\transaction_fields_after_record x tx /\
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr)).
{ exact(sload_early_records h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _)) Order PL x site f args
(fun q u L=>All q u(lreach_reached _ _ _ _ L)) Cache Warm Fields Visit Here). }
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Enter))as Root.
pose proof(Qz450.declaration_base _ _ _ D)as Base.
assert(PostHeap:heap_post 0 body(set_locals ls(dec_clock x))).
{ destruct(heap_call_class _ _ _ _ _ _ _ Here En (proj1 Mx))as[SafeBody|Writer].
- exact(heap_run_post Qz1e.entry_call start 0 (proj1 Map) Base(source_release_marks start Map Base)
(body,set_locals ls(dec_clock x))Root SafeBody).
- exact(reached_writer_post Qz1e.entry_call start 0 (proj1 Map) Base(source_release_marks start Map Base)
_ _ _ _ (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit At)) Writer). }
refine(PostHeap _ _ Body _ (N.le_0_l _) Hx).
destruct o as[[]|];exact Logic.I || contradiction. }
refine(call_records_trans h x z tx msg Pre _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
exact(linked_low x z tx msg ltac:(lia) ltac:(lia) Hx Dom Byte (Keys (strlit "heap_ptr") ltac:(cbn;tauto)) LowW).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
split;[unfold gas_cell;now rewrite(f_equal fst Eq:memory z=memory x)|exact(mark_links_data x z tx Eq Dom Byte)].
- apply bool_decide_spec in Ch;subst f.
destruct(Early(or_introl eq_refl))as(_ & Wx & Fx & Cx & _).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb ltac:(lia) Visit Here En Body Flow)as(Gl & Words).
exact(proj1(storage_buffer_records x z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 ltac:(lia)
Order Cx Wx Fx Gl Dom Byte (or_intror(or_introl Words)))).
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ destruct(Early(or_intror eq_refl))as(_ & Wx & Fx & Cx & Keys).
pose proof(proj2(sload_before_get h x (fun _=>True) site args (proj1 M) Logic.I
ltac:(unfold Qz1454.lexical_frame_calls;intros;exact Logic.I) Visit Here))as Shape;subst site.
pose proof(sload_located_target h x ev cm target kb M Fr Ev Kb ltac:(lia) Safe Ptr Cell Visit)as T.
destruct(sload_address_entry x target args body ls rt (proj1 Mx) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
refine(call_records_trans x c z tx msg (call_records_frame x c tx msg eq_refl) _).
exact(linked_read_body input ctxt s0 k sys c z bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v
D Sys (reached_trans _ _ _ _ _ _ Hit Enter) U P Sponge PL Nib Work
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep Addr
(account_block_key_frame_k x c bs target eq_refl (Keys target Key)) (All _ _ At) Order Fx
(mark_links_data x c tx eq_refl eq_refl eq_refl (proj2 Pre Marks)) Body ltac:(lia)).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Early(or_introl Allowed))as(_ & Wx & Fx & Cx & _).
exact(proj1(proj2(sload_before_records_call h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _)) Order PL x z site f args body ls rt v
Visit Here Allowed En Body (proj1 Current) (All _ _ At) Cx Wx Fx))).
Qed.
End Qz22aa.

Module Qz22ab.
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
Import Qz1c5b Qz1f08 Qz1f0d Qz21de Qz22a8 Qz227b Qz1bf4 Qz21c2 Qz1eea Qz20c8 Qz22a7 Qz22aa Qz1f39 Qz1f3a Qz1ee9 Qz1d25 Qz1d26 Qz1d24 Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz1899 Qz138b Qz1529 Qz1527 Qz44f Qz1a9 Qzde Qz1aac Qz12bc Qz138f Qzf21 Qz18 Qz1765 Qz1c4f Qz2ac Qz5d5 Qze1 Qz8c7 Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz138e Qz5 Qz1e Qz8f2 Qz6ac Qz129f Qz1631.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem sload_dispatch_records input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
target_location s ev msg bs ->transaction_fields_after_record s tx ->message_warm_order s msg ->remaining_links s tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
call_records s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
destruct Layout as(ws & cache & items & Work & _ & _ & _ & Prefix & Sep & _).
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Loc)
as(cm & target & Ptr & Cell & Safe & Lookup).
pose proof(proj2(key_facts_of_lookup s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(linked_dispatch main sys s t ev rec 84 tx msg ltac:(cbn;auto 9) Path Fetch Ms Fr Gap
(executing_stack_floor s ev rec(proj1 Live)) ltac:(lia) ltac:(lia) _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sload)h)in Body.
change(evaluate(function_body guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(get_from_cache_head start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 ltac:(lia) (Sk _ _ (reached_root _ _)) Order
ltac:(rewrite Eq;exact Head))as Entry.
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(Hw:message_warm_order h msg)by(change(message_warm_order(state_frame h)msg);rewrite Eq;exact Warm).
assert(Hf:transaction_fields_after_record h tx)by(change(transaction_fields_after_record(state_frame h)tx);rewrite Eq;exact Fields).
assert(Hm:remaining_links h tx)by(exact(proj2(call_records_frame s h tx msg Eq)Marks)).
destruct(sload_records input ctxt s0 k lower sys h y bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL Sk Safe Ptr Cell
(account_block_key_frame_k s h bs target Eq Account) Ch
ltac:(intros base len c count [A|A] Seg;apply(Sep base len c count);tauto) Hw Hf Hm Gap Stack Frames Eval Good End)
as(Records & Range & Startup).
exact(conj(call_records_trans s h y tx msg (call_records_frame s h tx msg Eq) Records)(conj Range Startup)).
Qed.
End Qz22ab.

Module Qz22ac.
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
Import Qz21de Qz1bf4 Qz21c2 Qz20c8 Qz22a6 Qz22a7 Qz22ab Qz1f39 Qz1f3a Qz8b7 Qzd4 Qz3 Qz138d Qz3c9 Qz1899 Qz44f Qz1a9 Qz4a Qzde Qz8b1 Qz12bc Qz1aff Qzf21 Qz18 Qz1765 Qz5d5 Qz81 Qz5 Qz1e Qz1895 Qz129f Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem sload_message_records input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
target_location s ev msg bs ->transaction_fields_after_record s tx ->message_warm_order s msg ->remaining_links s tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
call_records s t tx msg /\active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
split;[exact(sload_dispatch_records input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb
D M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call)|].
pose proof(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call)as((StackT & _) & _).
split;[exact(proj1(proj1 StackT))|].
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->memory t x=memory s x).
2:{ exact(conj(Watch _ (or_introl eq_refl))(fun x H=>Watch x (or_intror H))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Lo.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End Qz22ac.

Module Qz22ad.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz4f5 Qz1cfc Qz1cff Qz1f03 Qz1cfe Qz8b7 Qz1 Qz127b Qz473 Qz1b27 Qz18 Qz2ac Qz185 Qz1011 Qz81 Qz54 Qz55 Qz5 Qz12c1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Lemma bal_reader_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(reader_heap s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:operand_cells s z ev).
{ refine(reader_invocation body start (fun u=>operand_cells s u ev) f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]]].
2:{ destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
apply(buffer_data_transfer s t ev);rewrite(f_equal (@memory_globals _)Ft:memory_globals t=memory_globals z).
unfold memory_globals;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key f es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma operand_cells_chain {F}(s t u:state 64 F)ev:
operand_cells s t ev ->operand_cells t u ev ->operand_cells s u ev.
Proof. intros A B x H;exact(eq_trans(B x H)(A x H)). Qed.

Theorem copy_binding_cells {F}(h t:state 64 F) q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
mapped h ->placed_frame_buffer h ev ->bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells h t ev /\operand_heap h t) /\placed_frame_buffer t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(operand_cells h u ev /\operand_heap h u) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=> bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells h t ev /\operand_heap h t) /\placed_frame_buffer t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(operand_cells h u ev /\operand_heap h u) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
change (Post t).
assert(Back:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Frame [(Fin & (K & H) & Bt)|(u & last & c & A & M & Buf & I & K & D & C & E & Eq)].
- left;split;[exact(bal_inv_frame h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(placed_frame_buffer(state_frame y)ev);rewrite Frame;exact Bt].
split;[|exact(operand_heap_frame h x y Frame H)].
intros i Off;rewrite(f_equal (@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:operand_heap h h)by(repeat split;intros;reflexivity).
assert(G0:operand_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root (copy_bindings q) h)as S0.
unfold copy_bindings in S0,Run.
destruct(bal_pop_step_cells _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & H) & Bt)|(u1 & l1 & v1 & S1 & M1 & B1 & (K1 & H1) & Keep1 & L1 & R1 & F1)];[left;exact(conj Done(conj(conj(operand_cells_chain h h _ ev G0 K)(copy_heap_chain h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(operand_cells_chain h h u1 ev G0 K1)as G1.
pose proof(copy_heap_chain h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(bal_mask_step_cells _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & H2) & Keep2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(operand_cells_chain h u1 u2 ev G1 K2)as G2.
pose proof(copy_heap_chain h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(bal_pop_step_cells _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & H) & Bt)|(u3 & l3 & v3 & S3 & M3 & B3 & (K3 & H3) & Keep3 & L3 & R3 & F3)];[left;exact(conj Done(conj(conj(operand_cells_chain h u2 _ ev G2 K)(copy_heap_chain h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(operand_cells_chain h u2 u3 ev G2 K3)as G3.
pose proof(copy_heap_chain h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(bal_pop_step_cells _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)
as[(Done & (K & H) & Bt)|(u4 & l4 & v4 & S4 & M4 & B4 & (K4 & H4) & Keep4 & L4 & R4 & F4)];[left;exact(conj Done(conj(conj(operand_cells_chain h u3 _ ev G3 K)(copy_heap_chain h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(operand_cells_chain h u3 u4 ev G3 K4)as G4.
pose proof(copy_heap_chain h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(bal_pop_step_cells _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)
as[(Done & (K & H) & Bt)|(u5 & l5 & v5 & S5 & M5 & B5 & (K5 & H5) & Keep5 & L5 & R5 & F5)];[left;exact(conj Done(conj(conj(operand_cells_chain h u4 _ ev G4 K)(copy_heap_chain h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(operand_cells_chain h u4 u5 ev G4 K5)as G5.
pose proof(copy_heap_chain h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_cells _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "sat_word") _ _ r Ar6 Ms S5 B5 R5 Good)
as[(Done & (K & H) & Bt)|(u6 & l6 & v6 & S6 & M6 & B6 & (K6 & H6) & Keep6 & L6 & R6 & F6)];[left;exact(conj Done(conj(conj(operand_cells_chain h u5 _ ev G5 K)(copy_heap_chain h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(operand_cells_chain h u5 u6 ev G5 K6)as G6.
pose proof(copy_heap_chain h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_cells _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "words_of") _ _ r Ar7 Ms S6 B6 R6 Good)
as[(Done & (K & H) & Bt)|(u7 & l7 & v7 & S7 & M7 & B7 & (K7 & H7) & Keep7 & L7 & R7 & F7)];[left;exact(conj Done(conj(conj(operand_cells_chain h u6 _ ev G6 K)(copy_heap_chain h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(operand_cells_chain h u6 u7 ev G6 K7)as G7.
pose proof(copy_heap_chain h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_cells _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "extend_memory_cost1") _ _ r Ar8 Ms S7 B7 R7 Good)
as[(Done & (K & H) & Bt)|(u8 & l8 & v8 & S8 & M8 & B8 & (K8 & H8) & Keep8 & L8 & R8 & F8)];[left;exact(conj Done(conj(conj(operand_cells_chain h u7 _ ev G7 K)(copy_heap_chain h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(operand_cells_chain h u7 u8 ev G7 K8)as G8.
pose proof(copy_heap_chain h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(bal_access_step_cells _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)
as[(Done & (K & H) & Bt)|(u9 & l9 & v9 & S9 & M9 & B9 & (K9 & H9) & Keep9 & L9 & R9 & F9)];[left;exact(conj Done(conj(conj(operand_cells_chain h u8 _ ev G8 K)(copy_heap_chain h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(operand_cells_chain h u8 u9 ev G8 K9)as G9.
pose proof(copy_heap_chain h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_cells _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "add_sat") _ _ r Ar10 Ms S9 B9 R9 Good)
as[(Done & (K & H) & Bt)|(u10 & l10 & v10 & S10 & M10 & B10 & (K10 & H10) & Keep10 & L10 & R10 & F10)];[left;exact(conj Done(conj(conj(operand_cells_chain h u9 _ ev G9 K)(copy_heap_chain h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(operand_cells_chain h u9 u10 ev G9 K10)as G10.
pose proof(copy_heap_chain h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold has_word in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat (rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold has_word;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qz22ad.

Module Qz22ae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz21bc Qz1d06 Qz21be Qz1f02 Qz1f04 Qz22ad Qz21bf Qz1d03 Qz1f00 Qz21bd Qz12d2 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qz450 Qzd7b Qz4a Qzc14 Qz127b Qz23 Qz1305 Qz473 Qz1aff Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qz81 Qz54 Qz679 Qze3 Qz1cfb Qz5 Qzc08 Qz1e Qzebc Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Lemma copy_warm_above {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "acc")c ->evaluate(copy_warm,s)=(None,t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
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
intros cell HiCell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z).
exact(warm_after_above en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.

Theorem copy_charge_watch input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
copy_clear ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\copy_watch h t bs tx msg fence first ev rec addr \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\copy_watch h u bs tx msg fence first ev rec addr /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Clear Lo Cell Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Zero:preserves_regions h h bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof Clear as(Cls & Unt & Rx & _).
destruct(copy_binding_cells h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|split].
- exact(regions_operand h h t _ _ _ _ _ H Zero).
- exact(operand_cell_step h t ev rec addr _ Fr Unt Cell (proj1(proj1(proj1(proj2 Done)))) K). }
assert(W3:copy_watch h u3 bs tx msg fence first ev rec addr).
{ split;[exact(regions_operand h h u3 _ _ _ _ _ H3 Zero)|].
exact(operand_cell_step h u3 ev rec addr _ Fr Unt Cell (proj1(proj1(proj1(proj2 B3)))) K3). }
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(watch_frame h l3 t _ _ _ _ _ _ _ _ F3
(watch_stack copy_charge h u3 l3 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(watch_stack copy_charge h u3 u4 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Logic.I W3)as W4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(bal_warm_regions u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5)as Reg5.
pose proof(copy_warm_above u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5)as High.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[exact(regions_compose h u4 u5 _ _ _ _ _ (proj1 W4) Reg5)|].
apply(high_cell_step u4 u5 ev rec addr _ Fr Gap Rx (proj2 W4)(proj1(proj1 I5))).
intros x A;apply High;change(w2n heap_limit)with scratchStart;lia.
Qed.
End Qz22ae.

Module Qz22af.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz21bc Qz21be Qz220d Qz8b7 Qz3 Qz1 Qz188a Qz1d00 Qz1d01 Qz44f Qz23 Qzd52 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_regions input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
executing_stack_state ex ev rec ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
preserves_regions ex ef bs tx msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj1(account_region_frame input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)
(executing_stack_data ex en ev rec eq_refl Prefix) RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:preserves_regions ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(regions_compose ex en z _ _ _ _ _ (regions_frame ex ex en _ _ _ _ _ eq_refl R0) CacheZ)as PostZ.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(regions_frame ex last1 ef bs tx msg fence first Ft1).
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
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_regions en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(regions_compose ex en2 z2 _ _ _ _ _ (regions_frame ex z en2 _ _ _ _ _ eq_refl PostZ) Keep)as Cache2.
apply(regions_frame ex last2 last1 bs tx msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(regions_frame ex u2 last2 bs tx msg fence first Final(regions_frame ex z2 u2 bs tx msg fence first eq_refl Cache2)).
Qed.
End Qz22af.

Module Qz22b0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz21bc Qz1d06 Qz1f04 Qz22ae Qz1f05 Qz20bb Qz21bf Qz1f01 Qz1d02 Qz22af Qz8b7 Qz3 Qz1 Qze05 Qzf98 Qz44f Qz4a Qz127b Qz23 Qzd52 Qz473 Qz1aff Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1cc1 Qz1e Qz12c1 Qz8f2 Qz173 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_lookup_watch input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
copy_clear ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\copy_watch h t bs tx msg fence first ev rec addr \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\copy_watch h u bs tx msg fence first ev rec addr /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Clear Lo Cell Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_watch input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz1e.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(copy_expand_watch start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_regions input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge KeyGap After
(proj1(proj1(proj1(proj2 Ben)))) RM CodeCache Idx Order Kaddr Hi Fit Body)as RegZ.
pose proof(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D (reached_trans _ _ _ _ _ _ Sys CodeSite) U P (N.le_trans _ _ _ Time Ct) Sponge N (proj1(proj2 Ben))
RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
assert(WatchZ:copy_watch h z bs tx msg fence first ev rec addr).
{ split;[exact(regions_compose h en z _ _ _ _ _ (proj1 WatchEn) RegZ)|].
exact(high_cell_step en z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1(proj1(proj2 Bz)))) HighZ). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|]]].
exact(conj(watch_frame h z u _ _ _ _ _ _ _ _ eq_refl WatchZ)(conj Tail(eq_trans F Ft))).
Qed.
End Qz22b0.

Module Qz22b1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1d06 Qz21be Qz1f02 Qz1f04 Qz21bf Qz1f07 Qz21a5 Qz165e Qz1b20 Qze68 Qz3 Qz1b25 Qz1f06 Qz127b Qz473 Qz1aff Qz477 Qz1303 Qz18 Qz1374 Qze6a Qz2ac Qze93 Qz31e Qz81 Qz479 Qz55 Qz5 Qz1cf9 Qz12c1 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Lemma copy_buffer_watch {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r addr:
copy_clear ev rec addr ->
copy_watch h x bs tx msg fence first ev rec addr ->panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
Qz81.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\copy_watch h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
split;[exact(regions_operand h x z _ _ _ _ _ (conj G(conj D(conj B Low))) (proj1 Watch))|].
exact(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) (proj2 Watch)
(proj1(proj1(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High))) High). }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma copy_tail_watch {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r addr:
copy_clear ev rec addr ->
copy_watch h x bs tx msg fence first ev rec addr ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\copy_watch h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\copy_watch h u bs tx msg fence first ev rec addr).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);split;[exact(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(buffer_data_transfer s t ev E Fp)|split].
- exact(regions_operand h s t _ _ _ _ _ (conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) (proj1 G)).
- exact(cellP_data s t ev rec addr _ E (proj2 G)). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_watch u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o addr Clear K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Watch))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Watch))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(watch_stack copy_pc h y z ev rec 3 r _ _ _ _ _ addr CheckPC My Fr Gap Clear R Lf K).
Qed.
End Qz22b1.

Module Qz22b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cfc Qz21bc Qz21be Qz22b0 Qz20c0 Qz20c1 Qz21bf Qz1f07 Qz21a5 Qz22b1 Qz3 Qz1 Qz1c1f Qz2ee Qz3c9 Qz44f Qz1a9 Qz8b1 Qz127b Qz23 Qz1305 Qzd52 Qz473 Qz1aff Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz1c51 Qz2ac Qz5d5 Qz10 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qz1576 Qz165f Qze3 Qz5 Qz1c5c Qz1e Qzc Qz12c1 Qz8f2 Qze63 Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem extcopy_body_watch input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
copy_clear ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
copy_watch h y bs tx msg fence first ev rec addr.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Clear Lo Cell Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(copy_lookup_watch input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Clear Lo Cell Run Good Ty)
as[(Done & Saved)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & Tail & Frame)].
- exact Saved.
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(copy_tail_watch u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r addr Clear Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(watch_frame h last y _ _ _ _ _ _ _ _ Frame Cl).
Qed.

Theorem extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
copy_clear ev rec addr ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
preserves_regions s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=60).
assert(Byte:List.In op simple_ops)by(unfold op;cbn;auto 8).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
copy_watch s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.

change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
assert(E:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite E;exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _)Eq) Cell)).
destruct(extcopy_body_watch input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Before KeyGap After Clear Lo Ch Run Good)as(Reg & Cy).
split;[|now rewrite E in Cy].
refine(regions_compose s h y _ _ _ _ _ (regions_frame s s h _ _ _ _ _ Eq _) Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->copy_watch s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(regions_frame s z (set_locals(locals s)z) _ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(regions_frame s u t _ _ _ _ _ End _).
refine(regions_compose s z u _ _ _ _ _ Reg _).
destruct(exception_catalog_footprint entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qz22b2.

Module Qz22b3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cfc Qz20cf Qz22b2 Qzd4 Qz3 Qz1899 Qz44f Qz1a9 Qz4a Qz8b1 Qz127b Qz23 Qzd52 Qz18 Qz186f Qzdf7 Qz1374 Qz2c Qz5d5 Qz81 Qz5 Qz1e Qz8f2 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Lemma copy_message_frame input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
copy_ready s ->placed_frame_buffer s ev ->guest_arenas s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main KeyGap After Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof Live as(N & J & ((Ev & Cur & Empty & St) & L) & Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Rec.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(copy_cells s ev Buf Arena (Copy ev Ev))as(H32 & _ & _ & Align & _).
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Site (surjective_pairing (evaluate(main,sys))) Call))as Low.
destruct(account_dispatch_metered ReadCopy input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D M Sys Site Time Copy Buf Live Floor U P Fetch Call Low (ex_intro _ _ (conj H32 Align)))as(((New & _) & Obs) & _).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold gas_cell.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(proj2(extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b (ev+n2w 112)%w
D Copy Buf Sys Site U P Time Floor Order N Rec J Ix L Fetch Call Before KeyGap After
(conj _ (conj _ (conj _ (conj _ _)))) _ (conj Sx(conj _ eq_refl)))).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- apply Ne;lia.
- apply Ne;lia.
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- destruct St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & _).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;rewrite Off by lia;lia.
Qed.
End Qz22b3.

Module Qz22b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import ListNotations.
Import Qze6b Qz221a Qz1cfe Qz8b7 Qze68 Qzde Qz477 Qz18 Qze6a Qze93 Qz54 Qze99 Qz5 Qz1577 Qz159.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@records_effect F bs pl rows n bo arr tx log builder msg fence first).

Lemma records_restore(o s t:state 64 F):
state_frame t=state_frame s ->E o s ->E o t.
Proof.
intros Frame A.
exact(records_trans bs pl rows n bo arr tx log builder msg fence first o s t A
(records_frame bs pl rows n bo arr tx log builder msg fence first s t (proj1 A) Frame)).
Qed.

Lemma records_low(o s t:state 64 F):
E o s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k (map strlit ["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp & _ & _ & _ & H & Al & Max & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp (proj1 A) H
ltac:(unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H) Al (conj(N.le_refl _)Max)
(K (strlit "bs") ltac:(cbn;tauto)) (K (strlit "ts") ltac:(cbn;tauto)) D B Keep)as R.
refine(records_trans bs pl rows n bo arr tx log builder msg fence first o s t A
(records_heap_words bs pl rows n bo arr tx log builder msg fence first s t hp (proj1 A) R H D B _)).
intros a _;exact(Keep a).
Qed.

Lemma records_operand(o s t:state 64 F):operand_heap s t ->E o s ->E o t.
Proof.
intros(G & D & B & W) A;refine(records_low o s t A D B _ W);intros;now rewrite G.
Qed.

Lemma records_stack stmt(o s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->E o s ->E o t.
Proof.
intros Static M Fr St Run Flow A.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr St Run Flow)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(records_low o s t A D B _ W);intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Steps.
End Qz22b4.

Module Qz22b5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz221a Qz1f02 Qz1f04 Qz1f03 Qz1bf8 Qz1bf7 Qz22b4 Qz1f00 Qz221d Qz12d2 Qz8b7 Qze68 Qzd4 Qz1 Qz450 Qzfb0 Qzc14 Qz127b Qz23 Qz1305 Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_charge_records input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
records_effect bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\records_effect bs pl rows n bo arr tx log builder msg fence first h t /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\records_effect bs pl rows n bo arr tx log builder msg fence first h u /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact(records_operand bs pl rows n bo arr tx log builder msg fence first h h t H Rows)|intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K)]. }
pose proof(records_operand bs pl rows n bo arr tx log builder msg fence first h h u3 H3 Rows)as Rows3.
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(records_restore bs pl rows n bo arr tx log builder msg fence first h l3 t F3 (records_stack bs pl rows n bo arr tx log builder msg fence first copy_charge h u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf Rows3)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(records_stack bs pl rows n bo arr tx log builder msg fence first copy_charge h u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(bal_warm_records u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 RM5)as KeepRecords.
pose proof(records_trans bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4 (conj RM5 KeepRecords))as Rows5.
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.
End Qz22b5.

Module Qz22b6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz221a Qz22b4 Qzf98 Qzf9a Qz127b Qz1abc Qz18 Qz1374 Qz1b1e Qz81 Qz1701 Qz5 Qzdde Qz1e Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Example expand_counter_frame:List.Forall expand_keeps_global rollback_counter_keys.
Proof. repeat (apply Forall_cons;[unfold expand_keeps_global;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma copy_expand_records {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
records_effect bs pl rows n bo arr tx log builder msg fence first o x ->records_effect bs pl rows n bo arr tx log builder msg fence first o t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Rows.
refine(records_low bs pl rows n bo arr tx log builder msg fence first o x t Rows Dom Be _ Low).
intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Qz22b6.

Module Qz22b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qzd65 Qz4f5 Qz1c6 Qz21de Qz2219 Qz220d Qz227c Qz21dd Qzd4 Qz3 Qz1 Qz150 Qz16a Qze50 Qzcdf Qz127e Qz18 Qz3b5 Qz67 Qz1c4d Qz2ac Qzef Qz55 Qzdee Qzcde Qze97 Qz127d Qz5 Qz8f2 Qz6a5 Qz173 Qz8c5 Qz4f.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Lemma call_records_data {F}(s t:state 64 F)tx msg:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->call_records s t tx msg.
Proof.
intros E D B;split;[unfold gas_cell;now rewrite(f_equal fst E:memory t=memory s)|exact(mark_links_data s t tx E D B)].
Qed.

Theorem get_code_records {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
call_records s t tx msg.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
pose proof Prefix as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(call_records_data s t tx msg Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(owning_data_same s en bs tx msg fence first O Prefix Before De Be)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(owning_state_frame en entry _ _ _ _ _ _ eq_refl Pre)as Re.
pose proof(runtime_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first Re Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(owning_state_frame z u bs tx msg fence first O eq_refl Ck)as Tu.
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(owning_linked_transaction_read_mark u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h (owning_state_frame z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia) Mu Key Write))as Tmid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(call_records_trans s en t tx msg (call_records_data s en tx msg Before De Be) _).
refine(call_records_trans en entry t tx msg (call_records_frame en entry tx msg eq_refl) _).
refine(call_records_trans entry z t tx msg _ _).
+ exact(key_buffer_records entry z bs pl rows n bo arr tx log builder msg fence first Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around Re).
+ refine(call_records_trans z u t tx msg (call_records_frame z u tx msg eq_refl) _).
refine(call_records_trans u mid t tx msg _ (call_records_data mid t tx msg All D B)).
exact(call_records_read u mid bs pl rows n bo arr tx log builder msg fence first (Build_record_table 40 52 56 8) "k" buf
Tu Tmid ltac:(unfold tx_rows;cbn[List.In];tauto) (or_intror eq_refl) Mu Key Write).
Qed.
End Qz22b7.

Module Qz22b8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz221a Qz21de Qz22b7 Qz8b7 Qz3 Qz1 Qz1d00 Qz1d01 Qz44f Qz23 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2221 Qz12de.
Theorem reached_ext_key_records input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
call_records ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Key0 Run.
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
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by exact(lookup_key_data ex en _ _ _ Key0 eq_refl eq_refl eq_refl).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj2(account_records_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen))as CacheZ.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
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
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_records en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order) Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
refine(call_records_trans ex en ef tx msg (call_records_frame ex en tx msg eq_refl) _).
refine(call_records_trans en z ef tx msg CacheZ _).
refine(call_records_trans z en2 ef tx msg (call_records_frame z en2 tx msg eq_refl) _).
refine(call_records_trans en2 z2 ef tx msg Cache2 _).
refine(call_records_trans z2 last2 ef tx msg (call_records_frame z2 last2 tx msg Final) _).
exact(call_records_frame last2 ef tx msg (eq_trans Ft1 Ft2)).
Qed.

Theorem reached_ext_records input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
call_records ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr High Fit Run.
exact(reached_ext_key_records input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge RM C Idx Order Addr (or_introl(conj High Fit)) Run).
Qed.
End Qz22b8.

Module Qz22b9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz221a Qz21de Qz22b7 Qz8b7 Qz3 Qz1 Qz1d00 Qz1d01 Qz44f Qz23 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz22b8.
Theorem ext_code_records input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
call_records ex ef tx msg.
Proof.
intros D start Sys Visit.
exact(reached_ext_records input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target
D (Qze3.reached_trans _ _ _ _ _ _ Sys Visit)).
Qed.
End Qz22b9.

Module Qz22ba.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz221a Qz1f04 Qz22b5 Qz1f05 Qz22b6 Qz20bb Qz22b9 Qz1f01 Qz1bf8 Qz1bf7 Qz22b4 Qz8b7 Qz3 Qz1 Qze05 Qzf98 Qz44f Qzfb0 Qz4a Qz127b Qz23 Qz1abc Qz473 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1cc1 Qz1e Qz12c1 Qz173 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_lookup_records input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
records_effect bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\records_effect bs pl rows n bo arr tx log builder msg fence first h t /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\records_effect bs pl rows n bo arr tx log builder msg fence first h u /\(len_aligned h ev ->metered_stack h u ev rec) /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_records input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Root Buf Bh U P Rows Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & RowsX & Gx & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz1e.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(copy_expand_records start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval RowsX)as RowsY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_records input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge RM CodeCache Idx Order Kaddr Hi Fit Body)as RecZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
pose proof(records_trans bs pl rows n bo arr tx log builder msg fence first h en z
(records_restore bs pl rows n bo arr tx log builder msg fence first h y en Frame RowsY)
(conj (proj1(proj2(proj1(proj2(proj2 Bz))))) RecZ))as RowsZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:len_aligned h ev ->metered_stack h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached Qz1e.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start h ev rec Ms Fr Gap dx y amount rv Inside M (Gx Al)
(proj1(proj1(proj1(proj2 Bx)))) Bf Ba Arg Small Eval)as Gy.
pose proof(metered_data h y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields h u5 u ev rec G5 (proj1(proj1(proj1(proj2 Bz)))) _).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(records_restore bs pl rows n bo arr tx log builder msg fence first h z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End Qz22ba.

Module Qz22bb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz221a Qz1f02 Qz1f04 Qz1f07 Qz22b4 Qz165e Qz1b20 Qze68 Qz3 Qz1b25 Qz1f06 Qz127b Qz473 Qz477 Qz1303 Qz18 Qz1374 Qze6a Qz2ac Qze93 Qz31e Qz81 Qz479 Qz55 Qz5 Qz1cf9 Qz12c1 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Lemma copy_buffer_records {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
records_effect bs pl rows n bo arr tx log builder msg fence first h x ->panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
Qz81.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\records_effect bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(records_operand bs pl rows n bo arr tx log builder msg fence first h x z (conj G(conj D(conj B Low))) Rows). }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma copy_tail_records {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:
records_effect bs pl rows n bo arr tx log builder msg fence first h x ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\records_effect bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\records_effect bs pl rows n bo arr tx log builder msg fence first h u).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(records_operand bs pl rows n bo arr tx log builder msg fence first h s t (conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_records u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(records_stack bs pl rows n bo arr tx log builder msg fence first copy_pc h y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End Qz22bb.

Module Qz22bc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz221a Qz22b9 Qz1f01 Qz3 Qz1 Qz44f Qz4a Qzdf7 Qz1374 Qz5d5 Qze93 Qz81 Qz8b8 Qz5 Qz1e Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Theorem size_read_records input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
let Rows:=records_effect bs pl rows n bo arr tx log builder msg fence first o in
Rows en ->startup_stack z ev rec /\Rows z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Rows Pre.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

destruct(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & Post & _) & _).
split;[exact Stack|].
refine(records_trans bs pl rows n bo arr tx log builder msg fence first o en z Pre (conj Post _)).
pose proof(reached_return_time _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(ext_code_records input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys Site U P (N.le_trans _ _ _ Time Ck) Sponge R Cache Idx Order Key Hi Fit Run).
Qed.
End Qz22bc.

Module Qz22bd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz221a Qz1eff Qz1f02 Qz22b4 Qz1f00 Qz221d Qz8b7 Qze68 Qz3 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qzdf7 Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz129a Qze3 Qz5 Qz1cf9 Qz1e Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_records input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
let Rows:=records_effect bs pl rows n bo arr tx log builder msg fence first h in
(ext=true ->forall en z v aa ak,
reached main sys (account_lookup_body ext) en ->guest_arenas en ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Rows en ->startup_stack z ev rec /\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(records_operand bs pl rows n bo arr tx log builder msg fence first h h t Done Init)|apply(records_restore bs pl rows n bo arr tx log builder msg fence first h l1 t F1)].
pose proof(records_operand bs pl rows n bo arr tx log builder msg fence first h h u1 Keep1 Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(records_restore bs pl rows n bo arr tx log builder msg fence first h l2 l1 F2).
pose proof(records_operand bs pl rows n bo arr tx log builder msg fence first h u1 u2 Keep2 Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(records_operand bs pl rows n bo arr tx log builder msg fence first h u2 l2 Done Rows2)|apply(records_restore bs pl rows n bo arr tx log builder msg fence first h l3 l2 F3)].
pose proof(records_operand bs pl rows n bo arr tx log builder msg fence first h u2 u3 Keep3 Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(records_stack bs pl rows n bo arr tx log builder msg fence first chg h u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf Rows3). }
pose proof(records_stack bs pl rows n bo arr tx log builder msg fence first chg h u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(records_trans bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4
(conj (proj1(proj2(proj1(proj2(proj2 B5)))))
(bal_warm_records u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 (proj1(proj2(proj1(proj2(proj2 B5))))))))as Rows5.
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(records_restore bs pl rows n bo arr tx log builder msg fence first h last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(records_restore bs pl rows n bo arr tx log builder msg fence first h u5 en eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(records_trans bs pl rows n bo arr tx log builder msg fence first h en z RowsE
(account_records_effect input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) Sponge _ Kp Kb Kaddr (proj1 RowsE))). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(records_stack bs pl rows n bo arr tx log builder msg fence first T h u6 last ev rec 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(records_restore bs pl rows n bo arr tx log builder msg fence first h z u6 eq_refl (proj2 HZ))).
Qed.
End Qz22bd.

Module Qz22be.
Import Qz22bc Qz1d05.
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
Import Qz1cfc Qz221a Qz22bd Qz1f02 Qz22b4 Qz20ba Qz3 Qz1 Qz2ee Qz44f Qz1a9 Qzde Qz23 Qz473 Qz1b51 Qzf21 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qz10 Qze93 Qz81 Qz8b8 Qz54 Qz55 Qz1576 Qz165f Qze3 Qz5 Qz1c5c Qz1e Qzc.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma simple_records_dispatch {F} main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
let Q:=records_effect bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
Q y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->Q out.
Proof.
intros Byte Site Fetch M Fe Gap Low Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x /\startup_stack x ev rec ->Q y /\startup_stack y ev rec).
{ intros x y SF (I & St);split;[exact(records_restore bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z /\startup_stack z ev rec).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj1(Pcl z (set_locals(locals a)z) eq_refl (Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz & Sz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(records_restore bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(records_low bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+ intros key I;apply Keys;apply in_or_app;now left.
+ intros addr Hi;apply Words;lia.
Qed.

Theorem account_dispatch_records input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(simple_records_dispatch main sys s t ev rec op bs pl rows n bo arr tx log builder msg fence first Byte At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(records_frame bs pl rows n bo arr tx log builder msg fence first h h (proj1(proj2 LF)) eq_refl)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
}
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[|exact(proj1 Ly)].
refine(records_trans bs pl rows n bo arr tx log builder msg fence first s h y (records_frame bs pl rows n bo arr tx log builder msg fence first s h (proj1 L) Eq) _).
destruct Kind as[->|[->| ->]].
- exact(account_tail_records input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty ltac:(discriminate) Bh).
- exact(account_tail_records input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty ltac:(discriminate) Bh).
- refine(account_tail_records input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(size_read_records input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak'
D Sys Visit U V Time Floor Order Arena Ben Addr Body Rows).
Qed.
End Qz22be.

Module Qz22bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cfc Qz221a Qz22ba Qz20c0 Qz20c1 Qz1f07 Qz22bb Qz22be Qz22b4 Qz3 Qz1c1f Qz44f Qz1a9 Qz8b1 Qz127b Qz23 Qz1305 Qz473 Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1e Qz12c1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem extcopy_body_records input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
records_effect bs pl rows n bo arr tx log builder msg fence first h h ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\records_effect bs pl rows n bo arr tx log builder msg fence first h y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Rows Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(copy_lookup_records input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site Time Order Bh Live Floor U V Rows Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(copy_tail_records u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(startup_stack_data last y ev rec(f_equal (@memory_globals _)Frame)St)(records_restore bs pl rows n bo arr tx log builder msg fence first h last y Frame Cl)).
Qed.

Theorem extcopy_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
refine(simple_records_dispatch main sys s t ev rec 60 bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 8) At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(records_frame bs pl rows n bo arr tx log builder msg fence first h h (proj1(proj2 LF)) eq_refl)as Ch0.
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
destruct(extcopy_body_records input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Ch0 Run Good)as(Stack & Ry);exact(conj (records_trans bs pl rows n bo arr tx log builder msg fence first s h y
(records_frame bs pl rows n bo arr tx log builder msg fence first s h (proj1 L) Eq) Ry) Stack).
Qed.
End Qz22bf.

Module Qz22c0.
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
Import Qz1afc Qz1b08 Qzd4 Qz3c9 Qz189e Qz189f Qz1a9 Qz4a Qz8b1 Qz1ae9 Qz1582 Qz1aff Qz18 Qz1374 Qz2c Qzf0a Qz15af Qz81 Qz5 Qz1e Qz1895 Qzf2e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Lemma priced_partition (op:word 8):
priced_stack_opcode op ->
extended_bank_byte(w2n op)=true \/w2n op=53 \/exists c,w2n op=jump_byte c.
Proof.
intros [Static|[Push|[Swap|[Data|[Jump|(e & Ex)]]]]];[ | | |now right;left|now right;right|].
all:left;unfold extended_bank_byte,swap_byte_check,placed_byte_check.
- do 3 (apply orb_true_iff;right);exact Static.
- apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- rewrite Ex;destruct e;reflexivity.
Qed.

Lemma load_target_words input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
(w2n op=53 \/exists c,w2n op=jump_byte c) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
active_child out ev /\gas_cell out ev 112=gas_cell a ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
Proof.
intros D start Site Test Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(proj1 Live)as Sx.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
set(x:=(ev+n2w 112)%w).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia. }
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
destruct Post as((Wo & Obs) & Ptr).
split;[exact(proj1(proj1 Wo))|split;[exact Ptr|]].
intros addr High;apply Obs;split;[right;exact High|intro E;subst addr;lia].
Qed.
End Qz22c0.

Module Qz22c1.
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
Import Qz1c09 Qz1682 Qz21ab Qz21ad Qz205c Qzd4 Qz1f4a Qz1376 Qz8b1 Qzd52 Qz15b0 Qz136c Qz1981 Qz5 Qz670 Qz159 Qzddd.
Import Qz1f4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.




Lemma active_packet_back {F}(s t:state 64 F) ev rec:
full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
forall b len,packet_allocations t ev b len ->packet_allocations s ev b len.
Proof.
intros Pk Keep b len [Del|(l & cap & Slot & Data & Size & Rest)].
- left;exact(relocated_back s t ev rec b len Pk Keep Del).
- destruct Pk as(tab & keys & nodes & ord & max & size & stride & Name & _).
right;exists l,cap.
unfold gas_cell in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data(conj Size Rest))).
Qed.

Lemma log_packet_heap_back {F}(s t:state 64 F)ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo:
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->active_child t ev ->(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
(forall l data cap,gas_cell t ev 88=panSem.Word l ->gas_cell t l 0=panSem.Word data ->gas_cell t l 16=panSem.Word(n2w cap) ->
gas_cell s ev 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\gas_cell s l 16=panSem.Word(n2w cap)) ->
table_heap_frame s t hp stop ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
((exists ws item,live_cache s ws item) \/ hp=stop) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros ((Res & Pack) & Clear & Capacity) E Et Back Log Frame Keys W Earlier Before After.
assert(Id:forall e,active_child t e ->e=ev).
{ intros e A;unfold active_child in A,Et;rewrite Et in A;now injection A. }
pose proof Frame as[Ptr Top Al Span Bs Ts Dom Byte Words].
split;[split|split].
4:{ intros e Ae l data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct(Log l data 1 Slot Data Tiny)as(S0 & D0 & Tiny0);exact(Capacity ev E l data S0 D0 Tiny0). }
- intros e A l data cap Slot Data Size Small Heap;rewrite(Id e A)in Slot.
destruct(Log l data cap Slot Data Size)as(Slot0 & Data0 & Size0).
destruct(Res ev E l data cap Slot0 Data0 Size0 Small Heap)as(H & owns & Rt & O).
split;[exact H|exists owns;split;[|exact O]].
exact(reserved_tables_across_older_frame s t bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Byte Words).
- intros e A;rewrite(Id e A).
refine(packet_heap_step bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp stop
(Pack ev E) Frame _ _ _ Before After _);try(apply Keys;cbn;tauto).
intros b len U;left;exact(Back b len U).
- intros e A (w & q & b & len & c & k & Cache & Alloc & Seg & Rest);rewrite(Id e A) in Alloc.
destruct Earlier as[(ws & item & C)|EqHp].
2:{ subst stop;apply(Clear ev E);exists w,q,b,len,c,k;split;[|exact(conj(Back b len Alloc)(conj Seg Rest))].
destruct Cache as(h & H & Aligned & Cap & Low & Ready).
unfold heap_ptr_at in Top,H;rewrite Top in H;injection H as <-.
exists hp;refine(conj Ptr(conj Aligned(conj Cap(conj Low _)))).
refine(cache_regions_frame t s hp hp w q Ready (N.le_refl _) (eq_sym W) (eq_sym Dom) (eq_sym Byte) _).
intros base bytes a Region Fit;symmetry;apply Words.
pose proof(cache_regions_fit t hp w q Low Ready base bytes Region);unfold contained_word in Fit;lia. }
assert(Ct:live_cache t ws item).
{ destruct C as(h & H & _ & _ & Low & Ready).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;refine(conj Top(conj Al(conj (proj2 Span)(conj Low _)))).
refine(cache_regions_frame s t hp stop ws item Ready (proj1 Span) W Dom Byte _).
intros base bytes a Region Fit;apply Words.
pose proof(cache_regions_fit s hp ws item Low Ready base bytes Region);unfold contained_word in Fit;lia. }
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj C(conj(Back b len Alloc)(conj Seg Rest))).
Qed.

Lemma log_packet_heap_step {F}(s t:state 64 F)ev rec hp stop bs pl rows n bo arr tx log buf address msg fence first lo:
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->active_child t ev ->full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
table_heap_frame s t hp stop ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(exists ws item,live_cache s ws item) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Head E Et Pk Keep Frame Keys W Earlier Before After.
refine(log_packet_heap_back s t ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo Head E Et
(active_packet_back s t ev rec Pk Keep) _ Frame Keys W (or_introl Earlier) Before After).
intros l data cap Slot Data Size.
destruct Pk as(tab & keys & nodes & ord & max & size & stride & Name & _).
unfold gas_cell in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
Qed.
End Qz22c1.

Module Qz22c2.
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

Import Qz1867 Qze6b Qz188e Qz4c4 Qze68 Qzd4 Qz3 Qz2b5 Qz1 Qz3c9 Qz3c8 Qz188a Qz1889 Qz4a Qz2c2 Qz4c0 Qz1376 Qzf24 Qze6e Qze6c Qz473 Qz477 Qz18 Qz1374 Qze6a Qz4b7 Qz136c Qz188c Qz1894 Qz3ab Qz1576 Qz1377 Qze66 Qz670 Qzdde Qz1577 Qz1895 Qz157c Qze63 Qz159 Qz4f.
Open Scope N_scope.

(* Compare the active log fields, message pointer and suspended memory with the entry state Q. *)
Definition logFields {F}(Q:state 64 F)(x:state 64 F)(ev:word 64):=
gas_cell x ev 112=gas_cell Q ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory x a=memory Q a) /\
forall l data cap,gas_cell x ev 88=panSem.Word l ->gas_cell x l 0=panSem.Word data ->
gas_cell x l 16=panSem.Word(n2w cap) ->
gas_cell Q ev 88=panSem.Word l /\gas_cell Q l 0=panSem.Word data /\
gas_cell Q l 16=panSem.Word(n2w cap).

Lemma logFields_refl {F}(s:state 64 F) ev:logFields s s ev.
Proof. split;[reflexivity|split;[intros;reflexivity|intros;auto]]. Qed.

Theorem packet_state_preciseLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->
logFields Q s ev ->packet_state t ev rec tail /\logFields Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Ptr (Slot0 & Upper & Sq);split;[exact(packet_state_precise s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
split;[exact(eq_trans Ptr Slot0)|split;[intros a A;exact(eq_trans(High a A)(Upper a A))|]].
intros l data cap Slot Data Size;apply Sq;unfold gas_cell in Slot,Data,Size.
all:pose proof(proj1 Ps)as(tab & keys & nodes & ord & max & size & stride & Name & _);
rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
- exact Slot.
- rewrite Own in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]);exact Data.
- rewrite Own in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]);exact Size.
Qed.

Theorem swap_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail i j sp hp rv:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->mapped s ->
has_word s(strlit "i")i ->has_word s(strlit "j")j ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
executing_stack_state s ev rec ->
(forall base cap,gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->
(forall l,gas_cell s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->packet_state t ev rec tail /\logFields Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj ((Ev & R & Empty & Placed) & Bank & Record) Place Run.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
pose proof Ps as(Act & Tl & _).
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold allocated_through in *;rewrite G;exact A.
- intros a A;apply Keep;unfold outside_interval.
destruct(bank_misses_packet s ev rec b(w2n c)hp(full_pair s ev rec Act)Fe Hp Floor Fit (Place b c B C) a A)as[X|X];lia.
- intros a A;apply Keep;unfold outside_interval;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold outside_interval.
destruct(reserved_allocated s p r b0 len a(full_pair s p r(Tl p r In))Rs Cw)as(h2 & H2 & Lo2 & Hi2).
change(w2n heap_limit)with scratchStart in Hi2;left;lia.
- unfold gas_cell;apply Keep;unfold outside_interval.
destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem stack_phrase_packetLog {F}(Q:state 64 F)stmt(s t:state 64 F) root stack ev rec tail l hp fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
executing_stack_words s ev rec ->gas_cell s ev 88=panSem.Word l ->bank_placement s ev rec l ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->logFields Q s ev ->packet_state t ev rec tail /\logFields Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
pose proof Live as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fe(proj1 Live) Run Flow)as(_ & Keys & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->bank_apart s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,kept_class ev rec a ->bank_apart s ev a ->memory t a=memory s a)
by(intros a K A;exact(stack_phrase_kept stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->kept_class ev rec a).
{ intros a [X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr") ltac:(cbv[catalog_leaf_keys handler_global_keys catalog_opcode_keys table_global_keys];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(bank_misses_packet s ev rec base(w2n cap)hp(full_pair s ev rec Act)Fe Hp Low Fit
ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P]) a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(active_cell_shape s ev rec hp a(full_pair s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(reserved_allocated s p q b len a(full_pair s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
- unfold gas_cell;apply KeepC;[split|apply Ba;right;rewrite Off by lia;lia].
+ right;rewrite Off by lia;lia.
+ intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
Qed.

Theorem exception_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail hp err rv:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->mapped s ->
empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->packet_state t ev rec tail /\logFields Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
destruct(exception_frame_keys s t ev rec err rv [strlit "heap_ptr"] ltac:(vm_compute;reflexivity) M Em Ev Cur Fe Gap Err Run)as(Keys & Keep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->handler_outside ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys _ (or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(cell_handler_outside s ev rec hp a(full_pair s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(reserved_allocated s p q b len a(full_pair s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb;lia.
- unfold gas_cell;apply Keep;split.
+ intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
+ intro E;apply(f_equal(@w2n 64))in E;rewrite R32,Off in E by lia;lia.
Qed.
End Qz22c2.

Module Qz22c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1867 Qze6b Qz22c2 Qze68 Qzd4 Qz3 Qz17c Qz1 Qz757 Qz74e Qz2ee Qz189e Qz1899 Qz188a Qz189b Qz1594 Qz189d Qz189f Qz1a9 Qz4a Qzde Qz1376 Qz4f4 Qzf04 Qz4f6 Qzf07 Qz18a0 Qz4f0 Qz74d Qz473 Qz7 Qz477 Qz18 Qz1374 Qz9d Qz2c Qze6a Qz4b7 Qz188c Qz136f Qz10 Qzf05 Qz55 Qz3ab Qz491 Qz1377 Qz5 Qz670 Qzc Qz1897 Qz189c Qz157c Qz4f.
Open Scope N_scope.

Definition xinvLog {F}(Q:state 64 F)(ev rec:word 64) tail l (x:state 64 F):=xinv ev rec tail l x /\logFields Q x ev.

Lemma logFields_mem {F}(Q:state 64 F)(x y:state 64 F) ev:memory y=memory x ->logFields Q x ev ->logFields Q y ev.
Proof.
unfold logFields,gas_cell;intros Mem;now rewrite Mem.
Qed.

Lemma xinvLog_data {F}(Q:state 64 F)(x y:state 64 F) root stack ev rec tail l:
nested_frames root stack ((ev,rec)::tail) ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->xinvLog Q ev rec tail l x ->xinvLog Q ev rec tail l y.
Proof. intros N D A(X & S);exact(conj(xinv_data x y root stack ev rec tail l N D A X)(logFields_mem Q x y ev(f_equal fst D)S)). Qed.

(* A step keeping every scratch word keeps logFields, given the active full packet. *)
Lemma logFields_scratch {F}(Q:state 64 F)(s t:state 64 F) ev rec:
full_packet s ev rec ->frame_record ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->logFields Q s ev ->logFields Q t ev.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & T & _ & _ &
(l & data & count & max & Name & _ & Low & Top & _) & _) Fr Keep (Ptr & Upper & Sq).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split.
- unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);exact Ptr.
- split;[intros a A;rewrite Keep by lia;exact(Upper a A)|].
intros header d c Slot Data Size;unfold gas_cell in Slot,Data,Size.
rewrite Keep in Slot by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold gas_cell in Name;rewrite Name in Slot;injection Slot as <-.
rewrite Keep in Data,Size by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Sq l d c Name Data Size).
Qed.

Lemma xinv_phraseLog {F}(Q:state 64 F)stmt(x y:state 64 F) root stack ev rec tail l fuel rr:
nested_frames root stack ((ev,rec)::tail) ->checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->
xinvLog Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->launch_flow rr ->xinvLog Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx & Sq) E Good;split;[exact(xinv_phrase stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx & Px & Plx & L88).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
exact(proj2(stack_phrase_packetLog Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.

Lemma xinv_caughtLog {F}(Q:state 64 F)(z t:state 64 F) root stack ev rec tail l exn:
mapped z ->nested_frames root stack ((ev,rec)::tail) ->xinvLog Q ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(frame_error_call,z)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Mz N(Lz & Sq) Er Handler;split;[exact(xinv_caught z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(caught_handler_body z t exn (proj1 Mz) Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as(Sz & Pz & _ & _).
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Sz)as Rlow.
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
destruct(exception_keeps_packetLog Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_ & Su).
exact(logFields_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.

Theorem xinv_immediate_suffixLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvLog Q ev rec tail l s ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live & Sq) Run Good.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(Ls & Ps & Pl & L88).
pose proof(executing_stack_floor s ev rec Ls)as Low.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n heap_limit)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act & Tl & _).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->relocated_segment s p b len ->forall a,contained_word b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:pair_packet s p q)by(destruct In as[E|In];[injection E as <- <-;exact(full_pair s ev rec Act)|exact(full_pair s p q(Tl p q In))]).
destruct(reserved_allocated s p q b len a Pp Rs Cw)as(h & H & Lo2 & _).
rewrite Hp in H;injection H as <-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(packet_state_frame s u root stack ev rec tail hp N Ps Hp (mapped_addrs s u M Mu)).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a A;apply KeepU;right;lia.
+ exact Seg.
- intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold gas_cell;rewrite Fk by lia;exact L88. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
assert(Squ:logFields Q u ev)by exact(logFields_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseLog Q immediate_push_end u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvLog_data Q z t root stack ev rec tail l N (eq_trans End Last));[|exact Lz].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Tail Mu)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Lemma xinv_immediate_bodyLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvLog Q ev rec tail l s ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(xinv_phraseLog Q (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Good).
- pose proof(xinv_phraseLog Q (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixLog Q u t root stack ev rec tail l hp nbytes r (mapped_preserved _ _ _ _ E M) N (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatchLog {F}(Q:state 64 F) b (s t:state 64 F) root stack ev rec tail l hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(xinv_immediate_bodyLog Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvLog_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Body M)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Theorem xinv_push_byteLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail l hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvLog Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchLog Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem xinv_static_byteLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail l op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvLog Q ev rec tail l z).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(xinv_phraseLog Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem swap_dispatch_packetLog {F}(Q:state 64 F) b(s t:state 64 F) root stack ev rec tail l r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvLog Q ev rec tail l x).
change(P t).
refine(swap_dispatch_invariant_mem ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvLog_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx & _) & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx & Px & Plx & Lx) & Sq) E.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(swap_positions_memory x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold outside_interval;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,gas_cell x ev 8=panSem.Word b1 ->gas_cell x ev 232=panSem.Word c1 ->
(forall l',gas_cell x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py & Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+ unfold gas_cell in *;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.

Theorem swap_byte_packetLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail l b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvLog Q ev rec tail l z)
by(intros z r Run Good;exact(swap_dispatch_packetLog Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Lemma xinv_positionsLog {F}(Q:state 64 F)(x y:state 64 F) root stack ev rec tail l i j sp rv:
nested_frames root stack ((ev,rec)::tail) ->mapped x ->has_word x(strlit "i")i ->has_word x(strlit "j")j ->
gas_cell x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvLog Q ev rec tail l x ->
evaluate(function_body guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvLog Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0 & Sq) E;split;[exact(xinv_positions x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx & Px & Plx & Lx).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
assert(Bk:forall b1 c1,gas_cell x ev 8=panSem.Word b1 ->gas_cell x ev 232=panSem.Word c1 ->
(forall l',gas_cell x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.

Lemma xinv_positionedLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack ((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinvLog Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
xinvLog Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(xinvLog_data Q u(set_locals(locals s)u) root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsLog Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Theorem extended_swap_packetLog {F}(Q:state 64 F) exchange(s t:state 64 F) root stack ev rec tail l:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch_mem en z _ _ _ (xinvLog Q ev rec tail l) r Route Look eq_refl M
(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinvLog Q ev rec tail l entry)by exact Live.
destruct exchange;
[refine(op_exchange_preserves_mem ev rec (xinvLog Q ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)|
refine(op_swapn_preserves_mem ev rec (xinvLog Q ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x (w:xinvLog Q ev rec tail l x)=>proj1(proj1(proj1 w)))
|exact(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedLog Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

(* Every placed (extended bank) opcode keeps xinvLog. *)
Theorem xinv_extended_bank_byteLog {F}(Q:state 64 F)(s t:state 64 F) root stack ev rec tail l hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvLog Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_packetLog Q false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(extended_swap_packetLog Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetLog Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(xinv_push_byteLog Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
* exact(xinv_static_byteLog Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Qz22c3.

Module Qz22c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1957 Qz1ef9 Qz22c1 Qz21ae Qz21ad Qz205e Qz205f Qz22c3 Qzd4 Qz17c Qz189e Qz1899 Qz189f Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1374 Qz2c Qz2ac Qz10 Qz15af Qz1afe Qz1afd Qz1377 Qz5 Qzc Qz159.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Import Qz1b9 Qz8c Qz21dd Qz1f3a Qze97 Qze99 Qz6a5 Qzc08 Qz670 Qz4a Qz54.

Lemma damage_changes_heap {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x hp ->mark_damage x y tx ->
exists a,w2n a+8<=w2n hp /\memory y a<>memory x a.
Proof.
intros(top & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & End & _)
Ptr (spec & old & r & stop & broken & Kind & Hp & Slot & ((Low & Width & Stride & Rep) & _) & _ & _ & _ & _ & _ & Damage).
unfold heap_ptr_at in Ptr,H,Hp;rewrite Ptr in H,Hp;injection H as <-;injection Hp as <-.
destruct Damage as[Cell|(base & len & a & Seg & (Lo & Hi) & Diff)].
- exists(tx+n2w(record_offset spec))%w;split;[|exact Cell].
assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exists a;split;[|exact Diff].
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Low Stride base len Seg)as(_ & _ & Bound);lia.
Qed.

Definition unpriced_damage {F}(x y:state 64 F):Prop:=
exists j,source_work statement_steps frame_iteration x=Some j /\
(cleanup_step x y j \/exists pc (op:word 8),
eval x(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection x)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
~priced_stack_at (frame_call_state(before_selection x)pc) op).

Lemma damage_unpriced {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf address lo:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_iteration,s)=(None,t) ->mark_damage s t tx ->unpriced_damage s t.
Proof.
intros M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & _) & _) R Run Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(source_work_total statement_steps frame_iteration s)as(j & W).
exists j;split;[exact W|].
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(pc & u & op & k & Pc & Fetch & Call & Grade & End & Cost)];[now left|].
right;exists pc,op;refine(conj Pc(conj Fetch _));intro Priced.
pose proof R as(hp & _ & _ & _ & H & _ & Max & _).
destruct(damage_changes_heap s t _ _ _ _ _ _ _ _ _ _ _ _ hp R H Bad)as(a & Limit & Diff).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec (proj1 Xs))as Low.
destruct(priced_dispatch_footprint (frame_call_state(before_selection s)pc) u ev rec hp op
Priced Fetch M Fr Low Gap(proj1(proj1 Xs)) H Max Call)as(_ & _ & Keep).
apply Diff;rewrite(f_equal memory End:memory t=memory u);exact(Keep a Limit).
Qed.
End Qz22c4.

Module Qz22c5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cfd Qzd4 Qz189e Qz188a Qz1a9 Qz4a Qzde Qz8b1 Qz18 Qz2c Qz15af Qz5 Qz1fc5 Qz15ac.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.



Lemma short_target_words {F}(en out:state 64 F)ev rec (op:word 8):
(early_dispatch_exit en op \/short_stack_at en op) ->
eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state en ev rec ->
evaluate(frame_dispatch_call,en)=(None,out) ->
active_child out ev /\gas_cell out ev 112=gas_cell en ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
Proof.
intros Short Fetch M Fe Gap Sx Call.
destruct(short_keeps_headers en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(_ & Cells).
assert(Bank:bank_words en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold active_child in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(short_operand_dispatch_bank en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
destruct Fe as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[exact(proj1(proj1 Wo))|split].
- unfold gas_cell;apply Cells;split.
+ intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
+ rewrite Off by lia;lia.
+ intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
+ intro E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros a High;apply Obs;split;[right;exact High|].
intro E;subst a;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz22c5.

Module Qz22c6.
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
Import Qz1867 Qz1c5e Qz1af5 Qz2090 Qz1b08 Qz3c9 Qz1899 Qz189f Qz1a9 Qz4a Qz1376 Qz152b Qz18 Qz1374 Qz2c Qz136c Qz188c Qz136f Qz81 Qz1981 Qz1377 Qz5 Qz670 Qz1e Qz1895 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.

Lemma log_arith_checks (op:word 8):read_arithmetic op ->
division_dispatch_check2(w2w op)=true /\priced_arithmetic_byte(w2w op)=true.
Proof.
unfold w2w;intros [[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];vm_compute;split;reflexivity.
Qed.

Theorem arith_owned input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->division_dispatch_check2 op=true ->priced_arithmetic_byte op=true ->
eval a frame_opcode_fetch=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->evaluate(frame_dispatch_call,a)=(None,out) ->forall x,owned_packet_cell a ev x ->memory out x=memory a x.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(initialized_dispatch_after_digits input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
rewrite Bs in B;injection B as <-.
change(w2n heap_limit)with scratchStart in Hi.

pose proof Ps as(Act & Tl & _).
destruct(arith_interval_dispatch2 input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
(* relocated heap words lie above the workspace *)
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n ws+640<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:kept_class ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(arith_dispatch_cell2 input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
End Qz22c6.

Module Qz22c7.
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
Import Qz1c5e Qz22c6 Qz21dd Qz2090 Qz21f8 Qzd4 Qz1edc Qz3c9 Qz1899 Qz189f Qz1a9 Qz4a Qz8b1 Qz152b Qz1374 Qz2c Qz81 Qze99 Qze97 Qz5 Qz1e Qz1895 Qz6a5 Qz159 Qz129f Qz8c5 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition call_fields_kept (s t:S) (ev bs:word 64):Prop:=
active_child t ev /\
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
(forall a,a=(ev+n2w 112)%w \/w2n ev+280<=w2n a ->memory t a=memory s a).

Lemma arithmetic_call_fields input ctxt s0 k (s t:S) root stack ev rec tail l (op:word 8) bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=scratchStart ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->
call_fields_kept s t ev bs.
Proof.
intros D start Site Read Fetch Bs Low N Live Call.
destruct(log_arith_checks op Read)as(Check & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(proj1 Live)as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Rec.
destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(bsg & ws & Bsg & W & Fit).
rewrite Bs in Bsg;injection Bsg as <-.
destruct(arith_interval_dispatch2 input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fe Rec Gap(proj1 Sx)W Call)as((New & _) & _ & Keep).
split;[exact New|split;[intros hp _ Max a Lo Hi;change(w2n heap_limit)with scratchStart in Max;apply Keep;lia|]].
intros x At.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(arith_dispatch_cell2 input ctxt s0 k s t ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj _ eq_refl))Call).
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia.
Qed.

Lemma call_fields_later (s t:S) ev bs tx:
w2n bs<=w2n tx ->call_fields_kept s t ev bs ->call_fields_kept s t ev tx.
Proof.
intros Le (Act & Low & High);split;[exact Act|split;[|exact High]].
intros h H Max a L U;exact(Low h H Max a (N.le_trans _ _ _ Le L) U).
Qed.

Lemma kept_call_fields_safe (s t:S) ev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->active_child s ev ->call_fields_kept s t ev tx ->
(located_target s msg bs ->located_target t msg bs) /\~mark_damage s t tx.
Proof.
intros(top & _ & _ & _ & H & _ & Max & BT & Tx & Fence & Msg & End & _) Order Ev (New & Low & High).
specialize(Low top H Max).
split.
- intros Located child Act.
unfold active_child in Act,New;rewrite New in Act;injection Act as <-.
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr;unfold gas_cell;rewrite High by now left.
refine(conj Slot(conj _(conj Key Place))).
destruct Place as[->|Above];[rewrite Low by(rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia)|rewrite High by now right];exact Field.
- intros(spec & hp & r & stop & broken & Kind & Hp & Slot & (Ready & _) & _ & _ & _ & _ & _ & Damage).
unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
destruct Damage as[Cell|(base & len & a & Seg & (Lo & Hi) & Diff)].
+ assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia.
+ assert(Mem:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Order spec _ Mem Slot)as Floor.
pose proof(reusable_segment_above_address s top r base len Ready Seg)as Bound.
destruct Ready as(Base & _ & Stride & Rep).
destruct(reusable_table_contents_segments s top _ _ _ _ Rep Base Stride base len Seg)as(_ & _ & Upper).
apply Diff;apply Low;lia.
Qed.
End Qz22c7.

Module Qz22c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ab1 Qz22c7 Qz2085 Qz205b Qz1b10 Qz3c9 Qz189f Qz1a9 Qz4a Qz23 Qz1aff Qz18 Qz1374 Qz2c Qz81 Qz1981 Qz5 Qz1e Qz1895 Qz1b71 Qz4f.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma lookup_call_fields input ctxt s0 k (s t:S) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->(op=64 \/op=92) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first((ev,rec)::tail) ->packet_prefix_owned s bs tx msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_fields_kept s t ev tx.
Proof.
intros D start Site Test Fetch M N Live Chain Prefix Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1 Live)as Sx.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(lookup_effects input ctxt s0 k s t ev rec op bs tx msg fence first D Site Test Fetch M Fe Gap Sx Prefix Call)
as((Ok1 & Ok2) & _ & _ & Low).
split.
- destruct Test as[->| ->].
+ pose proof(anc_xinv input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity) Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
+ pose proof(tload_xinv input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
- split;[intros hp Ptr _ a L U;apply(Low hp Ptr);[lia|exact U|right;lia]|].
pose proof Prefix as(P & (h & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & _) & _).
change(w2n heap_limit)with scratchStart in Hi.
intros x At.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia. }
destruct Test as[->| ->].
+ exact(anc_dispatch_cell start s t ev rec x bs (n2w 64) M0 Site ancestor_byte_checked Fetch Fe Gap Cls Hd Bs ltac:(lia) ltac:(right;lia) Cell Call).
+ exact(tload_dispatch_cell input ctxt s0 k s t ev rec x D Site Fetch M Fe Gap Cls Hd ltac:(lia) Cell Call).
Qed.
End Qz22c8.

Module Qz22c9.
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
Import Qz1ef9 Qz1682 Qz22c1 Qz21ad Qz1f39 Qz1b10 Qz1b08 Qz17c Qz3c9 Qz1899 Qz189f Qz1a9 Qz4a Qz1376 Qz8b1 Qzd52 Qz1aff Qz18 Qz1374 Qz2c Qz4b7 Qz1b1e Qz188c Qz5 Qz1895 Qz159 Qz136c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.


Import ListNotations.

Definition packet_cell_frame {F}(a out:state 64 F)ev rec:=
forall x,kept_class ev rec x ->handler_outside ev rec x ->w2n rec<=w2n x ->
x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x) ->
cellP a ev rec x(memory a x) ->memory out x=memory a x.

Lemma packet_cells_preserved {F}(a out:state 64 F) root stack ev rec tail l hp:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
heap_ptr_at a hp ->packet_cell_frame a out ev rec ->
(forall x,owned_packet_cell a ev x ->w2n x+8<=w2n hp ->memory out x=memory a x) ->
forall x,owned_packet_cell a ev x ->memory out x=memory a x.
Proof.
intros N Live Hp Cells Wint.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Ps as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X];[exact(Wint x A X)|].
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(Cells x Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out (conj Sx(conj(Ba x Bm)eq_refl))).
Qed.

Lemma log_memory_step {F}(start a out:state 64 F) root stack ev rec tail l op
bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
eval a frame_opcode_fetch=Some(ValWord op) ->evaluate(frame_dispatch_call,a)=(None,out) ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head a bs pl rows n bo arr tx log buf address msg fence first lo ->
counter_route op=true ->active_child out ev ->
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall x,w2n x+8<=scratchStart ->memory out x=memory a x) ->
packet_cell_frame a out ev rec ->
log_packet_head out bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After M N Live Fetch Call (ws & item & L & _ & _ & _ & _ & (Cache & _) & _) Head Check Active Keys Wint Cells.
pose proof Cache as(hp & Hp & Al & Hi & _).
change(w2n hp<=scratchStart)in Hi.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Ps as(Act & Tl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(log_packet_heap_step a out ev rec hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head
(proj1(proj1 Sx)) Active Act _ _ (dispatch_counter_frame a out _ M Fetch Check Call)
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Call)
(ex_intro _ ws(ex_intro _ item Cache)) Before After).
2:{ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(clear;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|intros x I;apply Wint;lia]. }
apply(packet_cells_preserved a out root stack ev rec tail l hp N Live Hp Cells).
intros x _ Bound;apply Wint;lia.
Qed.
End Qz22c9.

Module Qz22ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz1682 Qz22c9 Qz20c4 Qz208d Qz208a Qz1b25 Qz188a Qz1a9 Qzde Qz127b Qz1be4 Qz1be3 Qz18 Qz1bbe Qz2c Qz1ac2 Qz81 Qz5 Qz1e Qz1bb6 Qz1b1c Qz63.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Import ListNotations.

Lemma log_range_cells input ctxt s0 k (s t:state 64 HostMemory.HostMemory) v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call s ->read_memory_code s v ->
~(v=81 \/exists rev,v=output_byte rev) ->Qz1be3.keccak_ready s ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->
counter_route(n2w v)=true /\packet_cell_frame s t ev rec.
Proof.
intros Decl Site Kind Other Kready M A X Buf Fetch Fr Lo Gap Call.
split.
{ destruct Kind as[->|[(Copy & _)|[Eq|[Rev|(Store & _)]]]].
- apply copy_counters;clear;cbn;tauto.
- apply copy_counters;clear - Copy;cbn;intuition congruence.
- exfalso;apply Other;now left.
- exfalso;apply Other;now right.
- destruct Store as[->| ->];[exact(store_counters true)|exact(store_counters false)]. }
pose proof(proj1 X)as St;pose proof(proj1 St)as E.
intros x Cls Out Rx N32 N40 _ Cp.
destruct Kind as[->|Kind].
- exact(keccak_dispatch_cell input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy & Ready)|Kind].
+ destruct(copy_cells s ev Buf A(Ready ev E))as(Lc & Gc & GM & Al & Roof).
destruct Copy as[->|[->|[->| ->]]].
* exact(copy_dispatch_cell input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
* exact(copy_dispatch_cell input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
* exact(rdc_dispatch_cell input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
* exact(mcopy_dispatch_cell input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+ destruct Kind as[Eq|[Rev|(Store & Check)]].
* exfalso;apply Other;now left.
* exfalso;apply Other;now right.
* destruct(checked_store_fields s ev rec Fr St Buf(Check ev E))as(cur & gas & Lc & Gc & GM & Al & Roof).
destruct Store as[->| ->].
-- exact(wide_store_dispatch_cell s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(byte_store_dispatch_cell s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
End Qz22ca.

Module Qz22cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz22c7 Qz22c9 Qz22ca Qz20c4 Qz450 Qz3c9 Qz1899 Qz188a Qz44f Qz1a9 Qz4a Qzde Qz127b Qz23 Qz2065 Qz18 Qz1b11 Qz2c Qz4b7 Qz1b1e Qz1ac2 Qz81 Qz5 Qz1e Qz1895 Qz159 Qz63 Qz4f.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma memory_call_fields input ctxt s0 k (s t:S) ev rec (op:word 8) (bs hp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->read_memory_code s (w2n op) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->mapped s ->guest_arenas s ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
call_fields_kept s t ev bs.
Proof.
intros D start Site Read Fetch Ptr Max Low M Arena Buf Fe Gap Sx Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(keccak_ready_at_dispatch start s M0 (declaration_base guestAst _ s0 D) Site)as KR.
pose proof(executing_stack_floor s ev rec Sx)as Rec.
assert(Cells:packet_cell_frame s t ev rec).
{ destruct(classic(w2n op=81 \/exists rev,w2n op=output_byte rev))as[Basic|Other].
2:{ exact(proj2(log_range_cells input ctxt s0 k s t (w2n op) ev rec D Site Read Other KR M Arena Sx Buf Fetch Fe Rec Gap Call)). }
change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Basic as[Eq|(rev & Eq)];rewrite Eq in Fetch.
- intros a Cls Hd Ra N32 N40 _ Cell.
exact(mload_dispatch_cell s t ev rec a Fetch M Fe Gap Cls Hd Ra N32 N40 Buf Arena Cell Call).
- intros a Cls Hd Ra N32 N40 Out Cell.
exact(output_dispatch_cell input ctxt s0 k s t rev ev rec a D Site Fetch M Fe Gap Cls Hd Ra N32 N40 Out Buf Arena Cell Call). }
destruct(memory_read_interval input ctxt s0 k s t (w2n op) ev rec hp D Site Read KR M Arena Sx Buf Fetch Fe Rec Gap Ptr Max Call)as(St1 & _ & Mem).
split;[exact(proj1 St1)|split].
- intros h H _ a L U;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;apply Mem;lia.
- intros x At.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(Cells x Cls Hd ltac:(lia) (Ne 32 ltac:(lia) ltac:(lia)) (Ne 40 ltac:(lia) ltac:(lia)) _ (conj Sx(conj _ eq_refl))).
+ intros i I;unfold outside_interval;cbn[five_out List.In]in I;lia.
+ intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia.
Qed.
End Qz22cb.

Module Qz22cc.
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
Import BBCopy Qz20ab Qz20ae Qz20b1 Qz1f47 Qzd4 Qz189f Qzd7b Qz1a9 Qz4a Qz8b1 Qz127b Qz1321 Qz18 Qz1374 Qz2c Qz81 Qz54 Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma log_field_frame (start s u t:S) root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,u) ->state_frame t=state_frame u ->
active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) /\
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End.
pose proof X as(((Ev & _) & _) & (Act & _) & _ & L).
pose proof(reserved_log_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L Res Lay)as Storage.
destruct(copy_cells s ev Buf Arena (Copy ev Ev))as(H32 & H64 & Gas & Align & _).
destruct(log_protected_dispatch start s u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms Nest X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as((New & _) & _ & _ & Keep & Slots & _).
assert(Mem:memory t=memory u)by exact(f_equal (@memory _ _) End).
split;[change(active_child (state_frame t) ev);rewrite End;exact New|].
split;[unfold gas_cell;rewrite Mem;exact(Slots 112 (or_introl eq_refl))|].
split;[|rewrite Mem;exact Keep].
intros a Above;rewrite Mem.
destruct(log_meter_dispatch start s u root stack ev rec tail l op _ _
M Site Range Fetch Ms Nest X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as((_ & High) & _).
apply High;split;[now right|].
destruct(nested_frame_geometry _ _ _ Nest)as((_ & Gap & _) & _).
intro Eq;rewrite Eq,frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qz22cc.

Module Qz22cd.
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
Import BBCopy Qz22cc Qz21dd Qz1f47 Qz21f8 Qzd4 Qz189f Qz1a9 Qz4a Qz8b1 Qz127b Qz18 Qz1374 Qz2c Qz81 Qz54 Qzed2 Qze97 Qz5 Qz670 Qz1e Qz6a5 Qzd60 Qz8c5 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma log_damage_safe (start s u t:S) root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,u) ->state_frame t=state_frame u ->
(located_target s msg bs ->located_target t msg bs) /\~mark_damage s t tx.
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy (hp & old & fresh & warm & Lay) Res Call End.
pose proof(proj1(proj1(proj1 X)))as Ev.
destruct(log_field_frame start s u t root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first
M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End)as(New & Slots & High & Keep).
destruct Lay as(Ptr & _ & _ & _ & Fit & FM & Top & Bound & _ & _ & _ & Tx & _ & Group & _).
split.
- intros Located child Active.
unfold active_child in Active,New;rewrite New in Active;injection Active as <-.
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr;refine(conj (eq_trans Slots Slot)(conj _(conj Key Place))).
unfold gas_cell;destruct Place as[->|Above].
+ rewrite Keep;[exact Field|right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ rewrite High by exact Above;exact Field.
- intros(spec & h & r & stop & broken & Kind & H & Slot & (Ready & _) & _ & _ & _ & _ & _ & Damage).
destruct Damage as[Cell|(base & len & a & Seg & W & Diff)].
+ assert(Small:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold gas_cell;apply Keep;right;left;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & row & post & Eq & Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Field;rewrite Slot in Field;injection Field as Same.
pose proof(reusable_address_unique s h hp r row Ready (proj1(proj1 Group row InRow)) Same)as Id;subst row.
apply Diff;apply Keep;right;right;right;exists r,base,len;auto.
Qed.
End Qz22cd.

Module Qz22ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz22c0 Qz22c4 Qz22c5 Qz1afa Qz81 Qz1e Qz1b9 Qz8c Qz205f Qz22c2 Qz22c3 Qz21f8 Qzd4 Qz189e Qz1899 Qz4a Qz1b3 Qz1b0 Qz8b1 Qz18 Qz1374 Qz2c Qz10 Qz15af Qz1afe Qz54 Qze97 Qz5 Qzc.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1b42 Qz205b Qz22c8 Qz208f Qz22cb Qz20c4 Qz127b Qz63 Qz44f Qz4f Qz1a9 Qz2090 Qz22c7 Qz21dd Qz129f.

Import Qz22cd Qz20b3 Qz20b2 BBCopy Qz23 Qz12a3 Qzeed.

Definition residual_call_damage (s t:S):Prop:=
exists j,source_work statement_steps frame_iteration s=Some j /\
(cleanup_step s t j \/ ~cleanup_step s t j /\exists pc (op:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
~priced_stack_at (frame_call_state(before_selection s)pc) op /\
List.In(w2n op)packet_writers /\ ~ (160<=w2n op<=164)).

Lemma classify_call_damage input ctxt s0 k (s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_iteration s ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->w2n sponge_frontier<=w2n bs ->guest_arenas s ->
copy_ready s ->log_ready s bs tx msg fence first ->
(forall v,~packet_range_failure s v) ->
(forall e,active_child s e ->placed_frame_buffer s e) ->
evaluate(frame_iteration,s)=(None,t) ->
((located_target s msg bs /\~located_target t msg bs) \/mark_damage s t tx) ->
unpriced_damage s t ->residual_call_damage s t.
Proof.
intros D start Site M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & Prefix & _)
R Order Sponge Arena Copy Logs Ranges Buf Run Bad (j & W & Cases).
exists j;split;[exact W|].
destruct(classic(cleanup_step s t j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
destruct Cases as[Done|(pc & op & Pc & Fetch & Other)];[contradiction|].
exists pc,op;refine(conj Pc(conj Fetch(conj Other _))).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof R as(hp & _ & _ & _ & Ptr & _ & Max & BT & Tx & Fence & Msg & Bound & Bs & _).
change(w2n heap_limit)with scratchStart in Max.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
assert(NotLog:~(160<=w2n op<=164)).
{ intro Range.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(log_damage_safe start en u t root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log builder msg fence first
M0 Dispatch Range Fetch M Nest Xs (Buf ev Ev) Arena Copy (runtime_message_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl R)
(reserved_log_transfer s en bs tx msg fence first ev eq_refl (Logs ev Ev)) Call End)as(Target & Marks).
destruct Bad as[(Before & After)|Damage];[exact(After(Target Before))|apply Marks].
destruct Damage as(spec & h & r & stop & broken & Kind0 & H & Slot & Tr & Rest).
exists spec,h,r,stop,broken;refine(conj Kind0(conj H(conj Slot(conj _ Rest)))).
exact(truncate_row_segments s en h r Tr eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
split;[|exact NotLog].
apply NNPP;intro Excluded.
assert(Kind:(w2n op=64 \/w2n op=92) \/read_arithmetic op \/read_memory_code s (w2n op)).
{ apply NNPP;intro No.
assert(Case:read_case(w2n op))by(exact(pending_read_byte _ op (fun A=>No(or_intror(or_introl A)))
(fun B=>No(or_introl(or_introl B)))(fun T=>No(or_introl(or_intror T))) Other)).
destruct(memory_partition s _ (fun B=>No(or_intror(or_intror B))) Case)as[Writers|(_ & Fail)].
- exact(Excluded Writers).
- exact(Ranges _ Fail). }
assert(Fields:call_fields_kept en u ev tx).
{ destruct Kind as[Lookup|Rest].
{ exact(lookup_call_fields input ctxt s0 k en u root stack ev rec tail l (w2n op) bs tx msg fence first
D Dispatch Lookup Fetch M Nest Xs (reserved_chain_mg s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (Chain ev rec tail(conj Ev(conj Cur Spill))))
(owned_packet_frame s en _ _ _ _ _ eq_refl Prefix) Call). }
apply(call_fields_later en u ev bs tx ltac:(lia)).
destruct Rest as[Ar|Mem].
- exact(arithmetic_call_fields input ctxt s0 k en u root stack ev rec tail l op bs D
Dispatch Ar Fetch Bs ltac:(lia) Nest Xs Call).
- destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
exact(memory_call_fields input ctxt s0 k en u ev rec op bs hp D Dispatch Mem Fetch Ptr Max Sponge M Arena (Buf ev Ev) Fe Gap (proj1 Xs) Call). }
destruct Fields as(Active & Low & High).
assert(Keep:call_fields_kept s t ev tx).
{ split;[change(active_child (state_frame t) ev);rewrite End;exact Active|].
split.
- intros h H MaxH a L U;rewrite(f_equal memory End:memory t=memory u);exact(Low h H MaxH a L U).
- intros a A;rewrite(f_equal memory End:memory t=memory u);exact(High a A). }
destruct(kept_call_fields_safe s t ev bs pl rows n bo arr tx log builder msg fence first R Order Ev Keep)as(Target & Marks).
destruct Bad as[(Before & After)|Damage];[exact(After(Target Before))|exact(Marks Damage)].
Qed.
End Qz22ce.

Module Qz22cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz1d06 Qz1cfd Qz20ba Qz3 Qz1 Qz2ee Qz3c9 Qz1d05 Qz44f Qz1a9 Qz23 Qz473 Qz1aff Qz1b51 Qzf21 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qz10 Qz81 Qz8b8 Qz54 Qz55 Qz165f Qze3 Qz5 Qz1c5c Qz1e Qzc Qz1895 Qze63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.

Theorem account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
kept_class ev rec addr ->handler_outside ev rec addr ->operand_untouched ev addr ->w2n rec<=w2n addr ->
cellP s ev rec addr(memory s addr) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal (@memory_globals _)Eq) Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct account_charge_checked as(Cc & Ka & Kc).
exact(lookup_tail_cell false input ctxt s0 k _ bal_charge bal_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape (proj1 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct account_charge_checked as(Cc & Ka & Kc).
exact(lookup_tail_cell false input ctxt s0 k _ bal_charge Qz1cfc.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape (proj2 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct (proj2 size_checks) as(Cc & Ka & Kc).
exact(lookup_tail_cell true input ctxt s0 k _ size_charge size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape (proj1 size_checks) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _ (f_equal (@memory_globals _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _ (f_equal (@memory_globals _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qz22cf.

Module Qz22d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cfc Qz20cf Qz22cf Qzd4 Qz3 Qz1899 Qz44f Qz1a9 Qz4a Qz8b1 Qz127b Qz23 Qz18 Qz186f Qzdf7 Qz1374 Qz2c Qz5d5 Qz81 Qz5 Qz1e Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Lemma account_message_frame input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
copy_ready s ->placed_frame_buffer s ev ->guest_arenas s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main Kind Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof Live as(N & J & ((Ev & Cur & Empty & St) & L) & Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Rec.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(copy_cells s ev Buf Arena (Copy ev Ev))as(H32 & _ & _ & Align & _).
assert(Price:exists code,account_opcode code=(n2w op:word 64)).
{ destruct Kind as[->|[->| ->]];[exists ReadBalance|exists ReadHash|exists ReadSize];reflexivity. }
destruct Price as(code & Id).
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Site (surjective_pairing (evaluate(main,sys))) Call))as Low.
destruct(account_dispatch_metered code input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D M Sys Site Time Copy Buf Live Floor U P ltac:(now rewrite Id) Call Low (ex_intro _ _ (conj H32 Align)))as(((New & _) & Obs) & _).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold gas_cell.
refine(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _
D Kind Sys Site U P Time Floor Order N Rec J Ix L _ _ _ _ (conj Sx(conj _ eq_refl)) Fetch Call).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- destruct St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & _).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;rewrite Off by lia;lia.
Qed.
End Qz22d0.

Module Qz22d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy Qz22d0 Qz205f Qz21f8 Qzd4 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b0 Qz8c Qz8b1 Qz127b Qz1aac Qz133e Qz18 Qz2c Qz5d5 Qz10 Qz1b42 Qz1afa Qz81 Qz54 Qze3 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Definition root_account_damage (s t:S) msg:Prop:=
forall j pc (op:word 8),source_work statement_steps frame_iteration s=Some j ->
~cleanup_step s t j ->eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op=49 \/w2n op=63 \/w2n op=59 ->
(exists ev,active_child s ev /\gas_cell s ev 112=panSem.Word msg /\
active_child t ev /\gas_cell t ev 112=panSem.Word msg) /\
gas_cell t msg 32<>gas_cell s msg 32.

Lemma account_target_loss input ctxt s0 k sys lower (s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
guest_arenas s ->copy_ready s ->(forall e,active_child s e ->placed_frame_buffer s e) ->
evaluate(frame_iteration,s)=(None,t) ->
located_target s msg bs ->~located_target t msg bs ->root_account_damage s t msg.
Proof.
intros D start main Sys Site U P Time Floor M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Arena Copy Buf Run Located Bad j pc op W Non Pc Fetch Kind.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(active_child s child)in E';unfold active_child in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D (reached_trans _ _ _ _ _ _ Sys Dispatch) Bs Ts BT ltac:(lia))as Order.
destruct(account_message_frame input ctxt s0 k sys en u (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Sys Dispatch U P Time Floor Order
(conj Nest(conj(conj Xs(conj(reserved_chain_mg s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))(conj(conj(proj1 Live)L)Ix)))
Copy (Buf ev Ev) Arena Fetch Call)as(New & Ptr & High).
assert(Et:active_child t ev)by(change(active_child(state_frame t)ev);rewrite End;exact New).
assert(Keep:gas_cell t ev 112=gas_cell s ev 112)by(unfold gas_cell;rewrite(f_equal memory End:memory t=memory u);exact Ptr).
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
assert(Diff:gas_cell t pm 32<>gas_cell s pm 32).
{ intro Same;apply Bad;intros child Act.
unfold active_child in Act,Et;rewrite Et in Act;injection Act as <-.
exists pm,addr;exact(conj(eq_trans Keep Slot)(conj(eq_trans Same Field)(conj Key Place))). }
destruct Place as[->|Above].
- split;[exists ev;rewrite Keep;auto|exact Diff].
- exfalso;apply Diff;unfold gas_cell;rewrite(f_equal memory End:memory t=memory u);exact(High _ Above).
Qed.
End Qz22d1.

Module Qz22d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz21de Qz22ce Qz21dd Qz205f Qz22be Qz22d1 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b0 Qz8c Qz8b1 Qz1aac Qz133e Qz18 Qz2c Qz5d5 Qz10 Qz1b42 Qz1afa Qz81 Qze3 Qz5 Qz1e Qzc.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).






Definition account_reader_step (s t:S):Prop:=
exists j pc (op:word 8),source_work statement_steps frame_iteration s=Some j /\
~cleanup_step s t j /\eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
(w2n op=49 \/w2n op=63 \/w2n op=59).

Definition other_record_damage (s t:S):Prop:=residual_call_damage s t /\~account_reader_step s t.




Lemma other_target_damage (s t:S) tx msg:
residual_call_damage s t ->root_account_damage s t msg ->
(account_reader_step s t ->call_records s t tx msg) ->other_record_damage s t.
Proof.
intros Res Root Keep;split;[exact Res|intro Hit].
pose proof(proj1(Keep Hit))as Same.
destruct Hit as(j & pc & op & W & Non & Pc & Fetch & Kind).
exact(proj2(Root j pc op W Non Pc Fetch ltac:(tauto))Same).
Qed.

Lemma account_reader_records input ctxt s0 k sys lower (s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_iteration,s)=(None,t) ->
account_reader_step s t ->call_records s t tx msg.
Proof.
intros D start main Sys Site U P Time Floor M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Run (j & pc & op & W & Non & Pc & Fetch & Kind).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(active_child s child)in E';unfold active_child in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D (reached_trans _ _ _ _ _ _ Sys Dispatch) Bs Ts BT ltac:(lia))as Order.
pose proof(account_dispatch_records input ctxt s0 k sys en u (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Sys Dispatch U P Time Floor Order Nest Lo
(conj Xs(conj(reserved_chain_mg s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl))) Ix L Fetch Call)as Effect.
exact(call_records_trans s en t tx msg (call_records_frame s en tx msg eq_refl)
(call_records_trans en u t tx msg (proj2 Effect) (call_records_frame u t tx msg End))).
Qed.
End Qz22d2.

Module Qz22d3.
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
Import Qz221a Qz22b4 Qz3 Qz1 Qz2ee Qz3c9 Qz1a9 Qzde Qz8b1 Qz473 Qz1aff Qz18 Qz2c Qz10 Qz81 Qz54 Qz55 Qz1576 Qz165f Qz5 Qz1c5c Qzc Qze63.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma simple_records_cell_dispatch {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
let Q:=records_effect bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
Q y /\cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->Q out /\active_child out ev /\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x /\cellP x ev rec addr(memory a addr) ->Q y /\cellP y ev rec addr(memory a addr)).
{ intros x y SF (I & St);split;[exact(records_restore bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) SF) St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z /\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(I & ((E & _) & _) & _ & Same).
exact(conj(records_restore bs pl rows n bo arr tx log builder msg fence first a z (set_locals(locals a)z) eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz & ((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv & Keep).
split.
2:{ split.
- unfold active_child;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(records_restore bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(records_low bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+ intros key I;apply Keys;apply in_or_app;now left.
+ intros loc Hi;apply Words;lia.
Qed.
End Qz22d3.

Module Qz22d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze6b Qz1bf1 Qze68 Qzd4 Qz3 Qz1 Qze05 Qz4a Qzde Qz8b1 Qz473 Qz477 Qz18 Qz2c Qze6a Qz81 Qz54 Qz5.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
(* The account read may grow the heap. Pass its resulting invariant to the
   actual stack-push tail, together with the address read from the message. *)
Theorem selfbalance_located_body {F} root (start s t:state 64 F) ev msg target r
(P:state 64 F->Prop):
reached root start (function_body guestFn_op_selfbalance) s ->mapped s ->frame_record ev ->
(w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->gas_cell s ev 112=Word msg ->gas_cell s msg 32=Word target ->
(forall x,P x ->active_child x ev) ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall stmt x y o fuel,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->launch_flow o ->P y) ->
(forall en z v,reached root start (function_body guestFn_get_account) en ->
has_word en (strlit "addr") target ->P en ->
evaluate(function_body guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(function_body guestFn_op_selfbalance,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good || contradiction. }
pose proof(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:gas_cell mid ev 112=Word msg).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid msg 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite (frame_slot_offset ev j) in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:Qz81.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl (Frame mid en eq_refl Lmid) Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl (mapped_preserved _ _ _ _ Body Mm) (Frame z last eq_refl Lz) Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End Qz22d4.

Module Qz22d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1efd Qz221a Qz21bc Qz1d06 Qz2244 Qz22b4 Qz22d4 Qzd4 Qz3 Qz1c1f Qz44f Qz23 Qz1305 Qz1ebf Qz12bc Qz473 Qz1aff Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qz55 Qze3 Qz5 Qz1cf9 Qz1e Qz1895.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_records input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
separated_block_account_key bs target ->
kept_class ev rec addr ->w2n rec<=w2n addr ->
let P:=fun s=>cellP s ev rec addr(memory h addr) /\
records_effect bs pl rows n bo arr tx log builder msg fence first h s /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Cl High P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_located_body body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Cell & Rows & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) F) Cell)|].
split;[exact(records_restore bs pl rows n bo arr tx log builder msg fence first h x y F Rows)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Cell & Rows & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(phrase_cell stmt x y ev rec fuel o addr _ Check Mx Fr Gap Cl Cell Call Flow)|].
split;[exact(records_stack bs pl rows n bo arr tx log builder msg fence first stmt h x y ev rec fuel o Check Mx Fr St Call Flow Rows)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Cell & Rows & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
pose proof(proj2(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L) Floor target Kp Kb Key))as Keep.
split;[exact(high_cell_step en z ev rec addr _ Fr Gap High Cell (proj1(proj1 Jz)) Keep)|].
split.
{ refine(records_trans bs pl rows n bo arr tx log builder msg fence first h en z Rows _).
exact(account_records_effect input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) Floor target Kp Kb Key (proj1 Rows)). }
split.
+ exact Jz.
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.
End Qz22d5.

Module Qz22d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz221a Qz21c2 Qz22d3 Qz22d5 Qzd4 Qz3 Qz3c9 Qz44f Qz1a9 Qz4a Qz8b1 Qz23 Qz1aff Qz1b51 Qzf21 Qz18 Qzdf7 Qz1374 Qz12fe Qz2ac Qz5d5 Qz81 Qz55 Qze3 Qz5 Qz1e Qz1895.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
target_location s ev msg bs ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t x=memory s x.
Proof.
intros D start main body Sys At U V Time Floor Order N (cm & target & C & Target & TK & Place) Lo J Ix L Fetch Call x Where.
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Top & _ & _ & _ & Msg & Bound & _).
change(w2n hp<=scratchStart)in Top;lia. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof(proj1(proj1 J))as Sx.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
refine(simple_records_cell_dispatch main sys s t ev rec 71 x bs pl rows n bo arr tx log builder msg fence first (or_introl eq_refl) At Fetch Ms Fr Gap Lo Hd _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(records_frame bs pl rows n bo arr tx log builder msg fence first h h (proj1 Lh) eq_refl)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
assert(Chx:cellP h ev rec x(memory h x))by(rewrite Mem;exact(cellP_data s h ev rec x _ (f_equal (@memory_globals _) Eq) Cell)).
destruct(selfbalance_records input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b x
D Sys Site U V Time Floor Order N Lim Ch Th TK Cls ltac:(lia)
(conj Chx (conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))) Run Good)as(Cy & By & Jy & _).
rewrite Mem in Cy.
exact(conj (records_trans bs pl rows n bo arr tx log builder msg fence first s h y (records_frame bs pl rows n bo arr tx log builder msg fence first s h (proj1 L) Eq) By) Cy).
Qed.
End Qz22d6.

Module Qz22d7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz21bc Qz1c35 Qz1839 Qz8b7 Qzd4 Qz3 Qz1b0b Qz1 Qz1664 Qz1386 Qz184e Qz4a Qzd52 Qzdcd Qz1ba Qz18 Qzdf2 Qz2ac Qzd5d Qz81 Qz54 Qzed2 Qz1c2f Qz1834 Qz1c36 Qzdd3 Qz11ab Qz12cb Qz1828 Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz6a5 Qz159 Qzeed Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma beacon_runtime_frame_only {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Eq Rt.
apply(runtime_tables_heap_frame s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(state_frame t)a=memory s a);now rewrite Eq.
Qed.

Lemma transient_region_entry {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns log journal_bytes ->
owner_hist s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->gas_cell s tx 64=Word tab ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
runtime_tables_owning en bs tx msg fence first owns /\heap_ptr_at en top /\gas_cell en tx 64=Word tab /\exists r,table_address r=tab /\truncate_row en top r.
Proof.
intros M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(reserved_tables_across_journal s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be (fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r & Sr & Tr & Far & _).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(truncate_row_raise_bound en hp top r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia.
Qed.

Theorem transient_journal_regions {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached Qz1e.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz1e.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->preserves_regions s t bs tx msg fence first.
Proof.
intros Ms (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After Slot T K Cases extra Rt.
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:runtime_tables_owning s bs tx msg fence first owns)by exact(combine_runtime_regions s bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(Own:owns log journal_bytes)by(right;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
assert(Buf:owns (block_key_address bs) 64)by(right;left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity).
destruct(undo_tables en fin bs tx msg fence first (Build_record_table 64 52 56 8) tab (block_key_address bs) value rv owns
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (transient_undo_key en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)
Se Te Ke Ve Ev)as(Pfin & _).
exact(beacon_runtime_frame_only fin t bs tx msg fence first owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(reserved_tables_across_journal s t bs tx msg fence first hp hp owns log Pair H _ Al (conj(N.le_refl _)Lim) Before After Own _ _ Dom Byte _).
* unfold heap_ptr_at;rewrite Glob;exact H.
* now rewrite Glob.
* now rewrite Glob.
* intros a _ _;now rewrite Mem.
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
apply(beacon_runtime_frame_only fin t bs tx msg fence first owns Ft).
refine(proj1(reserved_linked_delete en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields
(Build_record_table 64 52 56 8) tab rv owns ltac:(intros;now right) Pen ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ Ms AtE) Te Ev _)).
intros _ h q _ ((_ & Field) & _) Ready;change(gas_cell en tx 64=Word(table_address q))in Field;rewrite Se in Field.
assert(q=r)by(apply(reusable_address_unique en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End Qz22d7.

Module Qz22d8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz21de Qz22b7 Qz21df Qz22d7 Qz8b7 Qzd4 Qz3 Qz1 Qz184e Qzd52 Qz18 Qz2ac Qz81 Qzf19 Qz1c36 Qzdd3 Qze97 Qz5 Qz1e Qz8f2 Qz6a5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem transient_journal_records {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached Qz1e.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz1e.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
call_records s t tx msg.
Proof.
intros Ms (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After Slot T K Cases Post.
set(owns:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp next R Pen H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen (runtime_msg_state_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Ft) Post)
ltac:(cbn;auto 10) ltac:(intros spec [->| ->];cbn;lia) Se (path_mapped _ _ _ _ Ms AtE) Te _).
left;exists (block_key_address bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(call_records_data s t tx msg Same Dom Byte).
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp next R Pen H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen (runtime_msg_state_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Ft) Post)
ltac:(cbn;auto 10) ltac:(intros spec [->| ->];cbn;lia) Se (path_mapped _ _ _ _ Ms AtE) Te _).
now right.
Qed.
End Qz22d8.

Module Qz22d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz21de Qz1c32 Qz22d8 Qz1c44 Qz8b7 Qz1 Qz1384 Qz1531 Qz184e Qz11ff Qzd52 Qz18 Qz1024 Qze1 Qz31e Qz1c3b Qz81 Qzf19 Qze97 Qz5 Qz1e Qz8f2 Qz8f Qz14fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem transient_tail_records {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1e.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->call_records u t tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz81.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(call_records_trans u en _ tx msg (call_records_frame u en tx msg eq_refl) _).
refine(call_records_trans en z _ tx msg _ (call_records_frame z (empty_locals(set_locals(locals u)z)) tx msg eq_refl)).
refine(transient_journal_records start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ (runtime_msg_state_frame (empty_locals(set_locals(locals u)z)) z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End Qz22d9.

Module Qz22da.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2ef Qz4f5 Qz1c6 Qz21de Qz227c Qz1c32 Qz1c46 Qz1c25 Qz1c0f Qz22d9 Qz101e Qz8b7 Qz3 Qz1 Qz1262 Qz16a Qz1386 Qz184e Qz1270 Qz11ff Qzd52 Qz18 Qzdf7 Qz67 Qz2ac Qz102a Qz1024 Qz81 Qzf19 Qze3 Qze97 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1530 Qz159 Qz4f.
Import Qz137b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem transient_records {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->call_records e t tx msg.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz11ff.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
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
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
pose proof(key_buffer_records e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W R)as Pair2.
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-call_records _ ?last _ _=>
pose proof(runtime_msg_state_frame last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(call_records_trans e t2 last tx msg _ (call_records_frame t2 last tx msg eq_refl)) end.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(call_records_trans e x2 t2 tx msg Pair2 _).
exact(transient_tail_records start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey Tables2).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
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
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with |-call_records _ ?last _ _=>
pose proof(runtime_msg_state_frame last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(call_records_trans e t4 last tx msg _ (call_records_frame t4 last tx msg eq_refl)) end.
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(call_records_trans e x2 t4 tx msg Pair2 _).
refine(call_records_trans x2 x5 t4 tx msg _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(call_records_heap x2 x5 bs pl rows n bo arr tx log builder msg fence first h RM2 RM5 _ (eq_trans D5 D4') (eq_trans B5 B4) (fun a _=>Keep a)).
unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(transient_tail_records start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz22da.

Module Qz22db.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qze71 Qze6b Qz4f5 Qz221a Qz1d06 Qz21de Qz1f13 Qz1bf8 Qz1cfe Qz1c48 Qz22b4 Qz1c32 Qz1c24 Qz22da Qz1c47 Qz1c27 Qz1f2c Qz1c26 Qz8b7 Qzd4 Qz3 Qz2b5 Qz1387 Qz184e Qz4a Qzde Qz1c23 Qz11ff Qzd52 Qz473 Qz1aff Qz1019 Qz18 Qzdf7 Qz1aee Qze89 Qz2ac Qz123e Qz1024 Qz81 Qz55 Qz1483 Qz1701 Qze3 Qz5 Qz670 Qz1238 Qz1010 Qz1e Qz1577 Qz1895 Qz8f2 Qz6ac Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem tstore_records {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
scratchStart<=w2n rec ->(kept_class ev rec addr /\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
records_effect bs pl rows n bo arr tx log builder msg fence first h t /\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\records_effect bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ exact(records_operand bs pl rows n bo arr tx log builder msg fence first h x y
(conj(f_equal snd E)(conj D(conj B (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x))))) PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
pose proof(records_frame bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj Id(conj (fun _ _=>eq_refl) Live))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj (proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(records_low bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap (proj1 Clear) site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ pose proof(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)
as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(proj1 PairX)as(top & _ & _ & _ & Ptr & _).
refine(records_trans bs pl rows n bo arr tx log builder msg fence first h x z PairX
(records_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (proj1 PairX) RMz Ptr D B _)).
intros;apply Words;right;lia.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(high_cell_step x z ev rec addr _ Fr Gap (proj2 Clear) Current
(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current)) High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(high_cell_step x z ev rec addr _ Fr Gap (proj2 Clear) Current
(executing_stack_high_keys x z ev rec Fr Gap (transient_frame_keys x z args b ls rt o C En Body) High (proj1 Current)) High)as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz1238.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(records_trans bs pl rows n bo arr tx log builder msg fence first h x z PairX (conj RMz _)).
refine(call_records_trans x en z tx msg (call_records_frame x en tx msg eq_refl) _).
exact(transient_records start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qz22db.

Module Qz22dc.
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
Import Qz221a Qz22d3 Qz1c32 Qz22db Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz3c9 Qz1889 Qz138b Qz152d Qz1529 Qz1527 Qz1387 Qz1528 Qz184e Qz1a9 Qz4a Qzde Qz8b1 Qz152c Qz1aac Qzd52 Qz138f Qz1aff Qz18 Qz2c Qz2ac Qz5d5 Qze93 Qze1 Qz8c7 Qz81 Qz55 Qze3 Qz138e Qz5 Qz1e Qz1895 Qz6a5 Qz129f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(kept_class ev rec addr /\w2n rec<=w2n addr) ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(simple_records_cell_dispatch main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys (function_body guestFn_op_tstore)h)in Hit.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _)Eq) Cell)).
destruct(tstore_records start h y bs pl rows n bo arr tx first log (n2w 0) address buf msg fence first lo items ev rec kb r addr
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Kbuf) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
exact(records_trans bs pl rows n bo arr tx log builder msg fence first s h y
(records_frame bs pl rows n bo arr tx log builder msg fence first s h R Eq) Reg).
Qed.

Theorem tstore_message_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_words s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t x=memory s x.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call x Where.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(tstore_dispatch_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo (proj1 Sx) Fields Rows Fetch Call (conj Cls RxBound) Hd Cell).
Qed.
End Qz22dc.

Module Qz22dd.
Import Qze2e.
Import Qz2ac Qz15af Qz208f.
Import Qz2277 Qz1f47 Qz20b3 Qz181e.
Import Qz1f3a Qz22a5 Qz182c Qz184b.
Import Qz22ac Qz1f39 Qz21a8 Qz1765 Qz1631 Qz138d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy Qz21de Qz22b3 Qz22bf Qz22ce Qz21dd Qz22d2 Qz205f Qz22d6 Qz1c32 Qz21f8 Qz22dc Qz8b7 Qzd4 Qz3 Qz450 Qz44f Qz184e Qz1a9 Qz1b9 Qz1b3 Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz1aac Qzd52 Qz133e Qz1b51 Qz18 Qz1374 Qz2c Qz5d5 Qz10 Qz1b42 Qz1afa Qz81 Qz54 Qze3 Qz5 Qz1e Qzc Qz8f2 Qz129f Qz63.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).






Definition record_storage_context (s:S)bs pl rows n bo arr tx log buf (address:word 64) msg fence first:Prop:=
exists head cell dir floor packet stop,
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s /\
w2n log<=w2n bo /\w2n bo+88<=w2n arr /\w2n log<=floor /\w2n tx+72<=w2n address.

Definition protected_record_step (s t:S):Prop:=
exists j pc (op:word 8),source_work statement_steps frame_iteration s=Some j /\
~cleanup_step s t j /\eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255).

Lemma protected_record_preservation input ctxt s0 k sys lower (s t:S)bs pl rows n bo arr tx log msg fence first buf address lo items kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
guest_arenas s ->copy_ready s ->(forall e,active_child s e ->placed_frame_buffer s e) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
message_warm_order s msg ->remaining_links s tx ->
(forall e,active_child s e ->reserved_log s bs tx msg fence first e) ->
evaluate(frame_iteration,s)=(None,t) ->
located_target s msg bs ->protected_record_step s t ->call_records s t tx msg /\located_target t msg bs.
Proof.
intros D start main builder Sys Site U P Time Floor M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Arena Copy Buf KeyGap After Fields Rows SP Nib Kpl PL Kglobal Layout Context85 Warm Marks ResLog Run Located (j & pc & op & W & Non & Pc & Fetch & Kind).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(active_child s child)in E';unfold active_child in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D (reached_trans _ _ _ _ _ _ Sys Dispatch) Bs Ts BT ltac:(lia))as Order.
change(eval en frame_opcode_fetch=Some(ValWord(n2w (w2n op))))in Fetch.
assert(J:rj_inv en ev rec tail l bs tx msg fence first en).
{ exact(conj Xs(conj(reserved_chain_mg s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl))). }
assert(Both:call_records en u tx msg /\active_child u ev /\gas_cell u ev 112=gas_cell en ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory u x=memory en x)).
{ destruct Kind as[Kind|[Kind|[Kind|[Kind|[Kind|Kind]]]]];rewrite Kind in Fetch.
- pose proof(selfbalance_dispatch_records input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Dispatch U P Time Floor Order Nest (Located ev Ev) Lo J Ix L Fetch Call)as Effect.
destruct(Effect _ (or_introl eq_refl))as((_ & Records) & Act & Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x (or_intror Above))))))).
- split.
+ exact(proj2(extcopy_dispatch_records input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy (Buf ev Ev) Sys Dispatch U P Time Floor Order Nest Lo J Ix L Fetch Call)).
+ exact(copy_message_frame input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D KeyGap After Sys Dispatch U P Time Floor Order (conj Nest(conj J(conj(conj(proj1 Live)L)Ix)))
Copy (Buf ev Ev) Arena Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(rows_frame_step s en bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(pose proof(proj1 Order);lia) After eq_refl Rows)as Ren.
pose proof(tstore_message_records input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M0 (Qz450.declaration_base guestAst _ s0 D) Sys Dispatch Cut U P After Fe Gap Lo (proj1 Xs) Fields Ren Fetch Call)as Effect.
destruct(Effect _ (or_introl eq_refl))as((_ & Records) & Act & Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x (or_intror Above))))))).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(copy_cells s ev (Buf ev Ev) Arena (Copy ev Ev))as(Len & _ & _ & Mod & _).
exact(sload_message_records input ctxt s0 k lower sys en u bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb
D M0 (Qz450.declaration_base guestAst _ s0 D) Sys Dispatch Time U P SP Nib Kpl PL Fr Sep
(conj Live(ex_intro _ _ (conj Len Mod))) L (proj1 Ix) (Located ev Ev) Fields Warm
(mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Kglobal
(storage_layout_frame start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia) After eq_refl Layout)
Fetch Call).
- destruct Context85 as(head & cell & dir & floor & packet & stop & Gs & O & BA & Low & Older).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(copy_cells s ev (Buf ev Ev) Arena (Copy ev Ev))as(Len & _ & _ & Mod & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ s D Sys Site)as HandlerOrigin.
assert(LocalG:beacon_state s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Gs)(conj(proj1(proj2 Gs))(fun _ _=>eq_refl))). }
exact(sstore_message_records input ctxt s0 k lower sys s en u bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M0 (Qz450.declaration_base guestAst _ s0 D) Sys Dispatch Time U P SP Nib HandlerOrigin Kpl PL Fr Sep
(conj Live(ex_intro _ _ (conj Len Mod))) L (proj1 Ix) (Located ev Ev)
(beacon_state_frame s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl LocalG)
KeyGap After O BA Low Older (mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Kglobal
(storage_layout_frame start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia) After eq_refl Layout)
Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
exact(destruct_message_records input ctxt s0 k main sys en u start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P (path_mapped _ _ _ _ M0 Sys) Dispatch Fetch
(conj Nest(conj J(conj(conj(proj1 Live)L)Ix))) (Located ev Ev) Order Floor Time
(storage_layout_frame start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia) After eq_refl Layout)
(orders_memory msg tx s en eq_refl (conj Warm Fields))
(mark_links_data s en tx eq_refl eq_refl eq_refl Marks)
(reserved_log_transfer s en bs tx msg fence first ev eq_refl (ResLog ev Ev)) Call). }
destruct Both as(Records & Act & Slot & High).
pose proof(call_records_trans s en t tx msg (call_records_frame s en tx msg eq_refl)
(call_records_trans en u t tx msg Records (call_records_frame u t tx msg End)))as R.
split;[exact R|].
assert(Et:active_child t ev)by(change(active_child(state_frame t)ev);rewrite End;exact Act).
intros child Active;unfold active_child in Active,Et;rewrite Et in Active;injection Active as <-.
destruct(Located ev Ev)as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;split;[unfold gas_cell in Slot|-*;rewrite(f_equal memory End:memory t=memory u),Slot;exact Ptr|].
split;[|exact(conj Key Place)].
destruct Place as[->|Above];[rewrite(proj1 R);exact Field|].
unfold gas_cell;rewrite(f_equal memory End:memory t=memory u),(High _ Above);exact Field.
Qed.

(* After removing all local record writers, only a frame boundary or
   a call/create opcode can be responsible for the first lost record. *)
Definition remaining_record_damage (s t:S):Prop:=
exists j,source_work statement_steps frame_iteration s=Some j /\
(cleanup_step s t j \/ ~cleanup_step s t j /\exists pc (op:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
~priced_stack_at (frame_call_state(before_selection s)pc) op /\
(w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250)).

Lemma remaining_record_cases s t:
other_record_damage s t ->~protected_record_step s t ->remaining_record_damage s t.
Proof.
intros ((j & Work & [Clean|(Non & pc & op & Pc & Fetch & Price & Writer & NoLog)]) & NoRead) NoLocal.
- exists j;split;[exact Work|now left].
- exists j;split;[exact Work|right;split;[exact Non|]].
exists pc,op;refine(conj Pc(conj Fetch(conj Price _))).
assert(A:~(w2n op=49 \/w2n op=63 \/w2n op=59)).
{ intro H;apply NoRead;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
assert(B:~(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255)).
{ intro H;apply NoLocal;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
cbn[packet_writers List.In]in Writer;lia.
Qed.
End Qz22dd.

Module Qz22de.
Import Qz2205 Qz21f8 Qz159.
Import Qz21de.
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
Import Qz1af Qz1 Qz205a Qz22dd Qz46c Qz46d Qz3 Qz1b3 Qz1b9 Qz1a9 Qz1b0 Qz1727 Qz325 Qz464 Qz8c Qz8b1 Qzf Qz18 Qz2e5 Qz2c Qz2ac Qz40 Qz15af Qz1c Qz54 Qz1afa Qz81 Qz5 Qz470 Qzc Qz1b4 Qz2e4 Qz1bc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The next loop guard excludes the root exit. Keep the actual epilogue
   and finish_child executions for the return and exception cases. *)
Definition record_pop (s t:S) tx msg bs:Prop:=
exists mid fin ep en z,
reached frame_iteration s frame_finish_select mid /\state_frame mid=state_frame s /\
has_word mid(strlit "done")(n2w 1) /\evaluate(frame_finish_select,mid)=(None,fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\
evaluate(epilogue_call,mid)=(None,ep) /\eval ep kind_test=Some(ValWord(n2w 0)) /\
reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin) /\
state_frame en=state_frame ep /\reached child_arm ep Qz325.finish_body en /\
call_records s en tx msg /\call_records z t tx msg /\
(located_target z msg bs ->located_target t msg bs) /\
((exists rv,evaluate(Qz325.finish_body,en)=(Some(panSem.Return rv),z) /\state_frame fin=state_frame z) \/
(exists exn,evaluate(Qz325.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\
exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame fin=state_frame u)).

Definition record_launch (s t:S):Prop:=
exists pc (op:word 8) u,let en:=frame_call_state(before_selection s)pc in
eval s(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
~priced_stack_at en op /\
(w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250) /\
reached frame_iteration s frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame t=state_frame u.

Theorem record_boundary (s t:S) tx msg bs:
mapped s ->evaluate(frame_iteration,s)=(None,t) ->enters_loop frame_guard t=true ->
(forall mid ep,state_frame mid=state_frame s ->evaluate(epilogue_call,mid)=(None,ep) ->call_records mid ep tx msg) ->
driver_stack_placed t ->
(exists hp,heap_ptr_at t hp /\w2n hp<=scratchStart /\w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
remaining_record_damage s t ->record_pop s t tx msg bs \/record_launch s t.
Proof.
intros M Run Again Restore Stack Heap (j & W & [(mid & fin & k & Select & Done & Frame & Finish & _ & End & _)|
(Non & pc & op & Pc & Fetch & Price & Kind)]).
- left.
pose proof(reached_root frame_iteration s)as Iter.
destruct(step_decl_path _ _ _ _ _ _ _ _ Iter Run)as(x & y & [= <-] & Sq & Body & Final).
destruct(seq_done _ _ _ _ Body)as(m & A & B).
change(evaluate(frame_step_select,before_selection s)=(None,m))in A.
rewrite Select in A;injection A as <-.
change(evaluate(frame_finish_select,mid)=(None,y))in B.
rewrite Finish in B;injection B as <-.
assert(Site:reached frame_iteration s frame_finish_select mid).
{ eapply reached_child;[exact Sq|apply seq_right_run;exact Select]. }
assert(Go:~has_word fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Final in Again;destruct(frame_loop_enter _ Again)as(ww & Test & Pos & _).
pose proof(leave_word s fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Test;rewrite Go in Test;injection Test as <-;contradiction Pos;reflexivity. }
destruct(finish_branches_root mid fin Done Finish)as(ep & _ & Epi & [(Stop & _)|(Test & At & Arm)]);[contradiction|].
pose proof(mapped_preserved _ _ _ _ Epi (path_mapped _ _ _ _ M Site))as Me.
destruct(beacon_child_exit ep fin Me Arm)as(en & z & Same & Visit & Exit).
pose proof(call_records_trans s mid en tx msg (call_records_frame s mid tx msg Frame)
(call_records_trans mid ep en tx msg (Restore mid ep Frame Epi)(call_records_frame ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:call_records z t tx msg /\ (located_target z msg bs ->located_target t msg bs)).
{ destruct Exit as[(v & R & Eq)|(ex & R & h & u & H & Catch & U)].
- apply(record_suffix z t tx msg bs (mapped_preserved _ _ _ _ R Men) Stack Heap).
left;exact(eq_trans End Eq).
- apply(record_suffix z t tx msg bs (mapped_preserved _ _ _ _ R Men) Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj (f_equal (@clock 64 _) Final)
(conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit (conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
- right.
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Clean|(q & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
exists pc,op,u;exact(conj Pc(conj Fetch(conj Price(conj Kind(conj
(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W Non Pc)(conj Call End)))))).
Qed.
End Qz22de.

Module Qz22df.
Import Qz21f7 Qz21f8 Qz21c2 Qz204f Qz3e4 Qz8b1.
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
Import Qz21de Qz1833 Qz2011 Qz1736 Qz2204 Qz2060 Qz205f Qz182c Qz204b Qz22de Qz182f Qz184b Qz21f6 Qz1f3a Qz1838 Qz1f4d Qz8b7 Qzd4 Qz46c Qz325 Qz1bc Qz1b3 Qz31b Qzd52 Qz133e Qz18 Qz2ac Qz81 Qz54 Qzf0d Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64).
(* Both losses are observed on the very same finish_child invocation.
   A message return with the three parent fields keeps the links and
   restores the target of the suspended parent. *)





End Pop.
End Qz22df.

Module Qz22e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz21f7 Qz21c2 Qz21f8 Qz22df Qz1f3a Qz1b65 Qz20b3 Qzf0c Qz54 Qz3d1 Qz3b9 Qzd4 Qz1874 Qz6f6 Qz2e5 Qzf46 Qz1b3 Qzf Qz1b4 Qz8b1.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Each child continuation saves the output window of the next frame up.
   Match adjacent entries, so the record and caller cannot come from
   different levels of the stack. *)
Fixpoint saved_pairs (rec:word 64)(tail:list(word 64*word 64)):list(word 64*word 64):=
match tail with
| []=>[]
| (p,r)::rest=>(rec,p)::saved_pairs r rest
end.

Definition parked_edge (s:S) rec p:Prop:=
exists ev top tail,current_chain s ev top tail /\List.In(rec,p)(saved_pairs top tail).

Section Saved.
Context (bs tx msg fence first:word 64).
Definition saved_callers (s:S):Prop:=
forall rec p,parked_edge s rec p ->
parent_ready s bs tx msg fence first p rec /\target_location s p msg bs.

Lemma seed_saved_callers head n:reflected_potential 1 head=Some n ->
saved_callers(dec_clock(initial_frames head)).
Proof.
intros Meter rec p(ev & top & tail & (A & B & Ch) & Edge).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(dec_clock(initial_frames head))e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.

Lemma saved_frame s t:state_frame t=state_frame s ->saved_callers s ->saved_callers t.
Proof.
intros Frame Keep rec p(ev & top & tail & Chain & Edge).
destruct Chain as(A & B & Ch).
pose proof(f_equal (@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:current_chain s ev top tail)by exact(conj A(conj B(spill_chain_memory t s _ _ _ (eq_sym M) Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L & Out & Res) & Target).
split.
- split;[exact(child_message_links_frame s t p msg M L)|split;[now rewrite M|exact(reserved_log_transfer s t _ _ _ _ _ _ Frame Res)]].
- unfold target_location,gas_cell;rewrite M;exact Target.
Qed.

Definition saved_loss (head:S) (Filter:S->S->Prop) cut (C G:S->Prop):Prop:=
exists x y rec p,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
located_target (dec_clock x) msg bs /\remaining_links (dec_clock x) tx /\
saved_callers(dec_clock x) /\Filter (dec_clock x) y /\parked_edge y rec p /\
~(parent_ready y bs tx msg fence first p rec /\target_location y p msg bs).

Lemma saved_failure y:~saved_callers(dec_clock y) ->
exists rec p,parked_edge y rec p /\
~(parent_ready y bs tx msg fence first p rec /\target_location y p msg bs).
Proof.
intros Bad;apply NNPP;intro None;apply Bad;apply(saved_frame y(dec_clock y)eq_refl).
intros rec p E;apply NNPP;intro Lost;apply None;now exists rec,p.
Qed.



End Saved.
End Qz22e0.

Module Qz22e1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz22e0 Qz21f7 Qz21c2 Qz1f47 Qz182f Qzf0c Qzd4 Qz378 Qz1596 Qz1376 Qz1374 Qzde Qz4a Qzf64 Qz6f5 Qz3d1 Qz3b9 Qz1375.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma saved_position root stack ev top tail rec p:
nested_frames root stack ((ev,top)::tail) ->List.In(rec,p)(saved_pairs top tail) ->
exists prev,List.In(p,prev)tail /\w2n prev+104<=w2n p /\w2n rec+104<=w2n p /\
(rec=top \/w2n ev+280<=w2n rec).
Proof.
revert ev top stack;induction tail as[|(q,r) rest IH];intros ev top stack Nest Edge;[contradiction|].
inversion Nest as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Edge as[E|More].
- injection E as <- <-;exists r;split;[now left|].
inversion Sub;subst. all:split;[assumption|split;[lia|now left]].
- destruct(IH q r stack0 Sub More)as(prev & InP & Fit & Bound & Pos).
destruct(nested_frame_geometry _ _ _ Sub)as((_ & Floor & _) & _).
exists prev;split;[now right|];split;[exact Fit|split;[exact Bound|right;destruct Pos;subst;lia]].
Qed.

(* The log vector may move into the heap. Its header stays above the
   active frame, so we can recover the same reservation at the exit. *)
Lemma parked_log_frame (s t:S) ev p prev bs tx msg fence first:
above_active_frame s t ev ->frame_record p ->w2n ev+280<=w2n prev ->
full_packet s p prev ->preserves_reservations s t bs tx msg fence first ->
reserved_log s bs tx msg fence first p ->reserved_log t bs tx msg fence first p.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Pres R.
specialize(Above l L);change(w2n p+280<=2965299200)in Roof.
assert(High:forall b i,w2n prev<=w2n b ->w2n b+i<=w2n p+280 ->gas_cell t b i=gas_cell s b i).
{ intros b i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros l' a c Slot Ptr Cap Small Low.
rewrite(High p 88 ltac:(lia)ltac:(lia)),L in Slot;injection Slot as <-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Ptr;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
destruct(R l a c L Ptr Cap Small Low)as(Fit & owns & Rt & O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.

Theorem saved_dispatch_frame (s t:S) ev top tail root stack bs tx msg fence first:
current_chain s ev top tail ->current_chain t ev top tail ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
above_active_frame s t ev ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall p,List.In(top,p)(saved_pairs top tail) ->
holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros Cs (At & Bt & Ct) N Full Hi Pres Msg Output Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(chain_determined t ev top _ Ct _ Ch)as Eq;injection Eq as <-.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))
as((Links & Out & R) & pm & addr & Slot & Field & Key & Place).
destruct(saved_position root stack ev top tail rec p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->gas_cell t p i=gas_cell s p i).
{ intros i Small;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+ unfold child_message_links,load_table in Links |- *;unfold gas_cell in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+ split;[|exact(parked_log_frame s t ev p prev bs tx msg fence first Hi Fr Gap (Full p prev I) Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)];apply Hi;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.
End Qz22e1.

Module Qz22e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qzf2b Qz12d4 Qz12d2 Qz12d6 Qzf09 Qz12d5.
Import Qz159b Qz159a Qz159c Qz159e Qz1b9 Qz1b0 Qzf0a Qzf2e.
Lemma suspended_swap_call {F}(s t:state 64 F)ev rec parent item sp r:
mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
suspended_stack_state s ev rec parent ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
exact(suspended_swap_return en u ev rec parent (n2w 0) item sp _ M Fr Fp Gap Above eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem suspended_swap_body {F}(s t:state 64 F)ev rec parent item r:
mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->has_word s(strlit "item")item ->
suspended_stack_state s ev rec parent ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(suspended_phrase_flow _ s x ev rec parent 1 _ (push_charge_checked _) M Fr Fp Gap Above (proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live)) Charge Flow).
- pose proof(suspended_phrase_flow _ s x ev rec parent 1 _ (push_charge_checked _) M Fr Fp Gap Above (proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live)) Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;exact Lx.
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(suspended_swap_call x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Flow).
* pose proof(suspended_swap_call x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Logic.I)as Lu.
exact(suspended_phrase_flow swap_end u t ev rec parent 1 r eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Fp Gap Above (proj1 Lu)(proj1(proj2 Lu))(proj2(proj2 Lu)) Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem suspended_swap_dispatch {F} b (s t:state 64 F)ev rec parent r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
suspended_stack_state s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros Range O M Fr Fp Gap Above Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf09.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(suspended_swap_body en u ev rec parent _ result M Fr Fp Gap Above A Live Body G)as Lu.
exact(stack_state_data u t ev rec parent End Lu).
Qed.

Lemma suspended_dispatch_call {F}(s t:state 64 F)ev rec parent b:
eval s frame_opcode_fetch=Some(ValWord b) ->mapped s ->frame_record ev ->frame_record parent ->
w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
(forall z r,evaluate(dispatcher,dispatch_entry s b)=(r,z) ->finish_or_error r ->suspended_stack_state z ev rec parent) ->
evaluate(frame_dispatch_call,s)=(None,t) ->suspended_stack_state t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Transfer Call;set(en:=dispatch_entry s b)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t b k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(stack_state_data u t ev rec parent (f_equal (@memory_globals _)End)).
exact(suspended_exception entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qz22e2.

Module Qz22e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz3 Qz1594 Qz1591 Qz1a9 Qzde Qz1582 Qz477 Qz18 Qz2c Qz491 Qz5 Qz159b Qz159a Qz22e2 Qz159c.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import SourceSemantics.

Lemma saved_positioned_call {F}(s t:state 64 F)ev rec parent left_arg right_arg i j sp r:
frame_record parent ->w2n ev+280<=w2n parent ->w2n rec+104<=w2n ev ->mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
suspended_stack_state s ev rec parent ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
suspended_stack_state t ev rec parent.
Proof.
intros Fp Above Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
exact(suspended_swap_return en u ev rec parent i j sp v M Fr Fp Gap Above eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.


Theorem saved_exchange {F} exchange(s t:state 64 F) ev rec parent:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
suspended_stack_state s ev rec parent ->evaluate(frame_dispatch_call,s)=(None,t) ->
suspended_stack_state t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Live Call.
refine(suspended_dispatch_call s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>suspended_stack_state x ev rec parent) r Route Look eq_refl M
(fun x y=>stack_state_data x y ev rec parent));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>suspended_stack_state x ev rec parent) _ _ _ _ entry u out M Fr Live Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>suspended_stack_state x ev rec parent) _ _ _ _ entry u out M Fr Live Body Flow)];
first [exact(fun x (w:suspended_stack_state x ev rec parent)=>proj1 w)
|exact(fun x y=>stack_state_data x y ev rec parent)
|exact(fun x y a b i j sp r=>saved_positioned_call x y ev rec parent a b i j sp r Fp Above Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx (St & Bk & Out) E Fw;
exact(suspended_phrase_flow stmt x y ev rec parent fuel rr Checked Mx Fx Fp Gap Above St Bk Out E Fw).
Qed.

Import Qz4f Qz189e Qz159e Qz159b Qz1594 Qzf2e.
Theorem saved_bank_dispatch {F}(s t:state 64 F)ev rec parent hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->frame_record parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
suspended_stack_state s ev rec parent ->evaluate(frame_dispatch_call,s)=(None,t) ->
suspended_stack_state t ev rec parent.
Proof.
intros Check Fetch M Fr Fp Low Gap Above Hp Max Live Call.
apply Bool.orb_true_iff in Check as[Ext|Sw].
- apply Bool.orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(saved_exchange false s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
+ exact(saved_exchange true s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
- apply Bool.orb_true_iff in Sw as[Range|Test].
+ apply Bool.andb_true_iff in Range as(A & B);apply N.leb_le in A,B.
refine(suspended_dispatch_call s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
intros z r E G;exact(suspended_swap_dispatch b (dispatch_entry s(n2w b)) z ev rec parent r
(conj A B) eq_refl M Fr Fp Gap Above Live E G).
+ exact(suspended_placed_byte_frame s t ev rec parent hp b Test Fetch M Fr Fp Low Gap Above Hp Max Live Call).
Qed.
End Qz22e3.

Module Qz22e4.
Import Qz8f2.
Import Qz1b9.
Import Qzd52 Qz1374 Qz8b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz8b1 Qz1da Qz81 Qze3 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ac Qz1b0 Qz1b3 Qz55.
Import Parameters.
Import SourceSemantics.

Import Qz1b6f Qzf0d Qz1828 Qz165b Qz15af Qz1a9 Qz4a Qz188a Qz1899 Qze93 Qzde Qzd65 Qzd4 Qz159 Qz4f.

Import Qz22e0 Qz22e1 Qz22e3 Qz159b Qz205b Qz205e Qz182f Qz205f Qz188f Qz189e Qz1957 Qzf2e Qz22e2 Qz3d1 Qzf64 Qz1b9 Qz8c Qz63 Qz1afe Qz3b9 Qz5d5 Qz1375.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma saved_placed_step (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
saved_callers bs tx msg fence first s ->
unplaced_iteration s t k \/saved_callers bs tx msg fence first t.
Proof.
intros M (((B & X) & _) & (P & Rt & Prefix & _) & _) Arena Run Work Saved.
destruct(classic(unplaced_iteration s t k))as[Bad|Clean];[now left|right].
pose proof B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(placed_step_observations s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)].
{ exact(False_rect _ (Clean Other)). }
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & _).
destruct(frame_iteration_split s t k(proj1 M)Run Work)as[Finish|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[exfalso;apply Clean;now left|].
pose proof(proj1 Next)as(Et & Ct & _).
pose proof Rt as(h & _ & _ & _ & H & A & Max & _ & _ & _ & Msg & Bound & _).
destruct(extended_bank_byte(w2n b))eqn:Cb.
2:{ exfalso;apply Clean;right;exists pc,b;auto. }
set(en:=frame_call_state(before_selection s)pc)in *.
destruct(priced_dispatch_footprint en u ev rec h b (or_introl(bank_priced b Cb)) Fetch M Fr
(executing_stack_floor s ev rec Live) Gap (proj1 Live) H Max Call)as(_ & Keys & Low).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal (@memory _ _) End:memory t=memory u);exact(Low a Small). }
refine(saved_dispatch_frame s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))(conj Et(conj Ct Sp))Nest Full _ _ _ _ Saved).
- pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a High;apply Keep;split;[right;exact High|].
intro Eq;subst a;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
apply(arith_runtime s t bs tx msg fence first owns P(w2n bs)R Rt Prefix (N.le_refl _));
[rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto
|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto
|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|exact D|exact Be|].
intros hp Hp a _ Small;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Old a Small).
- intros i I;unfold gas_cell;apply Old;assert(i<=160)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- intros p Edge Out.
destruct(saved_position root stack ev rec tail rec p Nest Edge)as(prev & I & Fit & _).
destruct(nested_records_above _ _ _ _ _ Nest p prev I)as(Above & Fp).
pose proof(saved_bank_dispatch en u ev rec p h (w2n b) Cb Fetch M Fr Fp
(executing_stack_floor s ev rec Live) Gap ltac:(lia) H Max
(conj(proj1 Live)(conj(proj1(proj2 Live)) Out)) Call)as Su.
exact(proj2(proj2(stack_state_data u t ev rec p (f_equal (@memory_globals _)End) Su))).
Qed.
End Qz22e4.

Module Qz22e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1cfd Qz205f Qz182f Qz22e0 Qz22e1 Qzd4 Qz3c9 Qz1893 Qz188f Qz189e Qz1899 Qz1a9 Qz4a Qzde Qz1376 Qz3d1 Qz8b1 Qz378 Qz18 Qz1374 Qz2c Qz15af Qze93 Qz1576 Qz1828 Qz5 Qz1fc5 Qz15ac Qz3ca Qz1375.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

(* For non-switching dispatches the chain observation already protects
   the first 64 bytes of the continuation except its done field.
   Only the two output bounds beyond this prefix need separate proofs. *)
Lemma saved_observed (s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
startup_stack t ev rec ->observed_equal s t ev rec ->
preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros C N Full (Et & Ct & _) Obs Pres Msg Words Saved.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(saved_dispatch_frame s t ev rec tail root stack bs tx msg fence first C
(conj Et(conj Ct Sp)) N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(saved_position root stack ev rec tail rec p N Edge)as(prev & I & Fit & _).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Above & _ & Top & _).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)].
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+ apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Words;cbn in Off;lia.
Qed.

Lemma short_saved_words ev rec i:
frame_record ev ->w2n rec+104<=w2n ev ->(i=72 \/i=80) ->
operand_untouched ev(rec+n2w i)%w /\handler_outside ev rec(rec+n2w i)%w.
Proof.
intros(_ & Roof & _) Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(R:forall j,j<=80 ->w2n(rec+n2w j)%w=w2n rec+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite R,E in Eq by lia;lia.
- rewrite R by lia;lia.
- intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite R,E in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !R in Eq by lia;lia.
Qed.

Lemma saved_short_dispatch (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
(early_dispatch_exit s op \/short_stack_at s op) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros M (((B & X) & _) & (P & Rt & Prefix & _) & _) Short Fetch Run Saved.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
assert(Bank:bank_words s t ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank s t ev rec op E Fetch M Fr Gap Live Run).
- unfold active_child in Active;rewrite Ev in Active;injection Active as <-.
exact(short_operand_dispatch_bank s t ev rec op M Fr Gap Live Test Fetch Run). }
assert(Foot:(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Short as[E|S0].
- exact(proj2(early_exit_frame_catalog s t ev rec op E Fetch M Fr Low Gap(proj1 Live)Run)).
- exact(proj2(short_stack_frame_catalog s t ev rec op S0 Fetch M Fr Low Gap(proj1 Live)Run)). }
destruct Foot as(Keys & W).
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest Full (proj1(proj1 Bank)) (proj2 Bank) _ _ _ Saved).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
intros owns R;exact(runtime_tables_heap_frame s t bs tx msg fence first owns R D Byte Keys W).
- destruct Rt as(h & _ & _ & _ & _ & _ & Max & _ & _ & _ & Msg & Bound & _).
change(w2n h<=scratchStart)in Max.
intros i I;unfold gas_cell;apply W;assert(i<=160)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(short_saved_words ev rec i Fr Gap I)as(A & B).
exact(proj2(short_keeps_headers s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run) _ A B).
Qed.

Import Qz1b3 Qz1b9 Qz1b0 Qz8c Qz54 Qz81 Qzc Qz1b4 Qz63 Qz10 Qz22e4 Qz2060 Qz1f4d Qz209b Qz1ba8 Qz1afa.
Definition saved_pending (s t:S) k (R:S->word 8->Prop):Prop:=
cleanup_step s t k \/exists pc (op:word 8) u,let en:=frame_call_state(before_selection s)pc in
eval s(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
reached frame_iteration s frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame t=state_frame u /\R en op.

Definition saved_long (en:S)(op:word 8):Prop:=
List.In(w2n op)remaining_bank_bytes /\~early_dispatch_exit en op /\~short_stack_at en op.

Theorem saved_after_short (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
saved_callers bs tx msg fence first s ->
~saved_callers bs tx msg fence first (dec_clock t) ->saved_pending s t k saved_long.
Proof.
intros M Sep Bank Arena Run Work Saved Bad.
assert(Stop:~saved_callers bs tx msg fence first t)
by(intro Keep;exact(Bad(saved_frame bs tx msg fence first t(dec_clock t)eq_refl Keep))).
destruct(classic(cleanup_step s t k))as[Finish|Go];[now left|right].
destruct(saved_placed_step start s t bs pl rows n bo arr tx log buf address msg fence first lo k
M Sep Arena Run Work Saved)as[[Clean|(pc & op & Pc & Fetch & Other)]|Keep];try contradiction.
destruct(frame_iteration_split s t k(proj1 M)Run Work)as[Finish|(q & u & byte & j & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(reached_iteration_dispatch _ _ _ _ k pc(proj1 M)(reached_root _ _)Run Work Go Pc)
(conj Call(conj End(conj (outside_bank op Other) _)))))).
assert(Reject:~(early_dispatch_exit en op \/short_stack_at en op)).
{ intro Early;apply Stop;apply(saved_frame bs tx msg fence first u t End).
exact(saved_short_dispatch start en u bs pl rows n bo arr tx log buf address msg fence first lo op M
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
Early Fetch Call (saved_frame bs tx msg fence first s en eq_refl Saved)). }
exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E))).
Qed.
End Qz22e5.

Module Qz22e6.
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
Import Qze6b Qz4f5 Qz1f08 Qz1bf8 Qz1bf4 Qz21e9 Qz20c7 Qz1eea Qz2235 Qz20c8 Qz1c28 Qz1c15 Qz1bf9 Qz1c10 Qz1c16 Qz1c11 Qz1c24 Qz1ee9 Qz1d25 Qz1d26 Qz1d24 Qz1aa4 Qz3 Qz17c Qz2b5 Qz138d Qz2ee Qz3c9 Qz1899 Qz1388 Qz138b Qz1531 Qz1529 Qz1527 Qz1a9 Qzde Qz1c23 Qz152c Qz1aac Qz11ff Qz138f Qz473 Qz1582 Qz1aff Qz1019 Qzf21 Qz18 Qzdf7 Qz1aee Qze89 Qz2c Qz2ac Qz5d5 Qz10 Qz36e Qz123e Qze1 Qz8c7 Qz31e Qz81 Qz8b8 Qz54 Qz1483 Qze3 Qz138e Qz5 Qz1010 Qz1e Qzc Qz8f2 Qz1595 Qz6ac Qze63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Import extra.
Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.


Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem saved_sload_body_cell {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r watch:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
saved_slot ev rec watch ->w2n rec<=w2n watch ->cellP h ev rec watch(memory h watch) ->
cellP t ev rec watch(memory h watch).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good Class High Init.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(_ & _ & Sites).
set(P:=fun x:state 64 F=>cellP x ev rec watch(memory h watch)).
assert(Calls:forall site f args,sload_allowed f=true ->calls_here site f args ->
preserves_lexical_invocation (function_body guestFn_op_sload) h P site f args).
2:{ refine(checked_lexical_exit (function_body guestFn_op_sload) h P
(fun x y H _ _=>cellP_data x y ev rec watch _ H) sload_allowed Calls M sload_checked r t Init Run _).
destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached.
exact(saved_slot_writer _ h ev rec watch _ M Fr Gap Class site f args Stack Here).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(cellP_data x z ev rec watch _ D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(read_cell_high x z ev rec watch _ Fr Gap High W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
apply(read_cell_high x z ev rec watch _ Fr Gap High W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
apply(read_cell_high x z ev rec watch _ Fr Gap High W).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros loc Hloc;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body loc (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) Hloc)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites _ _ At))as H.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1 W)))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(read_cell_high x z ev rec watch _ Fr Gap High W).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1 W))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1 W)) H) Body).
Qed.

Theorem saved_initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_slot ev rec watch ->w2n rec<=w2n watch ->handler_outside ev rec watch ->
cellP s ev rec watch(memory s watch) ->memory t watch=memory s watch.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Class High Hand Initial.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & _ & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "op_sload")=Some([],(function_body guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body main sys s t _ _ _ sload_route Fn Path Fetch Ms Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 84)))).
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(get_from_cache_head start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Ms Ready (proj1(proj1(proj1 Live))) Fr Key ltac:(change sourceBase with 2701131776 in Low;lia) Hi (proj2(All _ _ Path)) Order Head)as Entry.
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
set(en:=dispatch_entry s(n2w 84)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec watch(memory s watch)).
{ intros z r Eval Good.
refine(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec watch(memory s watch))r sload_route
(nullary_lookup _ _ Fn)eq_refl Ms (fun x y=>cellP_data x y ev rec watch(memory s watch)) _ Eval Good).
intros u o B0 Flow.
refine(saved_sload_body_cell h u bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o watch
Ms Ready (proj1(proj1(proj1 Live))) Fr Gap Key ltac:(change sourceBase with 2701131776 in Low;lia) Hi
_ Order Frames Live B0 Flow Class High Initial).
intros p u0 At;exact(proj2(All p u0(reached_trans _ _ _ _ _ _ Body At))). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t(n2w(84))kk(proj1 Ms)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Act)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 watch Hand);exact Az.
Qed.
End Qz22e6.

Module Qz22e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qz8f2.
Import Qzdf1.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.

Import Qzd64 Qzd5e Qzd5d Qz10e4 Qz129f Qz129d Qz1e07 Qz44f Qz1281 Qz1393.
Lemma warmed_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| |]];
unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
apply Keep;unfold sourceBase in *;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Definition caller_table_links {F}(sc:state 64 F):=
forall bs tx,FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) ->
transaction_fields_after_record sc tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field sc tx spec) /\linked_block_index sc bs.

Lemma warmed_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
warming_state_frame s t ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group ((hp & stop & H & P & Le & Top) & _ & Dom & Byte & Globals) Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite(Globals _ (or_intror(or_introl eq_refl)))in B.
rewrite(Globals _ (or_introl eq_refl))in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(warmed_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(warmed_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qz22e7.

Module Qz22e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.


Import Qz15c7 Qz22e7 Qz1842 Qze97 Qzef0 Qzebc Qzeed Qzed2 Qz129d Qz129f Qz1281 Qz1409 Qz1302 Qz1287.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma admission_set_links (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:reusable_instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(fresh_instance_is_reusable s hp r R)|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,query_words key(record_key_size row)a ->exists b len,combined b len /\contained_word b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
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
destruct(linked_ordered_insertion s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
assert(Next:forall r,List.In r(old++fresh) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(replace_arrays item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];
apply(widen_truncate_row t hp stop r ltac:(lia));apply(truncate_row_segments s t hp r Tr Dom Byte);
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(fresh_instance_is_reusable s hp q(proj1(proj1 Group q InQ))));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold gas_cell in *;rewrite(proj2 Tframe);[exact Sr|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(reusable_address_unique s hp hp br q(proj1 Rb)
(fresh_instance_is_reusable s hp q(proj1(proj1 Group q InQ))));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(gas_cell s bs 72=Word(table_address q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold gas_cell in *;rewrite(proj2 Bframe);[exact WordS|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End OrdinaryMarks.
End Qz22e8.

Module Qz22e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.


Import Qz15c7 Qz22e8 Qz22e7.

Import Qz129f Qz129d Qz1281 Qzebc.
Lemma caller_table_links_frame {F}(s t:state 64 F):
state_frame t=state_frame s ->caller_table_links s ->caller_table_links t.
Proof.
intros E Live bs tx B T.
change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs))in B.
change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord tx))in T.
rewrite E in B,T;destruct(Live bs tx B T)as(Fl & Links & Bl).
split;[change(transaction_fields_after_record(state_frame t)tx);now rewrite E|split].
- intros spec I;destruct(Links spec I)as(h & q & H & Sq & R).
exists h,q;split;[change(heap_ptr_at(state_frame t)h);now rewrite E|].
split;[change(gas_cell(state_frame t)tx(record_offset spec)=Word(table_address q));now rewrite E|exact(truncate_row_frame s t h q E R)].
- exact(block_index_frame s t bs E Bl).
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Lemma admission_record_mark (s t:state 64 F) addr ret :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
apply(caller_table_links_frame fin t Exit).
exact(admission_set_links bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L Le (fun _=>eq_refl) In SlotE Me T K V Fit Query Body).
Qed.
Lemma admission_transaction_mark (s t:state 64 F) addr :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
caller_table_links t.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
apply(caller_table_links_frame fin t Exit).
exact(admission_set_links bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L Le (ltac:(intro E;discriminate E)) In SlotE Me T K V Fit Query Body).
Qed.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Local Abbreviation owns_words s t := (forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a).


Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Theorem admission_optional_links (s t:state 64 F) addr rv :
mapped s ->Lyt s ->scan s ->caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->caller_table_links u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Lyt v /\scan v /\caller_table_links v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Lyt t /\scan t /\caller_table_links t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra (fun u=>Lyt u /\scan u /\caller_table_links u)
_ _ _ s t addr rv M (conj L(conj C Links)) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W);split.
+ change(Lyt(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(caller_table_links_frame u v Frame W).
- intros u v key Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(admission_transaction_mark u v key Mu Lu W K Covered Mark))).
- intros u v key r Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(admission_record_mark u v key r Mu Lu W K Covered Mark))).
- intros u v r Here (Lu & Cu & W) Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End Qz22e9.

Module Qz22ea.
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
Import Qzd65 Qzf0c Qzd4 Qz3 Qz1385 Qz1 Qz16a Qz1388 Qz1531 Qz138a Qz4a Qzde Qz18 Qzdf7 Qzdf2 Qz67 Qz40 Qz54 Qz6f5 Qzefe Qze97 Qz137c Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz1530 Qz6a5 Qz159 Qz8f.
Import Qz137b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* A warm insert protects both the recipient and the witness forest below
   the block record. Only the segment used in the frame rule changes. *)
Definition storage_protected_word (bs msg ptr:word 64):=
ptr=(msg+n2w 32)%w \/ (88<=w2n ptr /\w2n ptr+8<=w2n bs).

Lemma selected_set_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o spec tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall ptr,storage_protected_word bs msg ptr ->memory t ptr=memory s ptr.
Proof.
intros R Member Field M T K V Run ptr Protect.
destruct(runtime_selected_segments s bs pl rows n bo arr tx log builder msg fence first
o spec tab R Member Field)as(hp & row & Hp & Hi & Address & Ready & Apart & Bounds).
subst tab.
pose proof R as(h & _ & _ & _ & H & _ & _ & _ & _ & FM & Top & Fit & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct Protect as[->|[Low High]].
2:{ assert(Older:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Older)as(Lb & Sz & HiB).
refine(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run (n2w 88) _ ptr Lb Sz HiB
(proj1(apart_as_segments _ _)Apart _ _ Older) _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo & Size & End).
assert(Cell:contained_word fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
Qed.

Lemma storage_warm_word {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
forall ptr,storage_protected_word bs msg ptr ->memory t ptr=memory c ptr.
Proof.
intros M Fr Ev Sk Links Order Rx Run ptr Protect.
pose proof(proj1 M)as C.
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
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Rx as(h & _ & _ & _ & _ & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof Fr as(EvLo & EvHi & _);change scratchEnd with 2965299200 in EvHi.
change(w2n h<=scratchStart)in Hy.
destruct Order as(KL & KH).
assert(Lw:w2n(block_key_address bs)+52<=w2n(ev+n2w 176)%w)
by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Lm:forall i,i<=176 ->w2n(block_key_address bs)+52<=w2n(msg+n2w i)%w)
by(intros i I;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia).
assert(Link:load_table(memory x1)ev 176=load_table(memory x1)msg 160).
{ change(memory x1)with(memory z1);unfold load_table;rewrite !U1 by(right;first[exact Lw|apply Lm;lia]);exact(proj2 Links). }
assert(Field:gas_cell e msg 160=Word tab)by exact(theword_cell x1 _ _ tab Slot Link).
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
pose proof(selected_set_word e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)tab _ _ v2 Re warm160 Field Me T K V Run2 ptr Protect)as Keep.
unfold gas_cell in *;rewrite(f_equal memory Final:memory(leave_local c u1(strlit "k"))=memory u2),Keep.
destruct Protect as[->|[Lo Hi]].
- exact(U1 _ (or_intror(Lm 32 ltac:(lia)))).
- apply U1;left;lia.
Qed.




Lemma storage_warm_root {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
gas_cell t msg 32=gas_cell c msg 32.
Proof.
intros M Fr Ev Sk Links Order Rx Run.
exact(storage_warm_word c t bs pl rows n bo arr tx log builder msg fence first ev v M Fr Ev Sk Links Order Rx Run _ (or_introl eq_refl)).
Qed.
End Qz22ea.

Module Qz22eb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21bc Qz229a Qz21c2 Qz182f Qzd4 Qz8b1 Qz1ebf Qz2c Qz129a Qz54 Qz203d Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.







(* A caller can suspend a contract whose address was allocated at an
   earlier CREATE. The reservation protects the key across table growth. *)
Section Target.
Context (bs tx msg fence first:word 64).
Definition readable_key (s:S) addr:Prop:=
separated_block_account_key bs addr \/created_key s bs tx msg fence first addr.

Definition readable_target (s:S) ev:Prop:=
exists pm addr,gas_cell s ev 112=panSem.Word pm /\gas_cell s pm 32=panSem.Word addr /\
readable_key s addr /\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).

Lemma readable_separated s ev:target_location s ev msg bs ->readable_target s ev.
Proof.
intros(pm & addr & P & A & K & L);exists pm,addr;exact(conj P(conj A(conj(or_introl K)L))).
Qed.

Lemma readable_key_regions s t addr:
preserves_regions s t bs tx msg fence first ->readable_key s addr ->readable_key t addr.
Proof.
intros Pass [K|K];[now left|right;exact(created_key_regions s t bs tx msg fence first addr Pass K)].
Qed.

Lemma readable_key_reads s addr:
readable_key s addr ->read_indexes s bs tx ->
separated_block_account_key bs addr \/
(table_resident_key_at s tx 8 20 addr /\table_resident_key_at s bs 72 20 addr).
Proof.
intros [K|K] Ix;[now left|right;exact(created_key_reads s bs tx msg fence first addr K Ix)].
Qed.

Lemma readable_target_frame s t ev:
state_frame t=state_frame s ->readable_target s ev ->readable_target t ev.
Proof.
intros Eq(pm & addr & P & A & K & L);exists pm,addr.
unfold gas_cell;rewrite(f_equal memory Eq:memory t=memory s).
refine(conj P(conj A(conj _ L))).
destruct K as[K|K];[now left|right].
exact(created_key_keep s t bs tx msg fence first addr (preserve_reservations_frame s t _ _ _ _ _ Eq) K).
Qed.

Lemma readable_target_regions s t ev:
preserves_regions s t bs tx msg fence first ->target_cells s t ev msg ->
gas_cell t ev 112=gas_cell s ev 112 ->readable_target s ev ->readable_target t ev.
Proof.
intros Pass (Low & High) Slot(pm & addr & P & A & K & L);exists pm,addr.
refine(conj(eq_trans Slot P)(conj _ (conj(readable_key_regions s t addr Pass K)L))).
destruct L as[->|Above];[exact(eq_trans Low A)|exact(eq_trans(High _ Above)A)].
Qed.
End Target.
End Qz22eb.

Module Qz22ec.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1c5b Qz8c3 Qzd65 Qzdef Qz229a Qz227b Qz1574 Qz2244 Qz1572 Qz22eb Qz1860 Qz6aa Qzd4 Qzef0 Qz3 Qz1 Qz4a Qzde Qz12bc Qz184 Qz1321 Qz18 Qzdf7 Qz9d Qzf19 Qz54 Qzed2 Qz1379 Qzefe Qz1829 Qze99 Qze97 Qz5 Qz670 Qzc08 Qzf79 Qz8f2 Qz6a5 Qz159 Qzd60 Qz8c5 Qzeed Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Import lemmas.

(* A protected address can precede relocated arrays even when it follows
   the table header. Keep the actual query condition across peer writes. *)
Definition readable_block {F}(s:state 64 F)bs addr:=
exists hp item,heap_ptr_at s hp /\leaf_table_slot s bs 72(table_address item) /\truncate_row s hp item /\table_bytes item=20 /\read_query hp item addr.
Lemma readable_block_frame {F}(s t:state 64 F)bs addr:state_frame t=state_frame s ->readable_block s bs addr ->readable_block t bs addr.
Proof.
intros E(hp & item & H & S & Row & Size & Key);exists hp,item;split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|].
split;[change(leaf_table_slot(state_frame t)bs 72(table_address item));now rewrite E|exact(conj(truncate_row_frame s t _ _ E Row)(conj Size Key))].
Qed.

Lemma query_widen hp stop r key:w2n hp<=w2n stop ->read_query hp r key ->read_query stop r key.
Proof.
intros L [H|H];[now left|right;exact(widen_resident_read_key hp stop r key H L)].
Qed.

Lemma readable_block_target {F}(s:state 64 F)bs key hp:
heap_ptr_at s hp ->aligned 3 hp ->readable_block s bs key ->
exists tab,leaf_table_slot s bs 72 tab /\mark_key s tab key.
Proof.
intros _ _ (h & r & H & Slot & R & W & Q).
exists(table_address r);split;[exact Slot|exists h,r;auto].
Qed.

Lemma set_keeps_readable_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->readable_block s bs addr ->
heap_ptr_at s hp ->reusable_instance_ready s hp r ->
apart_from owns r ->(forall q,truncate_row s hp q ->leaf_table_slot s bs 72(table_address q) ->apart_from(instance_segments q)r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->readable_block t bs addr.
Proof.
intros owns (h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size & Pos) Ptr Ready Outside Peers M T K V Run.
unfold heap_ptr_at in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(reusable_set_segment s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(setter_layout_globals s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L & N & End).
rewrite(W bs 80 _ L N End (proj1(apart_as_segments _ _)Outside bs 80 O));[exact Cell|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size(query_widen hp stop q addr (proj1 Span)Pos))];apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(Peers q Row Slot)b len Seg) C).
Qed.
Theorem transaction_set_keeps_readable_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->readable_block s bs addr ->
List.In row tx_rows ->gas_cell s tx(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->readable_block t bs addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & r & post & Ef & ((_ & Cell) & _));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
apply(set_keeps_readable_block s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address(old++pre))(map table_address(post++warm))(table_address r) ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
Lemma warm_readable_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r warm ->readable_block s bs addr ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->readable_block t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Gr & ND & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R & Apart).
assert(Peer:forall q,truncate_row s hp q ->leaf_table_slot s bs 72(table_address q) ->apart_from(instance_segments q)r).
{ intros q Row Slot.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;now left).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(nodup_app_distinct _ _ _ _ ND Io I(eq_sym Eq)). }
exact(set_keeps_readable_block s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Key H R Apart Peer M T K V Run).
Qed.

Lemma buffer_readable_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n(block_key_address bs))52 ->
readable_block s bs addr ->readable_block t bs addr.
Proof.
intros (h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
(Lo & End) Gl Dom Byte W.
assert(Keep:forall hp q,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address q) ->truncate_row s hp q ->
heap_ptr_at t hp /\leaf_table_slot t bs 72(table_address q) /\truncate_row t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready & Away).
assert(q=actual)by(apply(reusable_address_unique s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;split;[unfold heap_ptr_at;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite W;[exact(proj2 Slot)|]].
left;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- apply(truncate_row_segments s t hp actual Row Dom Byte).
intros b len a Seg [L U].
specialize(Away _ _ b len (or_introl(active_key_region bs pl rows n bo arr tx log builder)) Seg).
unfold segment_apart in Away;apply W;lia. }
intros(hp & q & P & S & Tr & Size & Pos).
destruct(Keep hp q P S Tr)as(Pt & St & Tt).
exists hp,q;auto 7.
Qed.

Lemma sload_readable_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr (kb:word 64):
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n heap_limit ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory t a=memory s a) ->
readable_block s bs addr ->readable_block t bs addr.
Proof.
intros (h & old & fresh & warm & Layout) K88 Fit
(Lo & End) Gl Dom Byte W.
pose proof Layout as(H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Keep:forall hp q,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address q) ->truncate_row s hp q ->
heap_ptr_at t hp /\leaf_table_slot t bs 72(table_address q) /\truncate_row t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready & Away).
assert(q=actual)by(apply(reusable_address_unique s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;split;[unfold heap_ptr_at;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- apply(truncate_row_segments s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a
(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len (or_introl(active_key_region bs pl rows n bo arr tx log builder)) Seg).
unfold contained_word,segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros(hp & q & P & S & Tr & Size & Pos).
destruct(Keep hp q P S Tr)as(Pt & St & Tt).
exists hp,q;auto 7.
Qed.

Lemma transaction_readable_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
readable_block s bs addr ->mapped s ->has_word s(strlit "k")key ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->readable_block t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(readable_block_frame fin t _ _ Exit).
exact(transaction_set_keeps_readable_block en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(readable_block_frame s en _ _ Entry C) Member SlotE Me T K V Body).
Qed.

Lemma storage_readable_slot (s:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log builder msg fence first kb:
frame_record ev ->w2n kb+32<=w2n bs ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->
exists cm target,gas_cell s ev 112=Word cm /\gas_cell s cm 32=Word target /\
target_slot_safe ev cm kb /\readable_block s bs target.
Proof.
intros Fr Fit Ix (cm & target & Ptr & Cell & Key & Place).
exists cm,target;split;[exact Ptr|split;[exact Cell|split]].
- destruct Fr as(Lo & _ & _);change(scratchStart<=w2n ev)in Lo.
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Max.
destruct Place as[->|High];unfold target_slot_safe;[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia)|];lia.
- pose proof(proj2(proj2 Ix))as Reads.
destruct Key as[Sep|Created].
+ assert(Q:lookup_key s bs tx target).
{ destruct Sep as[Before|High];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first target Ix Before)|now left]. }
pose proof(proj1 Ix)as(hp & _ & _ & _ & H & Al & _).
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
End Qz22ec.

Module Qz22ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz1c12 Qz1c09 Qz1c13 Qzd4 Qz3 Qz17c Qz1 Qz318 Qz18 Qzdf2 Qz1c4d Qzf0d Qz5 Qz670 Qzc08 Qz889 Qz6a5 Qzf83 Qz159 Qzc06 Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import alignment.



Import Qz1f0a Qz66e Qz1378.
Local Example setter_ws:keeps_key(strlit "ws")outside_state_init (function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem cache_resident_set {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof(resident_query_truncate_result s t hp r key value ret Row H Al Lim Sup M T K V Run)as Possible.
destruct(owning_read_set_result s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
(fun _ _=>True) Tables BsR TxR MsgR Member Field Row H Al Lim (fun _ _=>Logic.I)
ltac:(destruct Possible as[Same|(ns & ord & ht & Ht & Aligned & Moved)];
[now left|right;exists ns,ord,ht;exact(conj Ht(conj Aligned(conj Moved Logic.I)))]) M T K V Run)
as(stop & target & Ptr & (Grow & Cap) & _ & _ & _ & _ & Post & Keep).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold heap_ptr_at in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ D B _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 M) setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End Qz22ed.

Module Qz22ee.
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
Import Qzd65 Qz1f1a Qz1f0a Qz1f0d Qz1c13 Qz21de Qz2219 Qz1453 Qz227c Qz2284 Qz1cfe Qz22ec Qz1c14 Qz1d0d Qz1c15 Qz1c24 Qz8b7 Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qz2b5 Qzf18 Qz1218 Qz16a Qz1388 Qz1383 Qz1531 Qz1387 Qz138a Qz4a Qzde Qz11ff Qzf20 Qz1454 Qzf21 Qz18 Qzdf7 Qzdf2 Qz1765 Qz9d Qz67 Qz2ac Qz18e Qz40 Qz31e Qz81 Qz54 Qz6f5 Qzefe Qze97 Qz5 Qz670 Qzc08 Qz1010 Qz8f2 Qz6ac Qz1530 Qz6a5 Qzf83 Qzc06 Qz129f Qz8c5 Qz8f Qz4f.
Import Qzebc Qz159 Qz1 Qz137b Qz22ed Qz19a8 Qz66e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Lemma readable_storage_warm_trace {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(exists e u hp rv,
globals e=globals c /\memaddrs e=memaddrs c /\be e=be c /\
unchanged_around_bytes c e(w2n(block_key_address bs))52 /\
mapped e /\gas_cell e msg 160=Word(table_address b) /\truncate_row e hp b /\heap_ptr_at e hp /\
resident_table_query(table_address b)hp(array_keys(table_arrays_at b))(array_nodes(table_arrays_at b))
(array_order(table_arrays_at b))(array_capacity(table_arrays_at b))(table_stride b)(block_key_address bs)(table_bytes b) /\
has_word e(strlit "t")(table_address b) /\has_word e(strlit "key")(block_key_address bs) /\has_word e(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,e)=(Some(panSem.Return rv),u) /\state_frame t=state_frame u) /\
call_records c t tx msg /\(message_warm_order c msg ->message_warm_order t msg) /\(transaction_fields_after_record c tx ->transaction_fields_after_record t tx) /\
(forall addr,readable_block c bs addr ->readable_block t bs addr) /\
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
assert(Rx:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Prefix as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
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
pose proof Layout as(_ & _ & _ & _ & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(Q:resident_table_query(table_address b)hp(array_keys(table_arrays_at b))(array_nodes(table_arrays_at b))
(array_order(table_arrays_at b))(array_capacity(table_arrays_at b))(table_stride b)(block_key_address bs)(table_bytes b)).
{ assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
assert(I:List.In b ((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
refine(allocated_region_supplies_resident_query hp b (block_key_address bs) 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Own))).
- intros base len ptr width (-> & ->) Seg;exact(proj2(proj1 Gr b I) _ _ _ _ Own Seg). }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
split.
{ exists e,u2,hp,v2.
exact(conj G1(conj D1(conj B1(conj U1(conj Me(conj Field(conj Tb2(conj Hp
(conj Q(conj T(conj K(conj V(conj Run2 Final))))))))))))). }
assert(Post:cache_prefix u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix) Order G1 D1 B1 U1)as Cz.
exact(cache_resident_set e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(cache_frame_eq z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl)) Field Tb2 Hp Al Lim Q Me T K V Run2).
}
assert(Ru:runtime_message_tables u2 bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
split.
- refine(call_records_trans c e _ tx msg (key_buffer_records c e bs pl rows n bo arr tx log builder msg fence first
(proj1 Order) Gap G1 D1 B1 U1 Rx) _).
refine(call_records_trans e u2 _ tx msg _ (call_records_frame u2 _ tx msg Final)).
assert(Bwarm:List.In b warm)by(rewrite Warm;right;now left).
exact(call_records_set e u2 e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b _ _ v2
Layout Ru (or_intror(or_introl Bwarm)) Me eq_refl eq_refl T K V Run2).
- split.
{ intro Warm0.
assert(WarmOrder:message_warm_order e msg).
{ apply(message_warm_order_frame c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold contained_word in Cptr;lia|exact Warm0]. }
apply(message_warm_order_frame e _ msg ltac:(lia));[|exact WarmOrder].
intros ptr Cell.
change(memory(state_frame (leave_local c u1(strlit "k")))ptr=memory e ptr);rewrite Final.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence (w2n first-w2n fence))by(right;auto).
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b ((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
exact(reusable_set_segment e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(apart_as_segments _ _)Sep _ _ Own) ltac:(unfold contained_word in *;lia)). }
split;[|split].
+ intro Fields;apply(transaction_field_floor_frame c _ tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
change(gas_cell(state_frame (leave_local c u1(strlit "k")))tx(record_offset spec)=gas_cell c tx(record_offset spec));rewrite Final.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b ((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
change(gas_cell u2 tx(record_offset spec)=gas_cell c tx(record_offset spec));unfold gas_cell.
rewrite(reusable_set_segment e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ (tx+n2w(record_offset spec))%w Lb Sz Top
(proj1(apart_as_segments _ _)Sep _ _ Own) ltac:(unfold contained_word;rewrite frame_slot_offset by lia;lia)).
apply U1;right;rewrite frame_slot_offset by lia;lia.
+ intros addr Key.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
apply(readable_block_frame u2 _ bs addr Final).
exact(warm_readable_block e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (readable_block_frame z1 e bs addr eq_refl Kz) Me T K V Run2).
+ exact(cache_frame_eq u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final Post).
Qed.

Lemma readable_storage_warm_records_keep {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
call_records c t tx msg /\(message_warm_order c msg ->message_warm_order t msg) /\(transaction_fields_after_record c tx ->transaction_fields_after_record t tx) /\
(forall addr,readable_block c bs addr ->readable_block t bs addr) /\
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Run.
exact(proj2(readable_storage_warm_trace c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run)).
Qed.

Lemma readable_storage_warm_records {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order c msg ->transaction_fields_after_record c tx ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
call_records c t tx msg /\message_warm_order t msg /\transaction_fields_after_record t tx /\
(forall addr,readable_block c bs addr ->readable_block t bs addr) /\
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix InitialWarm InitialFields Run.
destruct(readable_storage_warm_records_keep c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run)as(Rec & W & Fld & End).
exact(conj Rec(conj(W InitialWarm)(conj(Fld InitialFields)End))).
Qed.

Lemma readable_storage_buffer_records_keep {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
call_records x y tx msg /\(message_warm_order x msg ->message_warm_order y msg) /\(transaction_fields_after_record x tx ->transaction_fields_after_record y tx) /\
(forall addr,readable_block x bs addr ->readable_block y bs addr) /\
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache G D B Foot.
assert(W:forall a,w2n a+8<=w2n heap_limit ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
pose proof(cache_prefix_frame x y ws cache kb bs pl rows n bo arr tx log builder msg fence first Cache Low High Ord G D B W)as Post.
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
assert(Ry:runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
pose proof Rx as(hp & _ & _ & _ & H & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Ord)as Gap.
split.
- destruct Foot as[A|[A|A]].
+ apply(call_records_heap x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;lia.
+ apply(call_records_heap x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;right;lia.
+ exact(key_buffer_records x y bs pl rows n bo arr tx log builder msg fence first (proj1 Ord) Gap G D B A Rx).
- split;[|split;[|split]].
+ intro Warm;apply(message_warm_order_frame x y msg ltac:(lia));[intros a [Start End];apply W;lia|exact Warm].
+ intro Fields;apply(transaction_field_floor_frame x y tx Fields);intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia.
+ intros addr;exact(sload_readable_block x y bs pl rows n bo arr tx log builder msg fence first addr kb Rx Low High Ord G D B W).
+ exact Post.
Qed.

Lemma readable_storage_buffer_records {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order x msg ->transaction_fields_after_record x tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
call_records x y tx msg /\message_warm_order y msg /\transaction_fields_after_record y tx /\
(forall addr,readable_block x bs addr ->readable_block y bs addr) /\
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache InitialWarm InitialFields G D B Foot.
destruct(readable_storage_buffer_records_keep x y bs pl rows n bo arr tx log builder msg fence first ws cache kb
Low High Ord Cache G D B Foot)as(Rec & W & Fld & End).
exact(conj Rec(conj(W InitialWarm)(conj(Fld InitialFields)End))).
Qed.

Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)).
Hypothesis Order:storage_key_order bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.

Local Abbreviation Cx:=(fun x:state 64 F=>cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma readable_sload_before_records_call (x y:state 64 F)site f args body ls rt v:
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
Qz81.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Cx x ->message_warm_order x msg ->transaction_fields_after_record x tx ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\
call_records x y tx msg /\message_warm_order y msg /\transaction_fields_after_record y tx /\
(forall addr,readable_block x bs addr ->readable_block y bs addr) /\Cx y.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Fields.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev c y _ C Run)Ex)|].
destruct(readable_storage_warm_records c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L Order
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Warm Fields Run)
as(Keep & Wy & Fy & Key & Cy).
exact(conj(call_records_trans x c y tx msg (call_records_frame x c tx msg eq_refl) Keep)
(conj Wy(conj Fy(conj(fun addr K=>Key addr(readable_block_frame x c bs addr eq_refl K))Cy)))). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n heap_limit ->memory y u=memory x u) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(binding_heap x ev (strlit "stack_pop") args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1387.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W);split;[now rewrite Gl|].
exact(readable_storage_buffer_records x y bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cache Warm Fields Gl D B W).
Qed.

Theorem readable_sload_early_records (x:state 64 F)site fn args:
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
Cx h ->message_warm_order h msg ->transaction_fields_after_record h tx ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site fn args ->(before_storage_calls fn=true \/fn=strlit "get_storage") ->
call_records h x tx msg /\message_warm_order x msg /\transaction_fields_after_record x tx /\Cx x /\
(forall addr,readable_block h bs addr ->readable_block x bs addr).
Proof.
intros All Ch Wh Fh At Here AllowedSite.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\call_records h u tx msg /\
message_warm_order u msg /\transaction_fields_after_record u tx /\Cx u /\
forall addr,readable_block h bs addr ->readable_block u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (E & R & W & Fld & Cu & K).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(call_records_trans h u z tx msg R(call_records_frame u z tx msg Eq))|].
split;[change(message_warm_order(state_frame z)msg);rewrite Eq;exact W|].
split;[change(transaction_fields_after_record(state_frame z)tx);rewrite Eq;exact Fld|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(readable_block_frame u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(call_records_frame h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
assert(Calls:lexical_frame_calls (function_body guestFn_op_sload) h P before_storage_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Ru & Wu & Fu & Cu & K).
destruct(readable_sload_before_records_call u z q f argv bdy ls rt v Visit Call Allowed En Run E (All q u Visit) Cu Wu Fu)
as(Ez & Rz & Wz & Fz & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
exact(conj Ez(conj(call_records_trans h u z tx msg Ru Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))). }
assert(End:P(state_frame x)).
{ destruct AllowedSite as[AllowedSite| ->].
2:{ exact(proj1(sload_before_get h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Calls At Here)). }
set(cut:=fun p=>forallb(fun q=>negb(is_call_to fn q))(subs p)).
assert(Test:contextual_prefix_check (fun _=>false) cut before_storage_calls (function_body guestFn_op_sload)=true).
{ unfold cut;apply existsb_exists in AllowedSite as(g & In & E);apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
destruct(lexical_cut_sites (function_body guestFn_op_sload) h P (proj1 M)
cut before_storage_calls Calls Test (Move h (state_frame h) eq_refl Initial) site x At)
as[End|(p & y & Hit & Tail)];[exact End|exfalso;exact(ncall_reach _ _ _ _ _ _ Hit Tail Here)]. }
destruct(Move (state_frame x) x eq_refl End)as(_ & Rx & Wx & Fx & Cache & Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cache Kx)))).
Qed.
End Prelude.
End Qz22ee.

Module Qz22ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0d Qz1c13 Qz21de Qz212c Qz2287 Qz212f Qz2130 Qz2285 Qz2286 Qz3 Qz2b5 Qzf18 Qz1388 Qz1531 Qzde Qz11ff Qz1454 Qzf21 Qz18 Qzdf7 Qz1765 Qz9d Qz185f Qz1c4f Qz2ac Qz31e Qz81 Qz54 Qz55 Qz22ea Qze97 Qz5 Qz1010 Qz8f2 Qz6ac Qz129f Qz4f.
Import Qz22ec Qz22ee.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem receipt_before_reads {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall u site args,lreach opcode h site u ->calls_here site(strlit "warm_storage_key")args ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d) /\
(forall x site args,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,readable_block h bs addr ->readable_block x bs addr) /\site=original_phrase /\call_records h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
set(P:=fun u:state 64 F=>(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\call_records h u tx msg /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,readable_block h bs addr ->readable_block u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (Sl & E & R & Cu & K).
split;[rewrite (f_equal (@memory 64 _) Eq:memory z=memory u);exact Sl|].
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(call_records_trans h u z tx msg R(call_records_frame u z tx msg Eq))|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(readable_block_frame u z bs addr Eq(K addr A)). }
assert(Initial:P h)by (split;[intros;reflexivity|exact(conj Ev(conj(call_records_frame h h tx msg eq_refl)(conj Ch(fun addr A=>A))))]).
set(Q:=fun u:state 64 F=>P u /\exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(PrefixSlab:forall (u z:state 64 F),
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~sstore_stack_cells ev ptr ->memory z ptr=memory u ptr) \/
unchanged_around_bytes u z(w2n kb)32 \/unchanged_around_bytes u z(w2n(block_key_address bs))52) ->
forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior [S|[W|W]] ptr L H;rewrite <-(Prior ptr L H).
- apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->calls_here q f argv ->
prefix_call f=true ->Qz81.entry_call u f argv bdy ls rt ->
evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->
P z /\(forall c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d ->
exists c' d',linked_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run (Sl & E & R & Cu & K).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(readable_storage_buffer_records_keep u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu Gl D B)
as(Rz & _ & _ & Kz & Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split.
+ split;[exact(PrefixSlab u z Sl Eff)|].
exact(conj(eq_trans(f_equal (fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj(call_records_trans h u z tx msg R Rz)(conj Cz(fun addr A=>Kz addr(K addr A))))).
+ intros c d Lu.
assert(Tables:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
exact(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ (state_frame u) u eq_refl Pre)as(Pu & c & d & Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz & Lz).
exact(MoveQ z (state_frame z) eq_refl(conj Pz(Lz c d Lu))). }
split.
{ intros u site args At Here.
pose proof(sstore_before_warm h u Q site args (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls At Here)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as((_ & E & _ & Cu & _) & L).
exact(conj E(conj Cu L)). }
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move (state_frame u) u eq_refl Pre)as Pu.
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z (state_frame z) eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(Sl & E & R & Cu & K).
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as(_ & c & d & Rm & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(readable_storage_warm_records_keep en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Run)
as(Rz & _ & _ & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
split.
{ intros ptr Lo Hi;assert(LowPtr:88<=w2n ptr)by lia;rewrite <-(Sl ptr Lo Hi).
exact(storage_warm_word en z bs pl rows n bo arr tx log builder msg fence first ev v Mu Fr E (All q u Visit)
L Order (rt_same u en _ _ _ _ _ _ _ _ _ _ _ _ Rm eq_refl eq_refl eq_refl eq_refl) Run ptr
(or_intror(conj LowPtr Hi))). }
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ Qz2287.warm_ev en z _ (proj1 Mu) Run)E)|].
refine(conj(call_records_trans h u z tx msg R (call_records_trans u en z tx msg (call_records_frame u en tx msg eq_refl) Rz))
(conj Cz _)).
intros addr A;exact(Kz addr(readable_block_frame u en bs addr eq_refl(K addr A))). }
intros x site args At Here.
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Whole At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(Sl & _ & Rx & Cx & Kx).
exact(conj Sl(conj Cx(conj Kx(conj Shape Rx)))).
Qed.

Theorem receipt_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,readable_block h bs addr ->readable_block x bs addr) /\site=original_phrase /\call_records h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
exact(proj2(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Ch)).
Qed.
End Qz22ef.

Module Qz22f0.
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

Import Qz17c Qz318 Qz1a9 Qz32a Qz6ad Qz152b Qz876 Qze1 Qz81 Qz11c8 Qz5 Qz1e Qz889.
Import Qz1ef9 Qz138e Qz138d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Lemma dispatch_witness_workspace input ctxt s0 k sys ws kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals sys)evm_key_name=Some(ValWord kb) ->
witness_cache_after_workspaces start ws /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws Key.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ sys Cs (proj2 ws_pointer_after_init) From))in Ws.
split.
2:{ destruct(key_before_world_at_tail input ctxt s0 k st D Visit)as(key & world & Named & Other & Room).
rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ sys Cs eq_refl From))in Key.
rewrite Named in Key;injection Key as <-;rewrite Other in Ws;injection Ws as <-;exact Room. }
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Visit)
as(hp & other & bs & item & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite Ws in Name;injection Name as <-;exact Work.
Qed.
End Qz22f0.

Module Qz22f1.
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
Import Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz1f31 Qzd4 Qz1a9 Qz1aac Qz11c8 Qz22f0 Qzf0d Qzc08 Qz1e Qz11c0 Qz670 Qzdf7 Qz8f2 Qz81.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* A relocated array can predate the current transaction or message.
   Only exclude the protected records and the block key workspace. *)
Definition cache_record_gaps (bs tx msg:word 64) item :=
forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\
segment_apart tx 72 c k /\segment_apart msg 176 c k.




(* Both storage opcodes use the same owned cache. The key buffer is
   installed once, independently of any later array relocations. *)
Definition receipt_cache_owner {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first :=
exists ws item,
cache_record_gaps bs tx msg item /\cache_placed s ws bs /\live_cache s ws item /\
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first).

Theorem receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
storage_key_order bs tx /\ exists ws item,
w2n ws<=w2n bs /\witness_cache_after_workspaces start ws /\
w2n kb+128<=w2n ws /\cache_record_gaps bs tx msg item /\cache_placed s ws bs /\
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
(forall b len,cache_regions ws item b len ->segment_apart b len bs 80).
Proof.
intros D start Site (ws & item & Loc & Placed & Cache & Group) Kb.
pose proof Group as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof Cache as(top & _ & _ & _ & _ & Name & (_ & Tab) & _ & Room & Ready).
destruct(dispatch_witness_workspace input ctxt s0 k s ws kb D Site Name Kb)as(Work & PW).
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(KeyLo & KeyHi).
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,cache_regions ws item b len ->
w2n ws<=w2n b /\(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b)).
{ intros b len [(-> & ->)|Seg];[lia|].
pose proof(ready_segments_above s top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
split;[exact(conj KeyLo KeyHi)|].
assert(Low:w2n ws<=w2n bs)by lia.
exists ws,item;refine(conj Low(conj Work(conj PW(conj Loc(conj Placed _))))).
split.
- refine(cache_owned_return s ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
- intros b len R;specialize(Band b len R);unfold segment_apart;lia.
Qed.
End Qz22f1.

Module Qz22f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz1d09 Qz1f0d Qz1c13 Qz22ee Qz182f Qz212c Qz2287 Qz212f Qz2130 Qz1d0a Qz3 Qz2b5 Qzf18 Qz1531 Qzde Qz11ff Qz1454 Qzf21 Qz18 Qzdf7 Qz2ac Qz31e Qz54 Qz22ef Qz1659 Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem reservations_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
forall x site args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
preserves_reservations h (set_locals ls(dec_clock x)) bs tx msg fence first.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache x site args ls Lex Here.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
preserves_reservations h u bs tx msg fence first).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z E (Name & R);split.
- rewrite(f_equal (@globals 64 _) E:globals z=globals u);exact Name.
- exact(preserve_reservations_trans h u z bs tx msg fence first R
(preserve_reservations_frame u z bs tx msg fence first E)). }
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
refine(preserve_reservations_trans h u z bs tx msg fence first Ru _).
refine(buffer_reservations u z kb bs pl rows n bo arr tx log builder msg fence first
(Ru _ (proj1 Links)) Low Fit Order G D B _).
intros ptr Small A Z;destruct Eff as[S|[Early|Key]].
+ apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);change scratchStart with (w2n heap_limit) in H;lia.
+ exact(Early ptr A).
+ exact(Key ptr Z).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) u q argv Visit Call)as(_ & Cu & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls0(dec_clock u))in *.
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ Qz2287.warm_ev en z _ (proj1 Mu) Run)E)|].
destruct(proj1(readable_storage_warm_trace en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Run))
as(e & t & top & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & Exit).
pose proof(buffer_reservations u e kb bs pl rows n bo arr tx log builder msg fence first
(Ru _ (proj1 Links)) Low Fit Order G D B (fun ptr _ _ Z=>W ptr Z))as PreE.
refine(preserve_reservations_trans h u z bs tx msg fence first Ru _).
refine(preserve_reservations_trans u e z bs tx msg fence first PreE _).
refine(preserve_reservations_trans e t z bs tx msg fence first _
(preserve_reservations_frame t z bs tx msg fence first Exit)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X (PreE _ (Ru _ (proj1 Links))) RX)as Tables.
apply(runtime_table_restriction t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(warm_query_owned e t bs tx msg fence first d top _ _ rv Ow BsR TxR MsgR Me Tables
(or_intror Slot) Tr H (or_intror Q) T K V Body)). }
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl (conj Ev (fun _ A=>A))) Whole Lex Here)as(End & _).
exact(proj2(Move (state_frame x) (set_locals ls(dec_clock x)) eq_refl End)).
Qed.
End Qz22f2.

Module Qz22f3.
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
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzcdb Qz81 Qzf19 Qz54 Qz203d Qze97 Qz5 Qz6a5 Qz2296.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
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

Lemma resident_frame (s t:S):RM s ->state_frame t=state_frame s ->P s ->RM t /\P t.
Proof.
intros R E I;exact(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ E R)(Frame s t R E I)).
Qed.

Lemma resident_mark (s t:S) key:
RM s ->mapped s ->TK s key ->BK s key ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->P s ->
RM t /\TK t key /\BK t key /\P t.
Proof.
intros R M K B A Run I.
destruct(returning_transaction_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 key (or_introl eq_refl) ltac:(cbn;lia) M R K A Run)as(T & Kt).
exact(conj T(conj Kt(conj(transaction_read_keeps_block_repeat s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key R B (or_introl eq_refl) M A Run)(Tx s t key R T M K A Run I)))).
Qed.

Lemma resident_block (s t:S)key ret:
reached root start block_lookup_tail s ->RM s ->BK s key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->P s ->RM t /\P t.
Proof.
intros Visit Tables Phase Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Same|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(resident_frame s t Tables Same I).
- destruct(resident_frame s mark Tables Entry I)as(Rm & Im).
pose proof(path_mapped _ _ _ _ Map AtMark)as Mm.
pose proof(table_resident_key_frame s mark bs 72 20 key Entry Phase)as Bm.
destruct(returning_block_mark_keeps_resident_key mark marked bs pl rows n bo arr tx log builder msg fence first
key value Mm Rm Bm Key Write)as(Rz & _).
destruct(resident_frame marked before Rz Next(Block mark marked key value Rm Rz Mm Bm Key Write Im))as(Rb & Ib).
destruct(Witness before done_ ret AtWitness Rb Read Ib)as(Rd & Id).
exact(resident_frame done_ t Rd Exit Id).
Qed.

Theorem resident_optional (s t:S)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
TK s key ->BK s key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t /\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(resident_mark s u key Tables Ms Phase B Addr Mark I)as(Ru & Ku & Bu & Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(resident_frame u t Ru Same Iu).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
destruct(resident_frame u mark Ru Entry Iu)as(Rm & Im).
destruct(resident_mark mark marked key Rm Mm (table_resident_key_frame u mark tx 8 20 key Entry Ku)
(table_resident_key_frame u mark bs 72 20 key Entry Bu) AddrM MarkM Im)as(Rz & _ & Bz & Iz).
destruct(resident_block marked last key value AtBlock Rz Bz
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read Iz)as(Rl & Il).
exact(resident_frame last t Rl Exit Il).
Qed.
End Account.
End Qz22f3.

Module Qz22f4.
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
Import Qz8c3 Qz1574 Qz1575 Qz182d Qz22f3 Qz8d7 Qz8b7 Qzd4 Qz3 Qz1 Qz8d5 Qz184 Qz18 Qz81 Qz54 Qz203d Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz16da Qz6a5 Qz159 Qzebc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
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

Lemma owner_set (s t en fin:S)base off key ret:
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
table_resident_key_at s base off 20 key ->
(forall tab,leaf_table_slot s base off tab ->mark_slot en bs tx tab /\has_word en(strlit "t")tab) ->
has_word en(strlit "key")key ->has_word en(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Own s /\P s ->Own t /\P t.
Proof.
intros M Entry Exit (hp & r & H & Slot & R & W & Q) Pick Key V Body (Tables & I).
destruct(Pick _ Slot)as(A & T).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Target:mark_key en(table_address r)key).
{ exists hp,r;split;[change(heap_ptr_at(state_frame en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(truncate_row_frame s en hp r Entry R)(or_intror Q))). }
destruct(mark_tables en fin bs tx msg fence first _ key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) A (linked_mark_support en O _ key Target) T Key V Body)
as(Final & Protected & _).
split;[exact(runtime_tables_frame fin t bs tx msg fence first O Exit Final)|].
refine(Carry s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.

Theorem resident_owner root (start s t:S)key ret:
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->RM s ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x /\P x ->RM y /\Own y /\P y) ->
Own s /\P s ->RM t /\Own t /\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first root start Map
(fun x=>Own x /\P x) _ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E (O0 & I0);split;[exact(runtime_tables_frame x y bs tx msg fence first O E O0)|].
exact(Carry x y (fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_mark_read x y 8 "addr" tx (table_address row)addr
(proj1 M)Ts Slot A Mark)as(en & fin & rv & T & Arg & V & Entry & Body & Exit).
refine(owner_set x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_block_mark x y bs (table_address row) val (proj1 M) Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in A,Input;rewrite A in Input;injection Input as <-.
refine(owner_set x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
End Qz22f4.

Module Qz22f5.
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
Import Qz22f4 Qz3 Qz1 Qz18 Qz185f Qz81 Qz203d Qze97 Qzf0d Qz5 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem resident_frozen {F} root(start s t s0:state 64 F)base key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(resident_owner bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR
(frozen owns base s0) (frozen_owned owns base s0) root start s t key ret Map Visit Tables Phase Block Addr Run _ (conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit (conj Rx Own) Read).
Qed.
End Qz22f5.

Module Qz22f6.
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
Import Qzd65 Qz182f Qz22f5 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz185f Qz1c53 Qz2ac Qz5d5 Qz81 Qz1659 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz1e Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Theorem resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall O:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
exact(resident_frozen (function_body guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
Qed.

Theorem resident_reservations input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
exact(proj1(proj2(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88))).
Qed.
End Qz22f6.

Module Qz22f7.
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
Import Qzd65 Qz1862 Qz182f Qz22f6 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz81 Qz1659 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Keep;split;[unfold contained_word in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.

Theorem resident_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Keep;split;[unfold contained_word in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
End Qz22f7.

Module Qz22f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz211b Qz2290 Qz1 Qzd52 Qz18 Qz1470 Qze97 Qz5 Qz670 Qzc08 Qz146c Qz159 Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Definition mixed_query {F}(s:state 64 F) hp r key :=
storage_query_at s hp r key \/ (w2n heap_limit<=w2n key /\w2n key+table_bytes r<=dimword 64).

Theorem mixed_miss_group {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->has_word s(strlit "key")valuekey ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.

destruct Q as[Q|[High End]].
- exact(miss_group s t hp log target key valuekey ret owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run).
- exact(scratch_miss_group s t hp log target key valuekey ret owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log KV Guard Run).
Qed.
End Qz22f8.

Module Qz22f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd65 Qz2111 Qzd4 Qz156b Qz1384 Qz156e Qz4a Qzd52 Qz1321 Qzdf2 Qzed2 Qz1395 Qz1829 Qz17e4 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz159.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.



Theorem reserved_after_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated (X:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let owns:=fun b len=>base b len \/X b len in
let items:=(old++fresh)++warm in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->heap_ptr_at t top ->
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n top) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(forall b len a,base b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
reusable_instance_group t top owns(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated /\table_address q=table_address m) ->
(forall r m,List.In r next ->List.In m items ->table_address r<>table_address m) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\
runtime_tables_owning t bs tx msg fence first X /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros base owns items Lay Before After Pt Bounds (h & os & fs & ws & Post) Keep Group Cover Ne.
split.
{ refine(extended_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated
Lay Before After Pt _ _ Cover Ne).
- exact Keep.
- exact(group_owners_weaken t top base owns _ (fun b len I=>or_introl I) Group). }
pose proof Lay as(_ & _ & _ & _ & Tx & Fm & Mf & Fh & _ & _ & Bl & Tl & Wl & _).
pose proof Post as(Ph & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bo & To & Wo & Gr & ND & _).
unfold heap_ptr_at in Pt,Ph;rewrite Pt in Ph;injection Ph as <-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
gas_cell t(owner_record o bs tx msg)(record_offset spec)=gas_cell s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(owner_offset_fits o spec I)as B.
pose proof(w2n_lt hp);unfold gas_cell;destruct o;cbn[owner_record]in *.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(From:forall q,List.In q((os++fs)++ws) ->exists m,List.In m items /\table_address q=table_address m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+ destruct(bound_row_address_origin s t bs _ _ _ Bl Bo (Cells block_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+ destruct(bound_row_address_origin s t tx _ _ _ Tl To (Cells transaction_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(bound_row_address_origin s t msg _ _ _ Wl Wo (Cells warm_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
split.
- exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj To(conj Wo(conj _(conj ND Bounds))))))))))))))).
apply(group_owners_weaken t top X owns _ (fun b len I=>or_intror I)).
apply(group_sub t top owns(next++updated));[|exact Group].
intros q I.
destruct(From q I)as(m & Im & E);destruct(Cover m Im)as(r & Ir & Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
rewrite(reusable_address_unique t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)));exact Ir'.
- intros q I b len c k Owned Seg.
exact(proj2(proj1 Group q(List.in_or_app _ _ _(or_introl I))) b len c k (or_intror Owned) Seg).
Qed.

Import ListNotations.

Lemma reserved_before_write {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X:
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let owns:=fun b len=>base b len \/X b len in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first items ->
runtime_tables_owning s bs tx msg fence first X ->
(forall q,List.In q items ->apart_from X q) ->
reusable_instance_group s hp owns(items++(old++fresh)++warm) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
Proof.
intros base owns Lay Ext (h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _ & Bounds) Away.
destruct(Ext hp old fresh warm Lay)as((Items & Pair) & _).
pose proof Lay as(P & _ & _ & _ & _ & _ & _ & _ & _ & _ & L1 & L2 & L3 & Gr & _ & Bound).
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst os fs ws.
split.
- split;[|exact Pair].
intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k [Orig|X0] Seg;[exact(A b len c k Orig Seg)|].
apply List.in_app_or in I as[I|I].
+ exact(Away q I b len c k X0 Seg).
+ exact(proj2(proj1 G q I)b len c k X0 Seg).
- unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
intros b len [I|I];[exact(Bound b len I)|exact(Bounds b len I)].
Qed.
End Qz22f9.

Module Qz22fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd65 Qz2113 Qz22f8 Qz22f9 Qz2121 Qz2120 Qz211c Qz1 Qz156e Qz1669 Qz184e Qzd52 Qz1521 Qz18 Qzed2 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz146c Qz159.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

(* The journal can change. Every disjoint owned range is frozen, even
   on an outer miss followed by publication of the new inner table. *)
Theorem selected_packet_words {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
forall b len x,X b len ->segment_apart b len log journal_bytes ->contained_word b len x ->
memory t x=memory s x.
Proof.
intros RX Away M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(reserved_before_write s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
intros b len x Part;exact(Keep b len x (or_intror Part)).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
intros b len x Part;exact(Keep b len x (or_intror Part)).
Qed.
End Qz22fa.

Module Qz22fb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz229a Qz182f Qz229c Qz211c Qz1c32 Qz210a Qzd4 Qz1 Qz184e Qzd52 Qz1551 Qz1556 Qz18 Qz54 Qz146e Qz154a Qz1535 Qz1566 Qzc08 Qz1557 Qz146d Qz146c Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem receipt_selection {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items in
mapped s ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\state_frame en=state_frame s /\mapped en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros R M Rs Before After Addr Key Table Run.
pose proof Rs as(reg & (count & Count & Cap & (hp & outer & registry & Eq & Grow & Id & Live & Ptr & Keys & Inner)
& Targets & _ & _ & _ & Cover) & Low).
subst address.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & _ & (Row & _) & Owned).
destruct(registered_storage_lookup s t hp outer registry target ret M Row Owned Table Addr Run)
as(en & fin & Frame & Exit & Loc & Body & Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(state_frame en));now rewrite Frame|].
split;[exact(rows_frame_step s en bs pl rows n bo arr tx prior log kb (table_address outer) builder msg fence first lo items Before After Frame Rs)|].
split;[unfold has_word;rewrite Loc by discriminate;exact Addr|].
split;[unfold has_word;rewrite Loc by discriminate;exact Key|].
split;[unfold has_word;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold selected_storage.
assert(J:journal_targets s log(w2n count)(known_journal_table s tx (table_address outer) registry)).
{ intros i I;destruct(Targets i I)as(tab & key & old & A & B & C & T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _ (conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal (@globals 64 _) Frame:globals en=globals s);exact Count.
- exact(transaction_directory_same_frame s en tx hp log kb outer registry Frame Live).
- change(journal_targets(state_frame en)log(w2n count)(known_journal_table(state_frame en)tx(table_address outer)registry));rewrite Frame;exact J.
- change(retained_journal_pointers(state_frame en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(retained_journal_keys(state_frame en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(inner_key_history(state_frame en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.

Theorem receipt_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros M R B L A Addr Key Table Pos Run.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
assert(Keep:gas_cell fin msg 32=gas_cell en msg 32).
{ refine(proj1(proj2(selected_records en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
Me Re Selected B L A Ad K T _ Update))).
destruct Pos as[Created|Pos];[left|now right].
exact(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created). }
unfold gas_cell in *;rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
End Qz22fb.

Module Qz22fc.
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
Import Qz229a Qz229b Qz182f Qz22fa Qzd4 Qz1 Qz184e Qzd52 Qz18 Qzed2 Qz22fb Qzf0d Qz670 Qzc08 Qz146d Qz6a5 Qzd60 Qz8c5 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem receipt_storage_packet {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning s bs tx msg fence first X ->
(forall q,List.In q items ->apart_from X q) ->
forall base len watch,X base len ->w2n msg+176<=w2n base ->contained_word base len watch ->
memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory en=memory s).
refine(selected_packet_words en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
(preserve_reservations_frame s en bs tx msg fence first Entry X RX) Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ destruct RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _);right;lia. }
intro Miss.
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(created_outer_query en bs tx msg fence first hp outer target
(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created) (proj2 Slot) H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(preserve_reservations_frame s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell en tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique en hp top outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qz22fc.

Module Qz22fd.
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
Import Qz229a Qz22f7 Qz1862 Qz182f Qz1c32 Qz210a Qz3 Qz1 Qz1388 Qz44f Qz184e Qz23 Qzd52 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qz129a Qz54 Qz22fc Qze3 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Definition receipt_write_packet_layout {F}(s:state 64 F)msg watch:=
exists bs pl rows n bo arr tx log builder fence first target kb X base len,
runtime_tables_owning s bs tx msg fence first X /\X base len /\w2n msg+176<=w2n base /\contained_word base len watch /\
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
has_word s(strlit "addr")target /\has_word s(strlit "key")kb /\
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) /\
forall account after v,reached body s(function_body guestFn_get_account_optional)account ->
state_frame account=state_frame s ->has_word account(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->
exists prior address lo items,(forall q,List.In q items ->apart_from X q) /\
floored_rows after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem set_storage_packet input ctxt s0 k lower s t msg watch ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
receipt_write_packet_layout s msg watch ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t watch=memory s watch.
Proof.
intros D start Visit U P (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & target & kb & X & base & len & RT & Own & High & Cell &
Tables & Sponge & B & L & Addr & Key & Route & Post) Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
destruct(Post account after v At Entry Arg Read)as(prior & address & lo & items & Away & Ra).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Both:packet_reservations account after bs tx msg fence first (fun _ _=>True) /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
pose proof(resident_packet (fun _ _=>True) input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Kp Kb Arg Ta)as Pass.
split;[exact Pass|left].
apply(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame)).
exact(created_key_keep account after bs tx msg fence first target (fun Y R=>proj1(Pass Y R)) Ca).
- split;[|right;exact Pos].
exact(optional_packet (fun _ _=>True) input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Ta). }
destruct Both as(Pass & Pos).
destruct(Pass X (preserve_reservations_frame s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory account=memory s),
<-(Keep base len watch Own I High Cell),<-(f_equal (@memory _ _) Frame:memory en=memory after).
exact(receipt_storage_packet en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X
Me Re B L Ad K Ox Pos Tail (preserve_reservations_frame after en _ _ _ _ _ Frame X RaX)
Away base len watch Own High Cell).
Qed.
End Qz22fd.

Module Qz22fe.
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
Import Qzd65 Qzd4 Qz3 Qz1b0b Qz1 Qz4a Qzd52 Qzdcd Qz18 Qz2ac Qz81 Qz54 Qz1c2f Qze9a Qzdd3 Qzefe Qz16de Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qz4f.
Import Qz8f2.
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
End Qz22fe.

Module Qz22ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz22ea Qzc06 Qzde Qz8c5 Qzdf2.
Import Qzd65 Qz4f5 Qz1c11 Qz6aa Qzd4 Qz3 Qz1385 Qz1 Qzfbb Qz1388 Qz1c03 Qz1383 Qz1531 Qz4a Qz11ff Qz18 Qzdf7 Qz2ac Qz11fd Qz1024 Qz31e Qz81 Qz55 Qze98 Qzeff Qzefe Qz11fb Qze99 Qze97 Qz5 Qz670 Qzc08 Qzf79 Qz1238 Qz1010 Qz8f2 Qz6ac Qz6a5 Qz159 Qzc3 Qzd60 Qz4f.
Import Qzf0d Qz182f.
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

Local Example receipt_mark_shapes:sget(Qz1024.params(strlit "htab_set"))(strlit "key")=Some One /\
sget(Qz1024.params(strlit "htab_set"))(strlit "value")=Some One.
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
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1531.hset_lookup)as ->.
pose proof(Qz1238.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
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
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1531.hset_lookup)as ->.
pose proof(Qz1238.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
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
destruct(Qz1388.reader_entry u z2 (strlit "stor_lookup") _ _ _ _ _ Cu ltac:(vm_compute;reflexivity) En2 Body2)as(Me & Gl & D & B & C).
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
End Qz22ff.
