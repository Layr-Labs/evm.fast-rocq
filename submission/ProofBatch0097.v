From Candidate Require Import ProofBatch0053 ProofBatch0083 ProofBatch0066 ProofBatch0059 ProofBatch0024 ProofBatch0063 ProofBatch0056 ProofBatch0035 ProofBatch0044 ProofBatch0040 ProofBatch0054 ProofBatch0004 ProofBatch0000 ProofBatch0085 ProofBatch0057 ProofBatch0075 ProofBatch0096 ProofBatch0039 ProofBatch0069 ProofBatch0068 ProofBatch0002 ProofBatch0021 ProofBatch0065 ProofBatch0011 ProofBatch0062 ProofBatch0006 ProofBatch0080 ProofBatch0036 ProofBatch0007 ProofBatch0027 ProofBatch0058 ProofBatch0088 ProofBatch0034 ProofBatch0013 ProofBatch0001 ProofBatch0052 ProofBatch0038 ProofBatch0051 ProofBatch0010 ProofBatch0048 ProofBatch0089 ProofBatch0029 ProofBatch0042 ProofBatch0093 ProofBatch0094 ProofBatch0095 ProofBatch0064 ProofBatch0071 ProofBatch0092 ProofBatch0014 ProofBatch0055 ProofBatch0022 ProofBatch0073 ProofBatch0082 ProofBatch0081 ProofBatch0076 ProofBatch0025 ProofBatch0023 ProofBatch0003 ProofBatch0028 ProofBatch0005 ProofBatch0012 ProofBatch0032 ProofBatch0037 ProofBatch0041 ProofBatch0045 ProofBatch0078 ProofBatch0049 ProofBatch0077 ProofBatch0043 ProofBatch0046 ProofBatch0015 ProofBatch0016 ProofBatch0050 ProofBatch0017 ProofBatch0019 ProofBatch0060 ProofBatch0070 ProofBatch0030 ProofBatch0086 ProofBatch0020 ProofBatch0008 ProofBatch0026 ProofBatch0031 ProofBatch0067 ProofBatch0091 ProofBatch0072 ProofBatch0084 ProofBatch0090.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz2300.
Import Qzd65.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c0d Qz1386 Qz1010 Qz31e Qz123e Qze89 Qz473 Qz8f2 Qz6ac Qzdf7 Qz1024 Qz81 Qz3 Qz18 Qze97 Qz6a5 Qz5 Qzd52.
Import Qz1d09 Qzf0d Qz182f Qz22fe Qz670 Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import Qz1c0e Qz1531 Qz8f Qz14fd Qz40.
Import ListNotations.


Import Qz1c0f Qz2ac Qz137c Qz1380 Qz16a Qz4f Qzeff Qz11ff Qz1238 Qz138a Qz1388 Qzde Qzf0c Qz8b7.


Import Qz55 Qz1c10 Qz1aa4 Qz60c Qz1483 Qz4f5 Qz477 Qze3 Qz2b5 Qz36e.

Import Qz22ff Qz1c11 Qz1c16 Qzd4 Qz1385 Qz54 Qz4a Qze99 Qz1530.
Definition world_read_word {F}(s:state 64 F)(watch:word 64):=
forall site x args b ls rt z v,
lreach read_storage_body s site x ->calls_here site(strlit "ws_get_storage")args ->
Qz81.entry_call x(strlit "ws_get_storage")args b ls rt ->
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
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Fn)as ->.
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
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En skc_lookup)as ->.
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
End Qz2300.

Module Qz2301.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzfe2 Qz1075 Qz3 Qz17c Qz11cf Qz1eee Qz450 Qz44f Qz1a9 Qz23 Qz378 Qzcfc Qz18 Qz8e9 Qz2ac Qz5d5 Qz1067 Qze1 Qz630 Qz81 Qz11c8 Qzefe Qze3 Qz8e8 Qz5 Qz670 Qzc08 Qz1e Qz106e Qz1074 Qz1077 Qz1d13 Qz106d Qz1072 Qz600 Qz632 Qz159 Qz4f Qzc0d Qzab6.
Import Qz629.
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2301.

Module Qz2302.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f08 Qz1c11 Qz1eed Qz1218 Qz1383 Qz44f Qz1a9 Qz4a Qz11ff Qz5d5 Qz1067 Qze1 Qz31e Qz81 Qz8b8 Qz11c8 Qz2300 Qz2301 Qze3 Qz5 Qz670 Qzc08 Qz1010 Qz1e Qz1d13 Qz159 Qz4f Qzc0d.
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

Import Qzd4 Qz1c0f Qz1d4a.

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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark x ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->watched_cache start x base len watch ->
Qz81.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")] b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark x ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
(forall x,lreach read_storage_body s after_storage_mark x ->recipient_cache start x msg) ->
world_read_recipient s msg.
Proof.
intros D start Sys At U P Cut Cache.
exact(dispatch_world_word input ctxt s0 k lower sys s msg 176 (msg+n2w 32)%w D Sys At U P Cut
(fun x L=>watched_recipient _ _ _ (Cache x L))).
Qed.
End Qz2302.

Module Qz2303.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3ae Qz3 Qz318 Qz3ad Qz5be Qz7c1 Qz1067 Qz31e Qz81 Qz5 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import SourceSemantics Parameters.
Import list.
Import Qz2101 Qz1c11 Qz1c13 Qz1c12 Qz1c09 Qz2300 Qz2302 Qz1a9 Qz5d5 Qz1e Qz11c8 Qzc08 Qzdf7 Qz6ac Qz8f2 Qzd4 Qz18 Qz23 Qz2ac Qze3 Qz1010 Qze97 Qz1321.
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

Import Qz670 Qz22fe Qzf0d Qz4a.
Import lemmas.
Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
contained_word base len watch ->24<=len ->(forall hp,heap_ptr_at c hp ->w2n base+len<=w2n hp) ->
world_read_word c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->apart_from(recipient_region msg)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
gas_cell t msg 32=gas_cell c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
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
End Qz2303.

Module Qz2304.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f1a Qz1f0a Qz1f0d Qz1c13 Qz21de Qz2219 Qz227c Qz227d Qz2280 Qz1574 Qz22ec Qz1f20 Qz1c11 Qz227e Qz1f24 Qz1f3a Qz1c0f Qzd4 Qz3 Qz1385 Qz1 Qz150 Qz8d5 Qz16a Qz1388 Qz1531 Qz44f Qz4a Qz23 Qz11ff Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qz630 Qz81 Qz11c8 Qzf19 Qz54 Qze3 Qze97 Qz5 Qzc08 Qz1010 Qz1e Qz8f2 Qz6ac Qz1530 Qz6a5 Qz159 Qz129f Qz8c5 Qzebc Qz1631 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Lemma readable_block_storage_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(cache_owns s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(readable_block_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }
apply(cache_frame_eq fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(cache_read_set en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key (n2w 1) ret
(cache_frame_eq s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
(or_introl SlotE) (linked_mark_support en _ tab key TargetE) Me T Key V Body).
Qed.

Theorem readable_linked_read_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record c tx ->remaining_links c tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\
cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
runtime_message_tables mid bs pl rows n bo arr tx log builder msg fence first /\
gas_cell mid msg 32=gas_cell c msg 32 /\remaining_links mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
assert(Fx:transaction_fields_after_record x1 tx).
{ apply(transaction_field_floor_frame c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & Top & Fit0 & _).
unfold gas_cell;apply U1;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
split;[exact(linked_read_cache x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark)|].
destruct(storage_read_records x1 mid bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
Rx Fx Lx (proj2 Order) Mx (bind_same _ _ _) Mark)as(Rm & Same & Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.

Theorem readable_linked_read_body input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys read_storage_body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
apart_from(fun b n=>(b=tx /\n=72) \/(b=msg /\n=176))item ->
has_word c(strlit "addr")addr ->readable_block c bs addr ->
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
destruct(readable_linked_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb Mc Addr Sk Ord R Fields Links Cache Key Run)
as(mid & last & L & End & Close & A & Km & Cm & Rm & Same & Lm).
refine(call_records_trans c mid t tx msg (conj Same(fun _=>Lm)) _).
refine(call_records_trans mid last t tx msg _ (call_records_frame last t tx msg Close)).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ Mc Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(call_records_frame mid last tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) Mm K Write)as Ck.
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
End Qz2304.

Module Qz2305.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz1f0d Qz1c13 Qz20d7 Qz1f20 Qz6aa Qzd4 Qz3 Qz1 Qz1a9 Qz4a Qz23 Qz18 Qz185f Qz1c4f Qz2ac Qz5d5 Qz81 Qz11c8 Qz22ff Qz2302 Qze3 Qze97 Qz5 Qz670 Qzc08 Qz1e Qz159 Qzd60.
Import Qz22ec Qz2304.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Import Qz182f Qzc54.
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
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
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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

Import Qzf0d.
Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2305.

Module Qz2306.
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
Import Qz4f5 Qz1ac0 Qze68 Qz3 Qz1c2c Qz4a Qzde Qz51 Qz50 Qz2c8 Qz477 Qz1715 Qz1c29 Qz1bef Qz1c2b Qz1b27 Qz18 Qz2ac Qz31e Qz55 Qz1483 Qz5 Qz1010.
Import Qz1895 Qz1d07 Qz1c19 Qz498 Qz173 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition store_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
Definition refund96(p:prog 64):bool:=match p with panLang.Store a e=>slot_write[96]a e |_=>false end.
Lemma store_checked:checked_extra_effects refund96(create_direct store_writers)(function_body guestFn_op_sstore)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1ef4 Qz1aff.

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
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1c19.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite <-Ptr;exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(credit_inv_light stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1c19.credit_lookup Look)as ->.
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
End Qz2306.

Module Qz2307.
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
Import Qz47f Qz2164 Qz1c24 Qz105f Qz12d2 Qz3 Qz1 Qz1d11 Qz189e Qz1899 Qz188a Qz1531 Qz1a9 Qzde Qz1c23 Qz127b Qz1c2d Qz11ff Qz473 Qz1019 Qz1bef Qz1c2b Qz18 Qz186f Qze89 Qz2c Qz123e Qz31e Qz81 Qz54 Qz165f Qz5 Qz1c5c Qz1010 Qz8f2 Qz6ac Qz2306.
Import Qz1d08.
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
forall u r,evaluate(function_body guestFn_op_sstore,h)=(r,u) ->Qz473.finish_or_error r ->qbb s ev rec u) ->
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
state_frame z=state_frame t' ->Qz473.finish_or_error o ->bank_words s z ev rec /\buffered_stack z ev rec).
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
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall k,List.In k Qz1c23.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).


Import Qz4a.
Definition store_table_word {F}(s h:state 64 F) ev rec lower (watch:word 64):=
forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz81.entry_call x f args body ls rt ->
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
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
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
End Qz2307.

Module Qz2308.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Lemma raw_header_source {F}(start st:state 64 F):code start=guest_table ->reached Qz1e.entry_call start header_address_site st ->
exists en si pl raw,reached Qz1e.entry_call start payload_header_body en /\has_word en(strlit "si")si /\gas_cell en si 0=panSem.Word pl /\gas_cell en pl 0=panSem.Word raw /\has_word st(strlit "raw")raw.
Proof.
intros Code At;destruct raw_header_route as(U & Frame & U2 & F2).
destruct(recover_route _ _ _ _ _ _ U2 Code At) as(atbyte & Byte & q & after & [= <-] & Edge & Rem).
destruct(recover_route _ _ _ _ _ _ U Code Byte) as(en & Site & a1 & u & [= <-] & E1 & a2 & v & [= <-] & E2 & Tail).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(pl & ->);destruct(local_field_pointer en(strlit "si")0 pl V) as(si & Si & Object) end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(raw & ->);destruct(local_field_pointer _ (strlit "pl")0 raw V) as(pl2 & Pl & Raw) end.
unfold has_word in Pl;cbn [locals set_var set_locals] in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as <-.
exists en,si,pl,raw;split;[exact Site|split;[exact Si|split;[exact Object|split;[exact Raw|]]]].
inversion Edge;subst;lazymatch goal with E:evaluate(byte_command,atbyte)=(None,?st2)|-_=>unfold has_word;rewrite(lexical_slot after_byte_steps beneficiary_header_mark byte_tail header_address_site (strlit "raw") st2 st (proj2 U2) F2 (eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ Code _ _ Byte)) Rem),(store_byte_locals _ _ _ _ E) end.
lazymatch type of Tail with follows_route _ _ ?bound _ _=>rewrite(lexical_slot before_byte_steps qualified_byte header_raw_tail (Seq byte_command byte_tail) (strlit "raw") bound atbyte (proj2(proj2 U)) Frame (path_code _ _ Code _ _ Site) Tail);apply bind_same end.
Qed.
End Qz2308.

Module Qz2309.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz459 Qz905 Qza1 Qz101e Qz3ae Qz3 Qz1 Qz4ff Qz170 Qz3bc Qz318 Qz19c0 Qz19bf Qz4a Qz51 Qz50 Qz17b Qzc14 Qz8f6 Qz319 Qz3ac Qz2db Qz333 Qz3ad Qz31b Qzb03 Qz4fa Qz3b8 Qz4f9 Qze0 Qz18 Qze8d Qz4a6 Qz67 Qz5be Qz2ac Qz5d5 Qz5f7 Qz787 Qz2308 Qz362 Qz454 Qz5bd Qze1 Qz31e Qz81 Qze3 Qz5 Qz74 Qz1010 Qz1e Qz161d Qz159 Qze6 Qz173 Qz1941 Qz8f Qz63 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* the header record fields h+24 and h+32 below the post-store floor h+40 *)
Definition hinv {F}(s:state 64 F)(hv:word 64)(V:word 64->word_lab 64):=
mapped s /\has_word s(strlit "h")hv /\
(exists hp,heap_ptr_at s hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n heap_limit) /\
forall x,w2n hv+24<=w2n x ->w2n x+8<=w2n hv+40 ->memory s x=V x.

Lemma hinv_frame {F}(s t:state 64 F) hv V hp:hinv s hv V ->mapped t ->has_word t(strlit "h")hv ->
heap_ptr_at t hp ->w2n hv+40<=w2n hp ->w2n hp<=w2n heap_limit ->
(forall x,w2n x+8<=w2n hv+40 ->memory t x=memory s x) ->hinv t hv V.
Proof.
intros(_ & _ & _ & W) Mt Ht P Lo Hi K;split;[exact Mt|split;[exact Ht|split;[exists hp;auto|]]].
intros x A B;rewrite K by lia;exact(W x A B).
Qed.

Definition hstore_ok(a:exp 64):=match fixed_offset(strlit "h")a with Some off=>(40<=?off)&&(off<=?4096)|None=>false end.
Lemma hdr_store_step {F} mk g(t s:state 64 F) a e q hv V:
mk(Seq(panLang.Store a e)q)=false ->caller_path mk g t(Seq(panLang.Store a e)q)s ->hinv s hv V ->
hstore_ok a=true ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I Ok;unfold hstore_ok in Ok;destruct(fixed_offset _ a)as[off|]eqn:Off;[|discriminate Ok].
apply andb_true_iff in Ok as(R1 & R2);apply N.leb_le in R1;apply N.leb_le in R2;assert(Rg:40<=off<=4096)by lia;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(s' & E & P').
destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
exists s';split;[exact P'|split;[|exact L]].
pose proof(fixed_address _ _ _ s hv Off H)as A.
assert(Ad:w2n(hv+n2w off)%w=w2n hv+off)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(hinv_frame s s' hv V hp I(mapped_preserved _ _ _ _ E M));
[unfold has_word;rewrite L;exact H|unfold heap_ptr_at;rewrite G;exact Hp|lia|lia|].
intros x X;exact(store_above s s' a e(hv+n2w off)%w(w2n hv+40)M A ltac:(lia)E x ltac:(lia)).
Qed.

Lemma hdr_dec_step {F} mk g(t s:state 64 F) k sh e q hv V:
mk(Dec k sh e q)=false ->caller_path mk g t(Dec k sh e q)s ->hinv s hv V ->k<>strlit "h" ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
assert(Step:exists v,caller_path mk g t q(set_var k v s))
by(inversion Path;subst;try congruence;eauto).
destruct Step as(v & P').
exists(set_var k v s);split;[exact P'|split;[|intros y Y;exact(set_var_key _ _ _ _(fun Q=>Y(eq_sym Q)))]].
apply(hinv_frame s(set_var k v s)hv V hp I M);[unfold has_word;rewrite set_var_key by exact Nk;exact H|exact Hp|lia|lia|intros;reflexivity].
Qed.

Lemma hdr_raise_step {F} mk g(t s:state 64 F) c eid ex q hv V:
mk(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)=false ->caller_path mk g t(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)s ->hinv s hv V ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I.
destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(s' & E & P').
exists s';split;[exact P'|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[vv|];[|discriminate E].
destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
destruct(negb _).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact(conj I eq_refl).
Qed.

Lemma hdr_bind_step {F} mk g(t s:state 64 F) k sh f args q hv V:
mk(DecCall k sh f args q)=false ->caller_path mk g t(DecCall k sh f args q)s ->hinv s hv V ->k<>strlit "h" ->
f=strlit "alloc" \/f=strlit "block_rlp_length" ->
exists s' hp,caller_path mk g t q s' /\hinv s' hv V /\(f=strlit "alloc" ->has_word s' k hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n heap_limit) /\
forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk Ff;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ Nm Path)as(pc & ls & rt & val & z & Ent & Run & Edge & P').
eexists _,hp;split;[exact P'|cut(forall y,y<>k ->FLOOKUP(locals(set_var k val(set_locals(locals s)z)))y=FLOOKUP(locals s)y);
[intros Ly;cut(hinv(set_var k val(set_locals(locals s)z))hv V /\(f=strlit "alloc" ->has_word(set_var k val(set_locals(locals s)z))k hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n heap_limit));
[intros(A1 & A2);exact(conj A1(conj A2 Ly))|]|intros y Y;rewrite set_var_key by(intro Q;apply Y;exact(eq_sym Q));reflexivity]].
pose proof Ent as(vs & Args & Look & Tick).
destruct Ff as[->| ->].
- destruct(allocator_effect s z(strlit "alloc")args pc ls rt val hp eq_refl M Ent Run Hp Hi)as((top & Top & Grow & Cap) & Keep & _).
pose proof(tracked_return s z(strlit "alloc")args pc ls rt val hp(proj1 M)eq_refl Ent Run Hp)as ->.
split;[|intros _;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|split;[exact Lo|exact Hi]]].
apply(hinv_frame s _ hv V top I);
[exact(mapped_preserved _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))
|unfold has_word;rewrite set_var_key by exact Nk;exact H|exact Top|lia|exact Cap|intros x X;exact(Keep x ltac:(lia))].
- assert(Fn:FLOOKUP guest_table(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(function_body guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(block_rlp_length_frame(set_locals ls(dec_clock s))z hp val M Hp Hi Run)as(Hz & Keep).
split;[|intros Bad;discriminate Bad].
apply(hinv_frame s _ hv V hp I);
[exact(mapped_preserved _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))
|unfold has_word;rewrite set_var_key by exact Nk;exact H|exact Hz|lia|exact Hi|intros x X;exact(Keep x ltac:(lia))].
Qed.

Lemma hdr_zero_step {F} mk g(t s:state 64 F) o k n q hv V z:
mk(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)=false ->
caller_path mk g t(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)s ->hinv s hv V ->
o=Some(None,None) ->has_word s k z ->w2n hv+40<=w2n z ->w2n z<=w2n heap_limit ->w2n n<=4096 ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I -> Kz Zlo Zhi Nb;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(s' & E & P').
exists s';split;[exact P'|].
pose proof E as E';destruct(ordinary_call_exit _ _ _ _ _ E' Logic.I)as(vs & b & ls & rt & val & u & Args & Look & Run & _ & ->).
split;[|reflexivity].
cbn[extra.OPT_MMAP eval]in Args;rewrite Kz in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Gl:globals u=globals s)by exact(memzero_keeps_globals entry u _(proj1 M)Run).
apply(hinv_frame s _ hv V hp I);[exact(mapped_preserved _ _ _ _ Run(M:mapped entry))|exact H|unfold heap_ptr_at;cbn[globals set_locals];rewrite Gl;exact Hp|lia|lia|].
intros x X.
assert(N1:w2n n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(N2:w2n z+w2n n<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Zhi;lia).
assert(N3:w2n x+8<=w2n z \/w2n z+w2n n<=w2n x)by lia.
assert(Dz:has_word entry(strlit "dst")z)by reflexivity.
assert(Nz:has_word entry(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;reflexivity).
pose proof(memzero_separate_range entry z(w2n n)x Dz Nz N1 N2 N3)as Sep.
exact(run_memory_cell(function_body guestFn_memzero)entry x(proj1 M)Sep(_,entry)(reached_root _ _)eq_refl _ _ Run).
Qed.

Definition index_mark(p:prog 64):=match p with
|Seq(panLang.Call _ f(panLang.Load _(Op _[Var Local x;panLang.Const c])::_))_=>
bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(x=strlit "pl") &&(w2n c=?32)
|_=>false end.
Definition after_field_stores:=match header_address_site with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Definition field_stores_walk:=Eval vm_compute in after_field_stores.
Example field_stores_shape:after_field_stores=field_stores_walk.
Proof. vm_compute;reflexivity. Qed.

Lemma at_mark_state {F} mk g(t s:state 64 F) p:caller_path mk g t p s ->mk p=true ->t=s.
Proof. intros P M;inversion P;subst;congruence. Qed.

Definition kept {F}(s:state 64 F)(hv:word 64)(ks:list varname):=
List.Forall(fun k=>exists w,has_word s k w /\w2n hv+40<=w2n w /\w2n w<=w2n heap_limit)ks.
Lemma kept_same {F}(s s':state 64 F) hv ks:locals s'=locals s ->kept s hv ks ->kept s' hv ks.
Proof. intros L K;eapply List.Forall_impl;[|exact K];intros k(w & Hw & B);exists w;split;[unfold has_word;rewrite L;exact Hw|exact B]. Qed.
Lemma kept_other {F}(s s':state 64 F) hv ks k:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->
memb k ks=false ->kept s hv ks ->kept s' hv ks.
Proof.
intros L Nm K;apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(w & Hw & B).
exists w;split;[|exact B];unfold has_word;rewrite L;[exact Hw|].
intros ->;unfold memb in Nm;assert(T:existsb(fun x=>bool_decide(k=x))ks=true)by(apply existsb_exists;exists k;split;[exact Y|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
Lemma kept_add {F}(s s':state 64 F) hv ks k w:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->
has_word s' k w ->w2n hv+40<=w2n w ->w2n w<=w2n heap_limit ->kept s hv ks ->kept s' hv(k::ks).
Proof.
intros L Hw Lo Hi K;constructor;[exists w;auto|].
apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(v & Hv & B).
destruct(decide(y=k))as[->|Ne];[exists w;auto|exists v;split;[unfold has_word;rewrite L by exact Ne;exact Hv|exact B]].
Qed.

Ltac hdr_walk_step P I K :=
lazymatch type of P with caller_path ?mk ?g ?t ?p ?st=>lazymatch p with
|Seq(panLang.Store ?a ?e)?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_store_step mk g t st a e q _ _ eq_refl P I ltac:(vm_compute;reflexivity))as(s' & P' & I' & L');
pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K'
|Dec ?k ?sh ?e ?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_dec_step mk g t st k sh e q _ _ eq_refl P I ltac:(discriminate))as(s' & P' & I' & L');
pose proof(fun Hm=>kept_other _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K'
|Seq(If ?c(panLang.Raise ?eid ?ex)panLang.Skip)?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_raise_step mk g t st c eid ex q _ _ eq_refl P I)as(s' & P' & I' & L');
pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K'
|DecCall ?k ?sh ?f ?args(Seq(panLang.Call ?o(strlit "memzero")[Var Local ?k2;panLang.Const ?n])?q)=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in
let s2:=fresh "s" in let P2:=fresh "P" in let I2:=fresh "I" in let L2:=fresh "L" in let K1:=fresh "K" in let K2:=fresh "K" in
destruct(hdr_bind_step mk g t st k sh f args _ _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' & z & P' & I' & A & L');
destruct(A eq_refl)as(Kz & Zlo & Zhi);
pose proof(kept_add _ _ _ _ k z L' Kz Zlo Zhi K)as K1;clear A P I K L';
destruct(hdr_zero_step mk g t s' o k2 n q _ _ z eq_refl P' I' eq_refl Kz Zlo Zhi ltac:(vm_compute;discriminate))as(s2 & P2 & I2 & L2);
pose proof(kept_same _ _ _ _ L2 K1)as K2;clear P' I' K1 L2 Kz Zlo Zhi;hdr_walk_step P2 I2 K2
|DecCall ?k ?sh(strlit "alloc")?args ?q=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_bind_step mk g t st k sh(strlit "alloc")args q _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' & z & P' & I' & A & L');
destruct(A eq_refl)as(Kz & Zlo & Zhi);
pose proof(kept_add _ _ _ _ k z L' Kz Zlo Zhi K)as K';clear A P I K L' Kz Zlo Zhi;hdr_walk_step P' I' K'
|DecCall ?k ?sh ?f ?args ?q=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_bind_step mk g t st k sh f args q _ _ eq_refl P I ltac:(discriminate)(or_intror eq_refl))as(s' & z & P' & I' & _ & L');
pose proof(fun Hm=>kept_other _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K'
|_=>rewrite(at_mark_state _ _ _ _ _ P ltac:(vm_compute;reflexivity));exact(conj I K)
end end.

Theorem field_stores_to_index {F}(t s:state 64 F) hv V:
caller_path index_mark indexed_transactions t after_field_stores s ->hinv s hv V ->
hinv t hv V /\kept t hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"].
Proof.
intros P I;rewrite field_stores_shape in P;unfold field_stores_walk in P.
assert(K:kept s hv [])by constructor.
hdr_walk_step P I K.
Qed.


Definition site_mark(p:prog 64):=match p with Seq(panLang.Store a v)_=>
match fixed_offset(strlit "h")a,fixed_offset(strlit "raw")v with Some 24,Some 32=>true|_,_=>false end|_=>false end.
Definition header_binding_h:=match find_binding(strlit "h")payload_header_body with Some b=>b|None=>panLang.Skip end.
Definition after_header_alloc:=match header_binding_h with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition site_route:=spine_route index_mark header_address_site.
Definition alloc_route:=spine_route byte_prefix header_binding_h.
Example header_routes:
unique_route site_route index_mark header_address_site indexed_transactions /\
spine_check site_route index_mark index_mark header_address_site=true /\
unique_route alloc_route qualified_byte header_binding_h(Seq byte_command byte_tail) /\
slot_route(strlit "h")(List.tl alloc_route)after_header_alloc=true /\
unique_route(List.tl alloc_route)qualified_byte after_header_alloc(Seq byte_command byte_tail) /\
slot_route(strlit "h")after_byte_steps byte_tail=true /\
header_binding_h=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]after_header_alloc /\
List.hd seq_first alloc_route=binding_tail /\
header_address_site=Seq(panLang.Store(increment(strlit "h")(n2w 24))(increment(strlit "raw")(n2w 32)))
(Seq(panLang.Store(increment(strlit "h")(n2w 32))(increment(strlit "raw")(n2w 52)))after_field_stores) /\
check_marks [] after_header_alloc=true /\writes_other_heap after_header_alloc=true /\
excludes_site mem_init_mark after_fork_routine after_header_alloc=true /\
forallb(excluded_entry site_mark Qz3ad.writer_family)(functions guestAst)=true /\
site_mark header_address_site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition header_alloc_mark(p:prog 64):=match p with
|DecCall k One f[panLang.Const w]_=>bool_decide(k=strlit "h") &&bool_decide(f=strlit "alloc") &&(w2n w=?248)
|_=>false end.
Example header_alloc_closed:
forallb(excluded_entry header_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry header_alloc_mark init_only)(functions guestAst)=true /\header_alloc_mark header_binding_h=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem header_allocation_heap {F}(start a0:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start header_binding_h a0 ->
lower<=clock a0 ->heap_ptr_at a0 hp ->w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct header_alloc_closed as(C & I & Mk).
assert(A:guest_arenas a0).
{ refine(paired_source_arena header_alloc_mark start a0 header_binding_h lower C I eq_refl eq_refl _ _ _ M B U P Mk At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact Lim.
Qed.

(* reach-only: at the transaction-trie call of payload_header, the header record still holds
   h+24 = raw+32 and h+32 = raw+52, below a heap at least h+40 *)
Theorem header_fields_at_index {F}(start pre:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock pre ->
reached Qz1e.entry_call start indexed_transactions pre ->
exists st hv raw,reached Qz1e.entry_call start header_address_site st /\has_word st(strlit "raw")raw /\
has_word st(strlit "h")hv /\has_word pre(strlit "h")hv /\
memory pre(hv+n2w 24)%w=panSem.Word(raw+n2w 32)%w /\memory pre(hv+n2w 32)%w=panSem.Word(raw+n2w 52)%w /\
kept pre hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"] /\
exists hp,heap_ptr_at pre hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U Sv Tpre Rpre.
destruct header_routes as(U1 & S1 & U2 & Sl2 & U2r & Sl3 & Hb & Hd & Hs & Marks & Pure & NoMem & Excl & Obs).
destruct raw_header_route as(_ & _ & Ub & _).
destruct output_floor_checks as(_ & Closed & _).
destruct(recover_route _ _ _ _ start pre U1(proj1 M)Rpre)as(st & Rst & Route).
pose proof(path_mapped _ _ _ _ M Rst)as Mst.
pose proof(lexical_prefix _ _ _ _ _ st pre U1 S1(proj1 Mst)Route)as Lp.
(* the h value at the site, from its allocation *)
destruct(recover_route _ _ _ _ start st Ub(proj1 M)Rst)as(atb & Rb & Route2).
pose proof(route_reaches _ _ _ _ _ Route2)as R2.
destruct Route2 as(q1 & aft & [= <-] & Eb & Rest2).
destruct(recover_route _ _ _ _ start atb U2(proj1 M)Rb)as(a0 & Ra0 & Route3).
pose proof(route_reaches _ _ _ _ _ Route3)as R3.
assert(Ta0:lower<=clock a0)by(pose proof(path_clock_bound _ _ _ _(reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2(cut_path_reaches _ _ _ _ _ Lp))));lia).
assert(Ar:alloc_route=binding_tail::List.tl alloc_route)by(vm_compute;reflexivity).
rewrite Ar in Route3,U2;destruct Route3 as(q0 & b0 & D0 & Edge0 & Rest3).
rewrite Hb in D0,Edge0,U2;cbn[descend]in D0;injection D0 as <-.
pose proof(path_code _ _(proj1 M)_ _ Ra0)as C0.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ a0 b0 U2 C0 Edge0)as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite C0,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st0)=_=>destruct(heap_alloc_return st0 z _ ret C0 eq_refl Call)as(p & Ptr & Space & Lim & -> & Mem & G) end.
change(heap_ptr_at a0 p)in Ptr.
assert(Ma0:mapped a0)by exact(path_mapped _ _ _ _ M Ra0).
pose proof(header_allocation_heap start a0 lower p M B U Sv Ra0 ltac:(lia) Ptr)as Pl.
specialize(Space Pl).
set(b0:=set_var(strlit "h")(ValWord p)(set_locals(locals a0)z))in *.
(* h at the site *)
assert(Hb0:has_word b0(strlit "h")p)by(unfold b0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]).
pose proof(lexical_slot _ _ _ _(strlit "h")b0 atb U2r Sl2(path_code _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ Ra0 Edge0))Rest3)as K1.
inversion Eb;subst;match goal with E:evaluate(byte_command,atb)=(None,?a2)|- _=>
pose proof(store_byte_locals _ _ _ _ E)as K2;
pose proof(lexical_slot after_byte_steps beneficiary_header_mark byte_tail header_address_site(strlit "h")a2 st(proj2 Ub)Sl3
(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _(proj1 M)_ _ Rb))Rest2)as K3 end.
assert(Hst:has_word st(strlit "h")p)by(unfold has_word in *;rewrite K3,K2,K1;exact Hb0).
(* the heap floor at the site *)
pose proof(reached_child _ _ _ _ _ _ Ra0 Edge0)as Rb0.
pose proof(path_code _ _(proj1 M)_ _ Rb0)as Cb0.
assert(NoInit:forall q st0 args,reached after_header_alloc b0 q st0 ->calls_here q(strlit "mem_init")args ->False).
{ intros q st0 args R Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cb0 NoMem R)as Absent.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
change(w2n(n2w 248:word 64))with 248 in Space.
assert(Fb:pointer_property(above_floor(w2n p+248))b0).
{ exists(heap_next p(n2w 248));split;[unfold b0;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|lia]. }
assert(Rs:reached after_header_alloc b0 header_address_site st).
{ exact(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Rest3)R2). }
destruct(runtime_heap_floor after_header_alloc b0(w2n p+248)Cb0 NoInit site_mark Excl Marks Pure Fb header_address_site st Rs Obs)
as(hs & Hs0 & Lhs & Uhs).
(* the two stores *)
rewrite Hs in Lp.
pose proof(fun H=>after_seq_path _ _ _ _ _ _ H Lp)as X1;specialize(X1 eq_refl);destruct X1 as(st1 & E1 & Lp1).
pose proof(fun H=>after_seq_path _ _ _ _ _ _ H Lp1)as X2;specialize(X2 eq_refl);destruct X2 as(st2 & E2 & Lp2).
destruct(raw_header_source start st(proj1 M)Rst)as(en & si & pl & raw & _ & _ & _ & _ & Raw).
destruct(stored_word _ _ _ _ _ _(increment_eval _ _ _ _ Hst)(increment_eval _ _ _ _ Raw)E1)as(_ & W1 & K1').
destruct(store_keeps_bindings _ _ _ _ E1)as(L1 & G1).
assert(Hst1:has_word st1(strlit "h")p)by(unfold has_word;rewrite L1;exact Hst).
assert(Raw1:has_word st1(strlit "raw")raw)by(unfold has_word;rewrite L1;exact Raw).
destruct(stored_word _ _ _ _ _ _(increment_eval _ _ _ _ Hst1)(increment_eval _ _ _ _ Raw1)E2)as(_ & W2 & K2').
destruct(store_keeps_bindings _ _ _ _ E2)as(L2 & G2).
assert(Off24:w2n(p+n2w 24)%w=w2n p+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Off32:w2n(p+n2w 32)%w=w2n p+32)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:(p+n2w 24)%w<>(p+n2w 32)%w)by(intro Q;apply(f_equal(@w2n 64))in Q;lia).
assert(I2:hinv st2 p(memory st2)).
{ split;[exact(mapped_preserved _ _ _ _ E2(mapped_preserved _ _ _ _ E1 Mst))|split;[unfold has_word;rewrite L2;exact Hst1|split;[|intros;reflexivity]]].
exists hs;split;[unfold heap_ptr_at;rewrite G2,G1;exact Hs0|split;[lia|exact Uhs]]. }
pose proof(field_stores_to_index pre st2 p(memory st2)Lp2 I2)as((_ & Hpre & Floor & Words) & Kp).
exists st,p,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hpre|split;[|split;[|split;[exact Kp|exact Floor]]]]]]].
- rewrite(Words(p+n2w 24)%w ltac:(lia) ltac:(lia)),K2' by exact Ne;exact W1.
- rewrite(Words(p+n2w 32)%w ltac:(lia) ltac:(lia));exact W2.
Qed.



(* the h local is unchanged from the header-copy tail to the transaction-trie call *)
Fixpoint has_index_site(p:prog 64):bool:=index_mark p || match p with
|Seq a b|If _ a b=>has_index_site a || has_index_site b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_index_site b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_index_site b |_=>false end.
Definition index_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_index_site(fst(snd(snd d))))(functions guestAst))).
Definition index_free f:=negb(memb f index_callers).
Example index_free_checks:
forallb(excluded_entry index_mark index_free)(functions guestAst)=true /\
forallb(excluded_entry no_mark index_free)(functions guestAst)=true /\
excludes_site no_mark index_free limit_store_tail=true /\
keeps_local(strlit "h")limit_store_tail && nobind(strlit "h")limit_store_tail=true /\
index_mark indexed_transactions=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma h_kept_to_index {F}(p pre:state 64 F):code p=guest_table ->
reached limit_store_tail p indexed_transactions pre ->FLOOKUP(locals pre)(strlit "h")=FLOOKUP(locals p)(strlit "h").
Proof.
destruct index_free_checks as(Ex & Calls & Root & Keep & Mk).
intros C R;destruct(activation_split _ _ _ _ R)as[Lr|(q & s & f & args & b & ls & rt & Rq & Here & Enter & Lb)].
- exact(lreach_lkeep _ _ _ _ _ Keep Lr).
- exfalso.
assert(Cq:excludes_site no_mark index_free q=true).
{ clear -Rq C Root Calls;induction Rq;[exact Root|].
exact(exclusion_step no_mark index_free Calls _ _ _ _(path_code _ _ C _ _ Rq)H IHRq). }
assert(Fr:index_free f=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cq;
try(apply andb_true_iff in Cq;tauto).
destruct o as[[dst [[tag [k hh]]|]]|];try exact Cq;apply andb_true_iff in Cq;tauto. }
pose proof(path_code _ _ C _ _ Rq)as Cs.
pose proof(excluded_body index_mark index_free Ex s f args b ls rt Cs Enter Fr)as Eb.
pose proof(excluded_reach index_mark index_free Ex b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as No.
congruence.
Qed.
End Qz2309.

Module Qz230a.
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
Import extra.
Import Qz1 Qz450 Qz2309 Qz44f Qz4a Qz23 Qz8fe Qzd31 Qzc4e Qzc51 Qzb1d Qzb01 Qzd2e Qzb5c Qzb1e Qzb03 Qzae6 Qz927 Qz18 Qz2ac Qz5d5 Qz787 Qzb02 Qz362 Qz8ff Qz82c Qz320 Qze1 Qz81 Qz8b8 Qz55 Qz3ab Qzd2f Qzc4d Qzc4c Qz12c4 Qzb5f Qzd38 Qze3 Qz5 Qz1e Qzb5b Qz8f3 Qz159 Qzd36 Qzae5 Qz8f Qz4f.
Import Qzc54 Qz5be Qz2db Qz319 Qz7c1 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma kept_word {F}(s:state 64 F) hv ks k:kept s hv ks ->List.In k ks ->exists w,has_word s k w /\w2n hv+40<=w2n w /\w2n w<=w2n heap_limit.
Proof. intros K I;exact(proj1(List.Forall_forall _ _)K k I). Qed.

Example request_tail_shape:after_request_encoding=
Seq(panLang.Call(Some(None,None))(strlit "compute_requests_hash")[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")])
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 64)]);panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 72)]);Var Local(strlit "bh")])
(panLang.Return(Var Local(strlit "h")))).
Proof. vm_compute;reflexivity. Qed.

Lemma call_keeps_locals {F} f args q(s t:state 64 F) r:
evaluate(Seq(panLang.Call(Some(None,None))f args)q,s)=(r,t) ->normal_or_return r ->
exists u,locals u=locals s /\evaluate(q,u)=(r,t).
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(None,None))f args,s))as[r1 u1]eqn:E1.
destruct r1 as[r1|].
- injection E as <- <-.
destruct(ordinary_call_exit _ _ _ _ _ E1 N)as(vs & p & ls & rt & v & u & _ & _ & _ & Bad & _);discriminate Bad.
- destruct(ordinary_call_exit _ _ _ _ _ E1 Logic.I)as(vs & p & ls & rt & v & u & _ & _ & _ & _ & ->).
exists(set_locals(locals s)u);split;[reflexivity|exact E].
Qed.

Lemma request_tail_returns_h {F}(u t:state 64 F) ret hv:has_word u(strlit "h")hv ->
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),t) ->ret=ValWord hv.
Proof.
intros H E;rewrite request_tail_shape in E.
destruct(call_keeps_locals _ _ _ _ _ _ E Logic.I)as(u1 & L1 & E1).
destruct(call_keeps_locals _ _ _ _ _ _ E1 Logic.I)as(u2 & L2 & E2).
rewrite evaluate_eqn in E2;cbn[evaluate_body eval]in E2.
assert(H2:FLOOKUP(locals u2)(strlit "h")=Some(ValWord hv))by(rewrite L2,L1;exact H).
rewrite H2 in E2;destruct(_ <=? _)%N in E2;[injection E2 as <- _;reflexivity|discriminate E2].
Qed.

Example request_tail_floor_checks:check_marks [] after_request_encoding=true /\writes_other_heap after_request_encoding=true /\
excludes_site mem_init_mark after_memory_init after_request_encoding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem header_beneficiary_return input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->
(forall x,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si) ->w2n si+96<=w2n pl ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
ret=ValWord hdr /\exists st raw,reached Qz1e.entry_call start header_address_site st /\has_word st(strlit "raw")raw /\
has_word st(strlit "h")hdr /\memory fin(hdr+n2w 24)%w=Word(raw+n2w 32)%w /\allocated_through(w2n hdr+40)(globals fin).
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Keys Gap Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(payload_header_scratch_layout start en M B Site)as Layout.
destruct(payload_copy_older_words en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p & z & At & Tail & Key & Row & Mem1).
pose proof(header_copy_heap_floor en p (w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(older_words_at_indexed_transactions p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T & Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(transaction_digest_at_reached_call en fin pre hdr ret Me Hp Cap Run To)as(dst & Dest & Low & Fit).
destruct(withdrawal_digest_at_reached_transaction_trie en fin pre hdr ret Me Hp Cap Run To)as(wd & W & L & Bw).
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(header_trie_payload_slot en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
destruct(returning_trie_descriptor_loads pre last pl arr n ret Pl A N End)as(ReadA & ReadN).
destruct Credit as(mark & HpM & Grow);assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(V j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len ltac:(lia) Range)Nz))). }
pose proof(reached_return_time _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
(* the header record words at the transaction-trie call *)
destruct(header_fields_at_index start pre lower M B Prior Saved ltac:(pose proof(evaluate_clock _ _ _ _ End);lia) Here)
as(st & hv & raw & Rst & Raw & Hst & Hpre & W24 & W32 & Kp & hp & Hhp & HpLo & HpHi).
pose proof(h_kept_to_index p pre(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Site At))Next)as Hk.
unfold has_word in Hpre,Key;rewrite Hk,Key in Hpre;injection Hpre as <-.
destruct(kept_word _ _ _(strlit "txr")Kp ltac:(cbn;tauto))as(txr & Ht & TxLo & _).
unfold has_word in Ht,Dest;rewrite Dest in Ht;injection Ht as <-.
destruct(kept_word _ _ _(strlit "wr")Kp ltac:(cbn;tauto))as(wr & Hw & WrLo & _).
unfold has_word in Hw,W;rewrite W in Hw;injection Hw as <-.
set(top:=(hdr+n2w 40)%w).
assert(Top:w2n top=w2n hdr+40)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot8:(hdr+n2w 24+n2w 8)%w=(hdr+n2w 32)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Tp:sponge_block_table pre top).
{ exact(sponge_block_table_frame pre pre hdr top T ltac:(lia) eq_refl eq_refl(fun _ _ _=>eq_refl)). }
assert(Ap:allocated_through(w2n top)(globals pre))by(exists hp;split;[exact Hhp|lia]).
assert(OrdA:0<n ->descriptor_order start top arr).
{ intros Pos;destruct(Ord Pos)as(_ & [Le|Kx]);[lia|right;exact Kx]. }
assert(OrdS:descriptor_order start top(hdr+n2w 24)%w).
{ right;intros x X;pose proof(Keys x X);lia. }
assert(Pair:remembered_pair pre(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w)by(split;[exact W24|rewrite Slot8;exact W32]).
destruct(transaction_trie_keeps_pair input ctxt s0 k pre last top dst wd arr n mark ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w
D Here End Ap Tp Dest ltac:(lia) Fit W HpM ReadA ReadN OrdA Bound ltac:(lia) Vpre Prior Saved OrdS ltac:(lia) ltac:(lia) Pair ltac:(lia))
as(b & Path & Rest & Out & CreditB & Loc & Tab & PairB).
pose proof(reached_trans _ _ _ _ _ _ Here Path)as Hb.
destruct(returning_withdrawals_pair input ctxt s0 k b last top wd ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w
D Hb CreditB Out ltac:(lia) ltac:(pose proof(w2n_lt heap_limit);lia) Tab Prior Saved OrdS ltac:(lia) ltac:(lia) PairB Rest ltac:(lia))
as(u & last' & More & Finish & Fl & Pu).
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Path More))as PB.
pose proof(reached_trans _ _ _ _ _ _ Site PB)as Bs.
destruct(request_encoding_prefix u last' top ret(path_mapped _ _ _ _ M Bs)Fl Finish)
as(base & hp2 & m & u2 & lastu & HitU & U & SmallN & Reqs & Hu & LowBase & Space & Prefix & Lk & Keep2).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Path More)HitU)as PU.
pose proof(header_hash_caller_slots pre u2(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(late_digest_at_transaction_trie true en fin pre hdr ret Me Hp Cap Run To)as(rh & R & RL & RF).
destruct(late_digest_at_transaction_trie false en fin pre hdr ret Me Hp Cap Run To)as(bh & BH & BL & BF).
destruct(kept_word _ _ _(strlit "rh")Kp ltac:(cbn;tauto))as(rh' & Hr' & RhLo & _).
unfold has_word in Hr',R;cbn[digest_key]in R;rewrite R in Hr';injection Hr' as <-.
destruct(kept_word _ _ _(strlit "bh")Kp ltac:(cbn;tauto))as(bh' & Hb' & BhLo & _).
unfold has_word in Hb',BH;cbn[digest_key]in BH;rewrite BH in Hb';injection Hb' as <-.
assert(Ru:has_word u2(strlit "rh")rh)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact R).
assert(Bu:has_word u2(strlit "bh")bh)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact BH).
assert(Hu2:has_word u2(strlit "h")hdr)by(unfold has_word;rewrite(Slots _ (or_intror(or_intror(or_introl eq_refl))));rewrite Hk;exact Key).
pose proof(header_hash_suffix_prefix u2 lastu base hp2 m rh bh top ret(path_mapped _ _ _ _ M Us)
(request_hash_sha_globals start u2 M B Us)(request_hash_keccak_layout start u2 M B Us)
Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)ltac:(lia)ltac:(pose proof(w2n_lt heap_limit);lia)ltac:(lia)ltac:(pose proof(w2n_lt heap_limit);lia)Prefix ltac:(lia)U)as Out2.
destruct header_hash_spine as(Closed & Spine & _).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed payload_header_body Spine en u2 after_request_encoding(proj1 Me)(reached_trans _ _ _ _ _ _ To PU)eq_refl)as Path0.
destruct(caller_path_exit_memory _ _ _ _ _ Path0 _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold memory_globals in Data;injection Data as Mem G.
split;[exact(request_tail_returns_h u2 lastu ret hdr Hu2 U)|].
exists st,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|]]].
destruct Pu as(P24 & _).
split;[rewrite Mem,Out2,Keep2;[exact P24|..];lia|].
destruct request_tail_floor_checks as(Mk1 & Pu1 & No1).
assert(Fu:allocated_through(w2n hdr+40)(globals u2))by(exists hp2;split;[exact Hu|destruct Space;lia]).
pose proof(returning_marked_heap_floor _ u2 lastu _ ret(path_code _ _(proj1 M)_ _ Us)Mk1 Pu1 No1 Fu U)as Fl2.
rewrite G;exact Fl2.
Qed.
End Qz230a.

Module Qz230b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qzbac Qz8e8 Qz17c Qz1c6.
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb Qzbe6 Qzbe8 Qz625.
Import Qzbe9.
Theorem setup_attempt_raw_payload input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,(exists raw,memory b pl=Word raw /\w2n sponge_frontier<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si) /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,sourceBase<=lo /\valid_input_witness_rows b si arr count lo /\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qz450.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & RawC & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
fold si in RawC;fold pl in RawC.
assert(GapRaw:w2n((base+n2w 62)+n2w 32)%w+27<=w2n si)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;exact Gap).
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(RawFront:w2n sponge_frontier<=w2n((base+n2w 62)+n2w 32)%w).
{ rewrite <-WORD_ADD_ASSOC,word_add_n2w,frame_slot_offset by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia);lia. }
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exists(base+n2w 62)%w;split;[rewrite MemB,Saved by lia;exact RawC|exact(conj RawFront GapRaw)]|];split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.
* split;[lia|split].
{ intros digits Before.
destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)
as(w & Startup & _ & limit & DigitHeap & Fits & _).
unfold heap_ptr_at in Before,Startup;rewrite Before in Startup;injection Startup as <-.
rewrite Hp in DigitHeap;injection DigitHeap as <-;lia. }
destruct(installed_input_witness_rows input ctxt s0 k d c D At Dec)
as(original & Origin & _ & arr & count & Rows & top & Top & Fit).
unfold heap_ptr_at in Origin;rewrite Hp in Origin;injection Origin as <-.
rewrite Hfin in Top;injection Top as <-;fold si in Rows.
exists (w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia. }
split;[|lia].
apply(valid_input_witness_rows_frame c b si arr fin count (w2n base) ltac:(lia) ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End Qz230b.

Module Qz230c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qzbac Qz8e8 Qz17c Qz1c6.
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb.
Import Qzbe9 Qzbed Qzbec Qzbf6 Qzbf7 Qzbf8 Qz88f Qz6ad Qz881 Qzbe6 Qzc45 Qzbe4 Qzc43 Qzc1c Qz930 Qzc1b Qzc3f.
Import Qzc46 Qz230b.
Theorem attempt_raw_payload input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
exists si pl raw,has_word u(strlit "si")si /\memory u si=Word pl /\memory u pl=Word raw /\w2n sponge_frontier<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_raw_payload input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & (raw & RawB & GapR) & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
pose proof(valid_input_witness_rows_frame b db si arr fin count lo ltac:(lia) Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(setup_decodes_registered_witness db u si arr sponge_state_address sponge_pad_address out
count m lo (w2n si) (w2n fin) initialized_attempt_tail
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia) Extent RowOrder
As Ap ltac:(lia) ltac:(lia) ltac:(lia) SiSpan Rdb Mk)
as(tab & z0 & finish & en & last0 & hash & decoded & _ & Route & Code & _ & _ & _ & _ & _ & _ &
ws & bs & Forest & Pointer & Registry & RegistryRange & RegistryLow & RowsLow & Protect).
pose proof(setup_tail_state finish u Code Route)as Equal;subst finish.
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,raw;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[rewrite Keep by lia;exact RawB|exact GapR].
Qed.
End Qz230c.

Module Qz230d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc49 Qzc47 Qz96d Qzc4a Qz876 Qz6ad Qz877 Qze3 Qz81 Qze1 Qz31e Qz42 Qz56 Qz55 Qz3 Qz5 Qz1 Qz1c5 Qz44a Qz2d2 Qzd4 Qze6 Qz8eb.
Import Qz318 Qz32b Qz13d0 Qz32a Qz1e Qz13d1 Qz13fc Qz8ea Qzc46 Qz230c Qz1628 Qzd3b.
Import SourceSemantics Parameters.
Import Qz3b8 Qze3 Qz4ff Qz173 Qz18 Qz450 Qz23 Qz1.
Import lemmas.
Import Qz44f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the payload_header binding is reached at most once *)
Definition payload_binding_mark(p:prog 64):=match p with
| DecCall _ _ f _ _=>bool_decide(f=strlit "payload_header") |_=>false end.
Example payload_binding_unique_check:
forallb(excluded_entry payload_binding_mark outside_execute)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated payload_binding_mark outside_execute p)) Qz1e.entry_call=[] /\
payload_binding_mark header_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem unique_header_binding_state {F}(start s t:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start header_binding s ->
reached Qz1e.entry_call start header_binding t ->s=t.
Proof.
intros C A B;destruct payload_binding_unique_check as(Closed & Static & Mark).
exact(unique_marked_state _ _ Closed Qz1e.entry_call start header_binding s t C Static Mark A B).
Qed.

(* the payload object's raw pointer at the payload_header binding ends 27 bytes below the input object *)
Theorem header_binding_raw input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->
forall si pl,has_word h(strlit "si")si ->memory h si=Word pl ->
exists raw,memory h pl=Word raw /\w2n sponge_frontier<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Root si pl Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si' & pl' & fin & key & Si' & Pl & Obj' & _ & _ & _ & _ & _ & Desc).
destruct Desc as(Size & arr & n & Pa & Nu & N & _).
destruct(header_binding_scan_data st h pl' arr n (path_code _ _ C _ _ Reach) Pl Pa Nu ltac:(lia) Route)
as(_ & Mem & _ & _ & _ & Loc).
destruct(attempt_raw_payload input ctxt s0 k st D Reach)as(si2 & pl2 & raw & S2 & O2 & R2 & G2).
unfold has_word in Si,S2;rewrite Loc,S2 in Si;injection Si as ->.
rewrite Mem,O2 in Obj;injection Obj as ->.
exists raw;rewrite Mem;exact(conj R2 G2).
Qed.
End Qz230d.

Module Qz230e.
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
Import Qze1 Qz55 Qz4ff Qzc14 Qz318 Qz1011 Qz6f8 Qz624 Qz625 Qzd2a.
Import Qzc63 Qzc60 Qzcac Qz1918 Qz191c Qz191a Qz191b Qzd3e Qz191f Qz18f9 Qz1628 Qz191e Qz2309 Qz230a Qz8f5 Qz230d Qz2308 Qz44a Qz8ea Qz42 Qz31e Qz8f4 Qze3 Qz787 Qz23 Qz450 Qz44f Qz191d Qzc49.
Import Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc5e Qz9f Qz1bf Qzf0 Qz74 Qz786 Qz2e9 Qzfc Qz4fa Qz51 Qz1c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the hdr local survives from the payload_header binding to the execute_block call *)
Local Definition hdr_to_execution(p:prog 64):=forall F(s caller:state 64 F),
code s=guest_table ->reached p s exec_call caller ->
FLOOKUP(locals caller)(strlit "hdr")=FLOOKUP(locals s)(strlit "hdr").
Local Lemma hdr_seq p q:excludes_site ProofBatch0077.Qz1918.exec_marker outside_system p=true ->
keeps_local(strlit "hdr")p=true ->hdr_to_execution q ->hdr_to_execution(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(excluded_reach _ _ ProofBatch0077.Qz1918.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);exact(keeps_local_sound _ (p,s) Frame _ _ W (or_introl eq_refl))end.
Qed.
Local Lemma hdr_binding key sh f args q:outside_system f=true ->key<>strlit "hdr" ->
hdr_to_execution q ->hdr_to_execution(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ ProofBatch0077.Qz1918.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(excluded_reach _ _ ProofBatch0077.Qz1918.outside_constructor _ _ _ _ (child_code _ _ _ _ C E) No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma hdr_decl key sh exp q:key<>strlit "hdr" ->hdr_to_execution q ->hdr_to_execution(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem execution_caller_header_slot:hdr_to_execution constructor_tail.
Proof.
assert(Stop:hdr_to_execution execute_suffix)by(intros F s caller C Path;rewrite(execute_suffix_caller s caller C Path);reflexivity).
repeat first[exact Stop|apply hdr_seq;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply hdr_binding;[vm_compute;reflexivity|discriminate|]|apply hdr_decl;[discriminate|]].
Qed.

Local Lemma environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.
Local Example environment_header_slot:slot_route(strlit "hdr")after_alloc_to_execute setup_after_alloc=true.
Proof. vm_compute;reflexivity. Qed.

(* the block environment stores before the beneficiary copy *)
Local Definition heads:=match environment_prefix with Seq a (Seq b (Seq c (Seq d (Seq e _))))=>[a;b;c;d;e] |_=>[] end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0) end.
Local Example prefix_shape:environment_prefix=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq write_beneficiary beneficiary_prefix)))).
Proof. vm_compute. reflexivity. Qed.

Lemma environment_alloc_locals {F}(s t:state 64 F):mapped s ->evaluate(env_alloc,s)=(None,t) ->locals t=locals s.
Proof.
intros M E;unfold env_alloc in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
reflexivity.
Qed.

Lemma environment_store_step {F}(s t:state 64 F) off e q be:off<120 ->mapped s ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->
evaluate(Seq(panLang.Store(be_address off)e)q,s)=(None,t) ->
exists u,evaluate(q,u)=(None,t) /\mapped u /\locals u=locals s /\globals u=globals s /\
forall a,w2n a+8<=w2n be ->memory u a=memory s a.
Proof.
intros K M B Fit Run;destruct(seq_done _ _ _ _ Run)as(u & S & R).
destruct(environment_store_words off e K F s u be M B Fit S)as(G & W).
exists u;split;[exact R|split;[exact(mapped_preserved _ _ _ _ S M)|split;[exact(proj1(store_keeps_bindings _ _ _ _ S))|exact(conj G W)]]].
Qed.

Theorem environment_beneficiary_word {F}(s t:state 64 F) hp fp sp hdr key:mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "hdr")hdr ->w2n hdr+32<=w2n hp ->memory s(hdr+n2w 24)%w=Word key ->
evaluate(before_mark(before_call "execute_block")environment_setup,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\memory t(hp+n2w 32)%w=Word key.
Proof.
intros M P O H Low K Run.
change(evaluate(Seq panLang.Skip(Seq env_alloc(Seq clear_environment environment_prefix)),s)=(None,t)) in Run.
destruct(seq_done _ _ _ _ Run) as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(seq_done _ _ _ _ R) as(b & Alloc & Rest).
destruct(seq_done _ _ _ _ Rest) as(c & Clear & Writes).
destruct(environment_block_frontier s b hp fp sp M P O Alloc) as(B & _ & _ & Fit & Mem).
pose proof(environment_alloc_locals s b M Alloc)as Lb.
assert(Mb:=mapped_preserved _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 120)));lia).
pose proof(mapped_preserved _ _ _ _ Clear Mb)as Mc.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 Mb) Look (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(lia) Body) as(G & W).
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord hp));rewrite G;exact B).
assert(Kc:forall a,w2n a+8<=w2n hp ->memory(set_locals(locals b)mid)a=memory s a).
{ intros a L;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia]. }
rewrite prefix_shape in Writes.
destruct(environment_store_step _ _ 0 _ _ hp ltac:(lia) Mc Bc Room Writes)as(d1 & W1 & M1 & L1 & G1 & K1).
destruct(environment_store_step _ _ 8 _ _ hp ltac:(lia) M1 ltac:(rewrite G1;exact Bc) Room W1)as(d2 & W2 & M2 & L2 & G2 & K2).
destruct(environment_store_step _ _ 16 _ _ hp ltac:(lia) M2 ltac:(rewrite G2,G1;exact Bc) Room W2)as(d3 & W3 & M3 & L3 & G3 & K3).
destruct(environment_store_step _ _ 24 _ _ hp ltac:(lia) M3 ltac:(rewrite G3,G2,G1;exact Bc) Room W3)as(d4 & W4 & M4 & L4 & G4 & K4).
assert(Slot:w2n(hdr+n2w 24)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
apply(beneficiary_at_block_setup d4 t hp hdr key M4);[rewrite G4,G3,G2,G1;exact Bc|unfold has_word;rewrite L4,L3,L2,L1;change(FLOOKUP(locals b)(strlit "hdr")=Some(ValWord hdr));rewrite Lb;exact H|exact Room| |exact W4].
rewrite K4,K3,K2,K1,Kc by exact Slot;exact K.
Qed.

Import Qz5d5.
Theorem execute_block_beneficiary_range_cut input ctxt s0 k before lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock before ->reached Qz1e.entry_call start exec_call before ->
exists st raw be hdr,reached Qz1e.entry_call start header_address_site st /\has_word st(strlit "raw")raw /\
has_word st(strlit "h")hdr /\has_word before(strlit "hdr")hdr /\
FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\memory before(be+n2w 32)%w=Word(raw+n2w 32)%w /\
w2n sponge_frontier<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n hdr /\allocated_through(w2n hdr+40)(globals before).
Proof.
intros D start Prior Saved Cut A.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h2 & bindings & rt & To2 & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h2 D To2)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(header_input_before_payload input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront & Gap & SiDigit & Keys).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act Ar)as(_ & Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:has_word e(strlit "si")si) end.
{ unfold has_word;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(header_beneficiary_return input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(path_clock_bound _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))
as(-> & st & raw & Rst & Raw & Hst & W & Fl).
destruct(raw_header_source start st (proj1 M) Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold has_word in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(payload_header_binding_entry start en3 (proj1 M) En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(unique_header_binding_state start h3 h2 (proj1 M) To3 To2)as ->.
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold has_word in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold gas_cell in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(header_binding_raw input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:allocated_through(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(execution_constructor_to_validation_cut start resumed before (hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(reached_validator_workspace start v validation_site M Base (declared_workspace_zero _ _ D) eq_refl Root)as(ws & HpW & Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(execution_validated_memory_above_workspace input ctxt s0 k v before (hdr+n2w 40)%w (w2n(hdr+n2w 24)%w) D Root Next Arenas Floor
(ex_intro _ ws (conj Wv WsLow)))
as(env & E & Rest & Ae & Words).
destruct(execution_environment_preserves_cut start env before (hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab & _).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w (N.le_refl _) ltac:(lia) ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia) ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(environment_arenas start env lower M Base Prior Saved E ltac:(pose proof(path_clock_bound _ _ _ _ Rest);lia))as(hp & fp & sp & P & O).
destruct Ae as(ptr & Pp & Lo & _);rewrite(proj1 P)in Pp;injection Pp as <-.
destruct(environment_route _ env before (proj1 Me) Rest)as(t & Path & Tail).
pose proof(route_reaches _ _ _ _ _ Path)as At.
pose proof(execute_suffix_caller t before (path_code _ _ (proj1 Me) _ _ At) Tail)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Me) Path))as(last & Run & Mg).
assert(Hb:has_word before(strlit "hdr")hdr).
{ unfold has_word;rewrite(execution_caller_header_slot _ resumed before (path_code _ _ (proj1 M) _ _ Resume) To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
assert(He:has_word env(strlit "hdr")hdr).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup env execute_suffix before) in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Steps).
assert(Sk':evaluate(panLang.Skip,env)=(None,i)) by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,env)=(None,j)) by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix) by(exact(proj2(proj2 U))).
pose proof(lexical_slot _ _ _ _ _ _ _ U' environment_header_slot (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Me)) Steps) as Slots.
unfold has_word in *;rewrite <-(global_call_locals _ _ _ _ _ Alloc),<-Slots;exact Hb. }
destruct(environment_beneficiary_word env last hp fp sp hdr _ Me P O He ltac:(lia) Kenv Run)as(Be & Cell).
exists st,raw,hp,hdr;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hb|]]]].
rewrite <-(f_equal fst Mg:memory last=memory before),<-(f_equal snd Mg:globals last=globals before).
refine(conj Be(conj Cell(conj FrontRaw(conj RawBound _))));rewrite(f_equal snd Mg:globals last=globals before);exact Ab.
Qed.
End Qz230e.

Module Qz230f.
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
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz161d Qze0.
Import Qz64e Qz898 Qz17c Qz1 Qze1.
Section Prefix.
Variables (mark:prog 64->bool) (allow:funname->bool).
Fixpoint normal_prefix_effects(p:prog 64):bool:=if mark p then true else match p with
|Seq a b=>effect_body loop_control(fun _ _=>false)allow a &&normal_prefix_effects b
|Dec _ _ _ b=>normal_prefix_effects b
|DecCall _ _ f _ b=>allow f &&normal_prefix_effects b
|_=>false end.
Theorem normal_prefix_word {F} root(start:state 64 F) addr target u p s:
code start=guest_table ->returning_cell_calls root start addr allow ->caller_path mark target u p s ->
reached root start p s ->normal_prefix_effects p=true ->memory u addr=memory s addr.
Proof.
intros C Calls Path;induction Path;intros Site Check;[reflexivity|..].
all:cbn [normal_prefix_effects]in Check;rewrite H in Check.
- apply IHPath;[eapply reached_child;[exact Site|apply dec_run;eassumption]|exact Check].
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath (reached_child _ _ _ _ _ _ Site (seq_right_run _ _ _ _ H0)) B).
exact(checked_normal_effect_body _ start addr C loop_control(fun _ _=>false)allow Calls
(loop_control_cell _ start addr) ltac:(intros;discriminate) _ A _ _ _ (reached_child _ _ _ _ _ _ Site (seq_left_run _ _ _)) H0 Logic.I).
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath (reached_child _ _ _ _ _ _ Site (continuation_run _ _ _ _ _ _ _ _ _ _ _ H0 H1 H2 H3)) B).
pose proof H0 as(vs & Args & Look & Tick);rewrite(path_code _ _ C _ _ Site)in Look.
exact(Calls _ _ _ _ _ A Look _ _ _ (reached_child _ _ _ _ _ _ Site (bound_run _ _ _ _ _ _ _ _ _ H0)) H1).
Qed.
End Prefix.
End Qz230f.

Module Qz2310.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10a4 Qz4b7 Qz679 Qzf0 Qz4a.
Definition sender_edit_body(balance:bool):=function_body(if balance then guestFn_set_account_balance else guestFn_increment_nonce).
Definition sender_edit_offset(balance:bool):N:=if balance then 8 else 0.
Definition sender_edit_value(balance:bool):exp 64:=if balance then Var Local(strlit "amount") else
Op asm.Add[panLang.Load One(increment(strlit "a")(n2w 0));Const(n2w 1)].
Definition sender_edit_store balance:=Store(increment(strlit "a")(n2w(sender_edit_offset balance)))(sender_edit_value balance).
Definition sender_edit_tail balance:=Seq account_copy_call(Seq(sender_edit_store balance)commit_balance).
Example sender_edit_shape balance:sender_edit_body balance=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](sender_edit_tail balance).
Proof. destruct balance;reflexivity. Qed.

Lemma scalar_op_width {F}(s:state 64 F) op args v:
eval s(Op op args)=Some v ->N.of_nat(List.length(flatten v))=1.
Proof.
cbn [eval];destruct(extra.OPT_MMAP _ _)as[ws|];[|discriminate].
destruct(list.EVERY _ _)eqn:E;[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[intros[= <-];reflexivity|discriminate].
Qed.
Definition sender_amount_width {F}(s:state 64 F) balance:=balance=true ->forall v,
FLOOKUP(locals s)(strlit "amount")=Some v ->N.of_nat(List.length(flatten v))<=4.
End Qz2310.

Module Qz2311.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10a4 Qz4b7 Qz679 Qzf0 Qz4a.
Import Qz600 Qz2310 Qz3ad Qz3ac Qz5bf Qz3ae Qz31e Qz318 Qz333 Qzbfc Qze3 Qz54.
Import Qz31f Qze1 Qz1e.
Import list.
Definition balance_set_header(p:prog 64):=match p with
|DecCall _ _ f _ (Seq(Call _ cp _)(Seq(Store _ (Var Local k)) _))=>
bool_decide(f=strlit "get_account" /\cp=strlit "acct_copy" /\k=strlit "amount")
|_=>false end.
Definition balance_set_name(f:funname):=bool_decide(f=strlit "set_account_balance").
Example balance_set_tree:
forallb(declaration_origin balance_set_header balance_set_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent balance_set_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\
balance_set_header(sender_edit_body true)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_edit_amount {F}(start en:state 64 F)balance:
code start=guest_table ->reached Qz1e.entry_call start(sender_edit_body balance)en ->sender_amount_width en balance.
Proof.
intros C At -> v V;destruct balance_set_tree as(Decl & Parents & Tag).
destruct(reached_incoming balance_set_header(fun _=>false) balance_set_name Decl Parents Qz1e.entry_call start en (sender_edit_body true) C eq_refl eq_refl At Tag)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vs & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "set_account_balance")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(sender_edit_body true,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:G in Look;[|discriminate Look].
apply Bool.andb_true_iff in G as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? addr ? ? As Ts];subst;inversion Ts as[|? amount ? ? Ty Nil];subst;inversion Nil;subst.
injection Look as <- _;change(FLOOKUP(FUPDATE_LIST FEMPTY [(strlit "addr",addr);(strlit "amount",amount)])(strlit "amount")=Some v)in V.
change(Some amount=Some v)in V;injection V as <-.
assert(Shape:shape_of amount=Comb[One;One;One;One])by(exact(eq_sym Ty)).
pose proof(length_flatten_eq_size_of_shape amount ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity.
Qed.
End Qz2311.

Module Qz2312.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qzfc Qz4a6.
Import Qz161d Qze7 Qz1d7e Qz3b8 Qz4ff.




Definition top_edit_mark(balance:bool)(p:prog 64):=match p with
|Seq(Call _ f _)(Dec k _ _ _) =>negb balance &&bool_decide(f=strlit "increment_nonce" /\k=strlit "bal")
|Seq(Call _ f _)(Seq Skip(DecCall k _ g _ _))=>balance &&bool_decide(f=strlit "set_account_balance" /\k=strlit "te" /\g=strlit "te_new")
|_=>false end.
Definition top_balance_site:=match first_before (top_edit_mark true)transaction_route_mark Qze7.launch_tail with Some p=>p|None=>Skip end.
Definition top_edit_site(balance:bool):=if balance then top_balance_site else Qze7.launch_tail.
Definition after_top_edit(balance:bool):=match top_edit_site balance with Seq _ q=>q|_=>Skip end.
End Qz2312.

Module Qz2313.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import Qz15f5 Qz333 Qz3ac Qzd52 Qzd54.
Import Qz54 Qz160d Qz15f6 Qzfe2 Qz64f.
Local Opaque guestAst receipt_prefix.
Definition direct_table_writer(f:funname):=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
End Qz2313.

Module Qz2314.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz1d7e Qz121e Qz709 Qz898 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qze1 Qzc8d Qzab2 Qz15c9 Qz4ff Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7 Qz4a.
Import Qz1d7f Qz1d80 Qzcf0 Qz873 Qz649 Qzf7 Qz64e Qz159 Qzfc Qz4a6.
Import Qz1d82 Qz16f Qz874 Qz1d81.
Import Qz2310 Qz2311 Qzdd1.
Local Abbreviation lookup:=(function_body guestFn_get_account).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz2312 Qz679 Qz54 Qz1c Qz2313.
Definition sender_edit_tables {F}(en:state 64 F) balance bo off:=
(forall q u field holder tab key z v,reached(sender_edit_body balance)en lookup q ->reached lookup q setter u ->admission_field field ->
field_table_entry u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),z) ->
memory z(bo+n2w off)%w=memory u(bo+n2w off)%w) /\
(forall mid,reached(sender_edit_body balance)en commit_balance mid ->returning_cell_calls commit_balance mid (bo+n2w off)%w direct_table_writer).
Definition top_sender_tables {F}(start:state 64 F)bo off balance:=forall s en,
reached Qz1e.entry_call start(top_edit_site balance)s ->
reached(top_edit_site balance)s(sender_edit_body balance)en ->sender_edit_tables en balance bo off.
End Qz2314.

Module Qz2315.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz15e7 Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Example ordinary_init_exclusion:
forallb(excluded_entry ordinary_after_fresh_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b (s dest:state 64 F) p:
code s=guest_table ->ordinary_after_fresh_mark(Seq a b)=false ->excludes_site ordinary_after_fresh_mark before_digit_output_calls a=true ->ordinary_after_fresh_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import Qz927 Qz8e8 Qz159.
Theorem ordinary_prefix_workspace_origin {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
reached Qz1e.entry_call s(transaction_after_fresh false)u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\
exists ws,heap_ptr_at(startup_mpt_state s)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros M Base Zero Path;set(p:=transaction_after_fresh false)in *.
assert(Mark:ordinary_after_fresh_mark p=true)by reflexivity.
destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_ordinary_workspaces first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3)as Layout.
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_ordinary_workspaces (discard "ssz_init" []) _ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_ordinary_workspaces (discard "mpt_init" []) _ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_ordinary_workspaces workspace_start _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e)) by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a M Base Mem) Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
split;[exact Layout|exists ws;split;[|exact(Stable p u T6)]].
change(evaluate(mpt_ssz_start,c)=(None,d))in Ssz;change(evaluate(mpt_start,d)=(None,e))in Mpt.
assert(Eentry:entry=set_locals FEMPTY(dec_clock s))by reflexivity;unfold startup_mpt_state;rewrite <-Eentry;cbn [List.fold_left];rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
Qed.
End Qz2315.

Module Qz2316.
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
Import Qz1e Qz81 Qz18 Qz13a3 Qz5 Qz3 Qz2ac Qze3 Qz23 Qz450 Qz1 Qz15e2 Qz173 Qz1014 Qz15e5 Qz1de2 Qzb04 Qz2e9 Qz16e Qzfc Qz161d Qze0 Qz1dde Qz161e Qz1623 Qz15cd Qz31b Qz5d5 Qz4f Qz159 Qz15e9 Qz67 Qz55 Qz624 Qz44f Qze1 ProtectedGlobal Qz17c.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks :
first_before mark price (transaction_after_fresh false)=Some sender_allocation /\
spine_slot price (strlit "sender") sender_body=true /\
read_only validation (before_mark price after_sender_recovery)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz2315 Qzd2a Qz625.
Theorem ordinary_admission_older_words input ctxt s0 k m p lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
exists alloc key,caller_path mark sender_allocation alloc(transaction_after_fresh false)m /\
heap_ptr_at alloc key /\has_word p(strlit "sender")key /\
forall a,w2n pl<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path Digit Sponge.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct admission_prefix_checks as(First & Slots & Read).
destruct(split_caller_path mark price _ _ _ _ _ Path First)as(alloc & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_trans _ _ _ _ _ _ At A)as Ra.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(cut_binding_edge price admission_binding p alloc (strlit "sender") One (strlit "alloc") [Const(n2w 24)] sender_body eq_refl Tail)
as(pc & ls & rt & v & z & _ & _ & Edge & Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(sender_key_binding _ _ (path_mapped _ _ _ _ M Ra) Edge
(fun hp=>sender_allocation_heap start alloc lower hp M Base U P Ra ltac:(lia)))as(key & hp & Hkey & Hptr & Sender & Al & Ah & Space & Mem & G).
pose proof(spine_slot_sound _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(seq_prefix_step _ _ _ _ _ _ Body eq_refl)as(post & Run & End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached Qz1e.entry_call start after_sender_recovery post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(before_mark_state _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact validation_read_only).
pose proof(read_only_sound _ Env _ Read _ _ _ (proj1(path_mapped _ _ _ _ M Post)) Before)as Kept.
destruct(ordinary_prefix_workspace_origin start m M Base (declared_workspace_zero _ _ D) At)as(_ & ws & Hpws & W).
pose proof(reached_child _ _ _ _ _ _ A Edge)as Into.
assert(Stable:forall cmd u,reached sender_body (set_var (strlit "sender") v (set_locals (locals alloc) z)) cmd u ->FLOOKUP(globals u)workspace_key=Some(ValWord ws)).
{ intros cmd u Visit. rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key workspace_key post_workspace_function (transaction_after_fresh false)=true)
(reached_trans _ _ _ _ _ _ Into Visit))). exact W. }
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold has_word;rewrite Slot;exact Sender|]]].
intros a Above Below.
destruct(returning_initialized_sender_keeps_older_word start _ post lower hp key a ws M Base U P Rb Run
ltac:(pose proof(path_clock_bound _ _ _ _ E);lia) Sender Hptr ltac:(lia) ltac:(lia) Below
ltac:(specialize(Digit ws Hpws);lia) Stable)as(_ & Word).
rewrite(f_equal fst (eq_trans(eq_sym Data)Kept):memory p=memory post),Word,Mem;reflexivity.
Qed.

Import Qz1de3 Qz1626 Qz1615 Qzd64 Qz8b7 Qz118b Qz1655 Qz1620 Qzd50 Qz1393 Qzd1f Qz50 Qz4a Qzd4 Qz1621.
Theorem ordinary_admission_cells input ctxt s0 k first m p lower bs pl rows n bo arr cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
ordinary_fresh_tables bo arr pl rows n bs cells m ->(exists c,cells c) ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
(forall off,List.In off [48;56] ->gas_cell p pl off=gas_cell m pl off) /\
(forall off,List.In off [56;64] ->gas_cell p bo off=gas_cell m bo off).
Proof.
intros D start U P At Cut Path Digit Sponge Mf Seed Inv Fresh (c & C) Bs Ptr Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
destruct(ordinary_admission_older_words input ctxt s0 k m p lower pl D U P At Cut Path Digit Sponge)
as(alloc & key & Head & Hp & Sender & Word).
destruct(Fresh c C)as(tx & log & buf & dir & floor & Fl & Buf & Al & Tx & Group & Scan).
destruct(ordinary_sender_allocation_cells start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Head ltac:(lia) Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap C)as(PlWords & BoWords).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Head ltac:(lia) Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap)as(G & _).
destruct G as(h & os & fs & Heap & _ & _ & _ & Fit & _).
unfold heap_ptr_at in Hp,Heap;rewrite Hp in Heap;injection Heap as <-.
destruct Inv as((_h & sk & hdr & tab & _ & _ & _ & Order & _) & Cats).
destruct(Cats c C)as((_ & _ & Pl & _) & _).
split;intros off I;[rewrite <-(PlWords off I)|rewrite <-(BoWords off I)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold gas_cell;apply Word;
rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qz2316.

Module Qz2317.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb.
Import Qz781.
Import Qz782 Qz5c.
Import Qz778 Qz783.
Import Qz779 Qz76f.
Lemma no_list_iterations {F}(s t:state 64 F):
has_word s warm_index(n2w 0) ->has_word s(strlit "nal")(n2w 0) ->evaluate(listed_address_loop,s)=(None,t) ->t=s.
Proof.
intros I Nal;change(evaluate(While listed_address_guard address_row_body,s)=(None,t) ->t=s).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite(listed_address_test s 0 0 eq_refl eq_refl ltac:(lia) ltac:(vm_compute;reflexivity) I Nal);intros [= <-];reflexivity.
Qed.
End Qz2317.

Module Qz2318.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Definition access_flag_only:=member_name[strlit "tx_has_access_list"].
Example access_flag_keeps_heap:forallb(entry_ok(strlit "heap_ptr")access_flag_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_environment_precedes_addresses {F}(start last:state 64 F) array:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start address_array_allocation last ->
heap_ptr_at last array ->exists te,has_word last(strlit "te")te /\w2n te+200<=w2n array.
Proof.
intros M Base At H;destruct environment_to_addresses as(U & Spine & Frame).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) At) as(en & Site & b & u & [= <-] & Edge & Tail).
pose proof(path_mapped _ _ _ _ M Site) as Me.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ en u U (proj1 Me) Edge) as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Call & ->).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One))) by(vm_compute;reflexivity).
rewrite(proj1 Me) in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?st)=_=>destruct(new_transaction_environment st z ret (proj1 Me) Call) as(te & Ptr & -> & Next & Room) end.
destruct(transaction_environment_heap start en environment_allocation M Base eq_refl Site) as(h & Hp & _ & Fit & _).
change(heap_ptr_at en te) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;specialize(Room Fit).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st) in Tail end.
assert(Cb:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 Me)).
exists te;split;[unfold has_word;rewrite(lexical_slot environment_steps (binding_name "al_addrs") environment_tail address_array_allocation (strlit "te") bound last (proj2 U) Frame Cb Tail);apply bind_same|].
pose proof(lexical_prefix environment_steps (binding_name "al_addrs") (binding_name "al_addrs") environment_tail address_array_allocation bound last (proj2 U) Spine Cb Tail) as Pre.
destruct(before_mark_state _ _ _ _ _ Pre) as(endstate & Run & Eq).
pose proof(run_keeps_key _ _ access_flag_keeps_heap (before_mark(binding_name "al_addrs")environment_tail,bound) Cb eq_refl _ _ Run) as G.
pose proof(f_equal snd Eq) as Gl;change(globals endstate=globals last) in Gl;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr")) in G.
unfold heap_ptr_at in H,Next;rewrite Gl,H,Next in G;injection G as ->;exact Room.
Qed.
End Qz2318.

Module Qz2319.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb.
Import Qz781.
Import Qz782 Qz5c.
Import Qz778 Qz783.
Import Qz7c1 Qz2317 Qz2318.
Definition reservation_source_data {F}(start:state 64 F):=forall s array,
reached Qz1e.entry_call start address_array_allocation s ->heap_ptr_at s array ->
exists n be key,has_word s(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=panSem.Word key /\w2n key+27<=w2n array /\
(0<n -> exists tx records,has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array array n).
End Qz2319.

Module Qz231a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Qz778 Qz42.
Import Qz779 Qz77d Qz783 Qz150 Qz3b8 Qz81 Qz4f9 Qz4f Qz159.
Local Opaque evaluate.

(* Key-predicate versions of the address-array copy invariants: every decoded row key and every filled slot satisfies P. *)
Definition keyed_rows {F}(s:state 64 F)(records:word 64)(n:N)(P:word 64->Prop):=
forall j,j<n ->exists k,memory s(indexed_word records(n2w j)24)=panSem.Word k /\P k.
Definition keyed_slots {F}(s:state 64 F)(array:word 64)(count:N)(P:word 64->Prop):=
forall j,j<count ->exists k,memory s(indexed_word array(n2w j)8)=panSem.Word k /\P k.

Lemma keyed_rows_frame {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(P:word 64->Prop):
decoded_address_inputs s tx records array tab n ->keyed_rows s records n P ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->keyed_rows t records n P.
Proof.
intros(_ & _ & Rows) K Keep j J;destruct(K j J)as(k & M & Pk);exists k;split;[|exact Pk].
rewrite Keep;[exact M|exact(proj1(Rows j J))].
Qed.

Lemma keyed_slots_extend {F}(s t:state 64 F)(tab array:word 64)(j:N)(key:word 64)(P:word 64->Prop):
w2n array+(j+1)*8<=w2n tab ->keyed_slots s array j P ->P key ->
memory t(indexed_word array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>indexed_word array(n2w j)8 ->memory t cell=memory s cell) ->
keyed_slots t array(j+1)P.
Proof.
intros End Old Pk W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(array_slot_number array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne];[exists key;auto|].
destruct(Old i ltac:(lia))as(k & V & K);exists k;split;[|exact K].
rewrite Keep;[exact V|intro Eq;pose proof(array_slot_number array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.

Theorem keyed_row_copies {F}(s t:state 64 F)(tx records array tab:word 64)(n j:N)(P:word 64->Prop):
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
decoded_address_inputs s tx records array tab n ->keyed_rows s records n P ->keyed_slots s array(j+1)P ->
j<n ->w2n array+(n+1)*8<=w2n tab ->
evaluate(address_row_body,s)=(None,t) ->
keyed_rows t records n P /\keyed_slots t array(j+2)P.
Proof.
intros T A I Rows KR KS J Room Run;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & _ & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
destruct(KR j J) as(key & Cell & Pk).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(W & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(keyed_rows_frame s u tx records array tab n P (conj C(conj Low All)) KR Below)|].
replace(j+2)with((j+1)+1)by lia;exact(keyed_slots_extend s u tab array(j+1)key P ltac:(lia) KS Pk W Frame).
Qed.

Theorem keyed_address_loop {F}(tx records array tab:word 64)(n:N)(P:word 64->Prop):forall j(s t:state 64 F),
has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
bounded_address_array s tab array(j+1) ->keyed_slots s array(j+1)P ->
evaluate(listed_address_loop,s)=(None,t) ->bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t A I Nl J Room Rows Old OldK Run.
assert(Fit:w2n tab<18446744073709551616) by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64) by(change(INT_MIN 64) with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i) by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia).
change(evaluate(While listed_address_guard address_row_body,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (listed_address_test s j n (Cast _ J)(Cast n ltac:(lia)) J Small I Nl) in Run.
destruct(N.ltb_spec j n) as[Lt|Done] in Run.
2:{ cbn in Run;injection Run as <-;replace n with j by lia;exact(conj Old OldK). }
destruct Rows as[Z|(T & Rows & KR)];[lia|].
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(address_row_body,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row) as Ex;destruct r;try discriminate;contradiction. }
destruct(address_row_copies (dec_clock s) u tx records array tab n j T A I Rows Old Lt Room Row) as(Ru & Bu & Iu).
destruct(keyed_row_copies (dec_clock s) u tx records array tab n j P T A I Rows KR OldK Lt Room Row) as(KRu & KSu).
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") address_row_body eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:has_word u(strlit "al_addrs")array) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:has_word u(strlit "nal")(n2w n)) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "nal") address_row_body eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row) as Dec;change(clock u<=clock s-1) in Dec.
replace(j+2) with(j+1+1) in Bu,KSu by lia.
exact(IH(clock u) ltac:(lia) (j+1) u eq_refl t Au Iu Nu ltac:(lia) Room(or_intror(conj Tu(conj Ru KRu))) Bu KSu Run).
Qed.

(* the address builder with the key predicate: the beneficiary key and the decoded row keys reach every slot *)
Theorem keyed_copied_address_array {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):
has_word s(strlit "al_addrs")array ->has_word s(strlit "nal")(n2w n) ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->
w2n key+27<=w2n tab ->P key ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->
bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros A Nl Be Cell Low Pk Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(first_address_initialized s u tab array be key A Be Cell ltac:(lia) Low Put) as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Put) as(W0 & Keep).
assert(Z0:indexed_word array(n2w 0)8=array) by(unfold indexed_word;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
assert(FirstK:keyed_slots u array 1 P).
{ apply(keyed_slots_extend s u tab array 0 key P ltac:(lia));[intros j J;lia|exact Pk|rewrite Z0;exact W0|rewrite Z0;exact Keep]. }
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a) by(intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Ru:n=0 \/ has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array tab n /\keyed_rows u records n P).
{ destruct Rows as[Zr|(T & Rs & KR)];[left;exact Zr|right].
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
split;[unfold has_word;rewrite Lu;exact T|split;[exact(decoded_address_frame s u tx records array tab n Rs Below)|exact(keyed_rows_frame s u tx records array tab n P Rs KR Below)]]. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
apply(keyed_address_loop tx records array tab n P 0 st last);
[apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]|apply bind_same|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]|
apply N.le_0_l|exact Room| |exact First|exact FirstK|exact E] end.
destruct Ru as[Zr|(T & Rs & KR)];[left;exact Zr|right;split;[|split;[exact Rs|exact KR]]].
apply bind_other;[discriminate|apply bind_other;[discriminate|exact T]].
Qed.

Theorem keyed_reserved_addresses {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->(n+1)*8<dimword 64 ->
has_word s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->P key ->
w2n(heap_next array(n2w((n+1)*8)))<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros C H Fit Small Nl Be Cell Low Pk End Rows (q & u & [= <-] & Edge & Path).
destruct(address_array_reserved s u array n C H Fit Nl Small Edge) as(A & Room & Limit & Mem & G & L).
apply(keyed_copied_address_array u t tx records array tab n be key P);try assumption.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- destruct Rows as[Zr|(T & Rs & KR)];[left;exact Zr|right].
split;[unfold has_word;rewrite L,FLOOKUP_UPDATE;exact T|split;[unfold decoded_address_inputs in *;rewrite Mem;exact Rs|unfold keyed_rows in *;rewrite Mem;exact KR]].
Qed.

Import Qz1e Qze3 Qze1 Qz18 Qz7c1 Qz2319 Qz44f.
Import Parameters.

(* the key-floor premise at the actual address-array allocation: the beneficiary key and, for a positive count, every decoded row key *)



Lemma decoded_inputs_mono {F}(s:state 64 F) tx records array tab tab' n:
decoded_address_inputs s tx records array tab n ->w2n tab<=w2n tab' ->decoded_address_inputs s tx records array tab' n.
Proof.
intros(C & Low & Rows) Le;split;[exact C|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B & k & K & L);split;[exact B|exists k;split;[exact K|lia]].
Qed.

(* the filled address array at the al_keys binding, with the key predicate on every slot *)
End Qz231a.

Module Qz231b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb.
Import Qz781.
Import Qz782 Qz5c.
Import Qz778 Qz783.

Import Qz2319.
Import Qzc6a.
Definition reservation_row_widths {F}(start:state 64 F):=forall s tx n,
reached Qz1e.entry_call start address_array_allocation s ->has_word s(strlit "tx")tx ->
has_word s(strlit "nal")(n2w n) ->0<n ->(n+1)*8<dimword 64 ->
located_widths s tx /\gas_cell s tx 216=panSem.Word(n2w n).
End Qz231b.

Module Qz231c.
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
Import Qz1e Qz81 Qze1 Qz2ac Qz18 Qz67 Qz5 Qz3 Qz1 Qzfc Qz4a6 Qz1d7c Qz161d Qze0 Qz1623 Qz230f Qz64e Qz898 Qz17c Qzfda Qze3 Qz4a Qz1dfc Qz784 Qz783 Qz40 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz150 Qzd4 Qz1c4 Qz8c Qz3b8 Qz4f9 Qz1c5 Qz362 Qz64 Qz941 Qzc6a Qz231b.
Definition access_count_test:=If(Cmp asm.NotEqual(Var Local(strlit "hal"))(panLang.Const(n2w 0)))
(Assign Local(strlit "nal")(header_load(strlit "tx")216)) Skip.
Definition access_flag_binding:=DecCall(strlit "hal")One(strlit "tx_has_access_list")[Var Local(strlit "tx")](Seq access_count_test address_array_allocation).
Definition initial_access_count:=Dec(strlit "nal")One(panLang.Const(n2w 0)) access_flag_binding.
Example access_count_route:unique_route[declaration_tail;binding_tail;seq_second](binding_name "al_addrs")initial_access_count address_array_allocation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma zero_decl_edge {F} key body(s t:state 64 F):
child_run(Dec key One(panLang.Const(n2w 0))body)s body t ->t=set_var key(ValWord(n2w 0))s.
Proof. intro E;inversion E;subst;match goal with H:eval _ (panLang.Const _) = _ |- _=>injection H as <- end;reflexivity. Qed.
Theorem reached_access_count {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start address_array_allocation s ->
has_word s(strlit "nal")(n2w 0) \/ exists tx n,has_word s(strlit "tx")tx /\has_word s(strlit "nal")n /\gas_cell s tx 216=panSem.Word n.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ access_count_route C At)as(en & Seen & b & a & [= <-] & D & f & u & [= <-] & Call & q & last & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ C _ _ Seen)as Ce.
pose proof(zero_decl_edge _ _ _ _ D)as ->.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ (proj2 access_count_route) (Ce:code(set_var (strlit "nal") (ValWord(n2w 0)) en)=guest_table) Call)as(pc & ls & rt & val & z & _ & _ & ->).
assert(Ne:access_count_test<>address_array_allocation)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(second_statement_edge access_count_test address_array_allocation _ _ Ne Edge)as Run.
unfold access_count_test in Run;destruct(if_or_skip _ _ _ _ Run)as[(w & _ & _ & SetRun)| ->].
- destruct(assignment_state _ _ _ _ SetRun)as(v & Read & ->);destruct(scalar_load_word _ _ _ Read)as(n & ->).
destruct(local_field_pointer _ _ _ _ Read)as(tx & Tx & Cell).
right;exists tx,n;split;[unfold has_word in Tx|-*;cbn [set_var set_locals locals] in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply bind_same|exact Cell]].
- left;unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz231c.

Module Qz231d.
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
Import Qz1e Qz81 Qze1 Qz2ac Qz18 Qz67 Qz5 Qz3 Qz1 Qzfc Qz4a6 Qz1d7c Qz161d Qze0 Qz1623 Qz230f Qz64e Qz898 Qz17c Qzfda Qze3 Qz4a Qz1dfc Qz784 Qz783 Qz40 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz150 Qzd4 Qz1c4 Qz8c Qz3b8 Qz4f9 Qz1c5 Qz362 Qz64 Qz941 Qzc6a Qz231b.

Import Qz159 Qz36f Qz41 Qz37e Qz63 Qz4f Qz778 Qz231c.
Lemma row_start_before_width p j:16<=w2n(row_field p j) ->
w2n(indexed_word p j 24)+16=w2n(row_field p j).
Proof.
intro H;assert(E:indexed_word p j 24=(row_field p j-n2w 16)%w)by(unfold indexed_word,row_field;stack_removeProof.wring).
rewrite E,word_sub_w2n by(apply WORD_LS;exact H);change(w2n(n2w 16:word 64))with 16;lia.
Qed.
Theorem located_access_geometry {F}(s:state 64 F) tx n array:
located_widths s tx ->heap_ptr_at s array ->gas_cell s tx 216=panSem.Word n ->0<w2n n ->
exists p,gas_cell s tx 208=panSem.Word p /\w2n(tx+n2w 208)%w+8<=w2n array /\
w2n n<=123032918 /\forall j,w2n j<w2n n ->w2n(indexed_word p j 24)+8<=w2n array.
Proof.
intros(p & count & ws & Addr & Number & _ & _ & _ & (hp & fp & sp & (H & _) & (_ & Top & _) & TxFit & End) & Low) Hp Num Pos.
rewrite Num in Number;injection Number as <-.
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
change scratchStart with 2952790016 in Top.
assert(Small:w2n n<=123032918).
{ destruct(N.le_gt_cases (w2n n) 123032918)as[Yes|Big];[exact Yes|].
pose proof(End (n2w 0) Pos)as First.
pose proof(End (n2w 123032918) Big)as TooFar.
assert(Step:row_field p (n2w 123032918)=(row_field p(n2w 0)+n2w 2952790032)%w)
by(unfold row_field;stack_removeProof.wring).
rewrite Step,frame_slot_offset in TooFar by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists p;split;[exact Addr|split;[rewrite frame_slot_offset by(pose proof(w2n_lt array);lia);lia|split;[exact Small|]]].
intros j J;pose proof(Low j J)as L;pose proof(End j J)as U;pose proof(row_start_before_width p j ltac:(lia));lia.
Qed.
End Qz231d.

Module Qz231e.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz4f Qz67 Qze6 Qz36e Qz2b5 Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379.
Import Qz37c.
Import Qz1fe Qz16a Qz156 Qzfd Qz9d Qz41 ProtectedGlobal Qz42 Qz1 Qz26.
Import Qzc67 Qz37e Qz37b Qz17a.
Import Qzc69 Qzc68 Qzc6a Qz383.
Import Qzc6b Qz38a.
Import Qz231d Qz231a.

(* located_widths strengthened with the key predicate on every offset-0 row cell *)
Definition located_keys {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=
located_widths s tx /\forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->keyed_rows s p(w2n n)P.

Lemma row_key_cell_bounds {F}(s:state 64 F) tx p n j:
located_widths s tx ->gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->j<w2n n ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
w2n tx+384<=w2n(indexed_word p(n2w j)24) /\w2n(indexed_word p(n2w j)24)+8<=w2n hp.
Proof.
intros(p' & n' & ws & B & Count & _ & _ & _ & (hp & fp & sp & Ptr & Ok & _ & Region) & Above) P N J.
rewrite P in B;injection B as <-;rewrite N in Count;injection Count as <-.
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Above _ Jw)as A;pose proof(Region _ Jw)as R.
pose proof(row_start_before_width p(n2w j) ltac:(clear -A;lia))as RS.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ok|split;lia]].
Qed.







Lemma same_located_keys {F}(s t:state 64 F) tx P:memory_globals t=memory_globals s ->
located_keys s tx P ->located_keys t tx P.
Proof.
intros MG(L & K);split;[exact(same_located_widths s t tx MG L)|].
unfold keyed_rows,gas_cell in *;rewrite(f_equal fst MG:memory t=memory s);exact K.
Qed.
End Qz231e.

Module Qz231f.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz1d7e Qz121e Qz709 Qz898 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qze1 Qzc8d Qzab2 Qz15c9 Qz4ff Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7 Qz4a.
Import Qz1d7f Qz1d80 Qzcf0 Qz873 Qz649 Qzf7 Qz64e Qz159 Qzfc Qz4a6.
Import Qz1d82 Qz16f Qz874 Qz1d81.
Import Qz1d83 Qzbb4.
Import Qz1d84.
Import Qze7 Qz1d7c Qz230f Qz161d Qz1623.
Definition nonce_prefix_mark(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "increment_nonce")|_=>false end.
End Qz231f.

Module Qz2320.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qzfc Qz4a6.
Import Qz4a Qz2312 Qz784 Qzded Qz785 Qz1c.
Definition environment_setup_mark(p:prog 64):=match p with
|DecCall k _ f [] (Seq(Store _ (Var Local n)) _)=>bool_decide(k=strlit "te" /\f=strlit "te_new" /\n=strlit "sender")
|_=>false end.
Example environment_after_block:
forallb(cut_entry alloc_output_mark environment_setup_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark environment_setup_mark before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark environment_setup_mark before_block_output environment_allocation=false /\
forallb(excluded_entry environment_setup_mark Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site environment_setup_mark Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry environment_setup_mark clear_family)(functions guestAst)=true /\excludes_site environment_setup_mark clear_family clear_output=true /\
environment_setup_mark output_init=false /\environment_setup_mark(Seq clear_output output_tail)=false /\environment_setup_mark environment_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2320.

Module Qz2321.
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
Import Qz1e Qz81 Qze1 Qz2ac Qz18 Qz67 Qz5 Qz3 Qz1 Qzfc Qz4a6 Qz1d7c Qz161d Qze0 Qz1623 Qz230f Qz64e Qz898 Qz17c Qzfda Qze3 Qz4a Qz1dfc Qz784 Qz783 Qz40 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition access_count_binding:=match record_store_prefix 6 (strlit "te") 200 transaction_route_mark environment_tail with Some q=>q|None=>Skip end.
Example environment_count_cut:
record_store_prefix 6 (strlit "te") 200 transaction_route_mark environment_tail=Some access_count_binding /\
first_before(binding_name "al_addrs")transaction_route_mark access_count_binding=Some address_array_allocation /\
normal_prefix_effects(binding_name "al_addrs")(returning_tree(fun _=>false)8) access_count_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2321.

Module Qz2322.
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
Import Qz1e Qz81 Qz13a3 Qze3 Qz1 Qz173 Qz1014 Qzb04 Qz161d Qz1623 Qze0 Qz3b8 Qz4fa Qz1253 Qzbb4 Qz2316 Qzd2a Qz44f Qz31b Qz5d5 Qz63 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qz450 Qzd4 Qz37e Qz23 Qz2ac Qz159 Qz4a Qzbb5 Qzbb3.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* the offset-0 key half of located_keys, without the heap location *)
Definition keyed_table {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=
forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->keyed_rows s p(w2n n)P.







(* reach-only: located_keys at the process_transaction body entry reaches every descriptor_tail state *)



(* reach-only: row keys at descriptor_tail survive to the price binding (admission_binding),
   through the chain checks, the sender allocation, recovery and validation *)
End Qz2322.

Module Qz2323.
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
Import Qz318 Qz44a Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz4f9 Qz4f Qz2ef Qz8f.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz876 Qze4 Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz121e Qz709 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qzc8d Qzab2 Qz15c9 Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7.
Import Qz1d7f Qz1d80 Qzcf0 Qz873 Qz649 Qzf7 Qz159.
Import Qz1d82 Qz16f Qz874 Qz1d81.
Import Qz1d83 Qzbb4.
Import Qz1d84.

Import Qz2310 Qz2311 Qzdd1.
Import Qz679 Qz54 Qz2313.
Import Qz2314.

Import Qze7 Qz1d7e Qz3b8 Qz4ff.
Import Qz2312 Qzded Qz785 Qz1c.
Import Qz2ac Qz18 Qz67 Qz4a6 Qz1d7c Qz161d Qze0 Qz1623 Qz230f Qz64e Qz898 Qz17c Qzfda Qze3 Qz4a Qz1dfc Qz784 Qz783 Qz173.
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Import Qz161d.
Import Qz1d7a Qz18 Qz4a Qz1c Qze0 Qze3.
Import Base.
Import Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Import Qze1.
Import Qz64e.
Import Qz64f Qz318.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import Qz54.
Import finite_map alist.
Import Qz5 Qz3 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173.
Import Qz327 Qz328.
Import Qz329 Qz32a Qz2ea Qze7.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz9f Qz4a0 Qz8c Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Import Qzaa1 Qz8dd Qz8de Qz66f Qz675 Qz5ae Qz64a Qz50e Qz184 Qz676 Qz770 Qz6a5 Qz5b0 Qz189 Qz4a Qz5ad Qz693.
Import Qzab7.
Import Qze0 Qzfc Qz81 Qz55.
Import Qz64e Qz898 Qz17c Qz1 Qze1.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz13a3 Qze3 Qz1 Qz173 Qz1014 Qzb04 Qze0 Qz3b8 Qz4fa Qz1253 Qzbb4 Qz2316 Qzd2a Qz44f Qz31b Qz5d5 Qz63 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qz450 Qzd4 Qz37e Qz23 Qz2ac Qz159 Qz4a Qzbb5 Qzbb3.
Import Qz231f Qz2312 Qz2314 Qz2320 Qz2321 Qz1d84 Qz1d7c Qz1dfc Qz679 Qzded Qz2e9 Qz230f Qz2322.
Import Qz784 Qz783 Qz1941 Qz161d Qz1623.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition array_mark:=binding_name "al_addrs".
Example array_cut_shapes:
first_before nonce_prefix_mark array_mark after_price_account=Some Qze7.launch_tail /\
first_before(top_edit_mark true)array_mark(after_top_edit false)=Some(top_edit_site true) /\
record_store_prefix 6(strlit "te")200 array_mark environment_tail=Some access_count_binding /\
first_before array_mark array_mark access_count_binding=Some address_array_allocation /\
array_mark admission_binding=false /\array_mark post_price_account=false /\array_mark address_array_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example after_edit_shape:after_top_edit true=Seq Skip environment_allocation /\
environment_allocation=DecCall(strlit "te")One(strlit "te_new")[]environment_tail.
Proof. split;reflexivity. Qed.




Local Abbreviation lookup:=(function_body guestFn_get_account).




Example price_array_shapes:
after_check=Seq Skip post_price_blob /\
post_price_blob=DecCall(strlit "tx_blob_gas_used")One(strlit "calculate_total_blob_gas")[Var Local(strlit "tx")]post_price_account /\
post_price_account=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]after_price_account /\
array_mark post_price_blob=false /\array_mark environment_allocation=false /\
Qze7.launch_tail=top_edit_site false.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* older heap cells above the block output record and below the transaction's heap floor,
   from the price binding to the address-array allocation; reach-only (every call on the
   way returns, the allocation itself is only reached) *)
End Qz2323.

Module Qz2324.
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
Import Qz318 Qz44a Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz4f9 Qz4f Qz2ef Qz8f.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz876 Qze4 Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz121e Qz709 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qzc8d Qzab2 Qz15c9 Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7.
Import Qz1d7f Qz1d80 Qzcf0 Qz873 Qz649 Qzf7 Qz159.
Import Qz1d82 Qz16f Qz874 Qz1d81.
Import Qz1d83 Qzbb4.
Import Qz1d84.

Import Qz2310 Qz2311 Qzdd1.
Import Qz679 Qz54 Qz2313.
Import Qz2314.

Import Qze7 Qz1d7e Qz3b8 Qz4ff.
Import Qz2312 Qzded Qz785 Qz1c.
Import Qz2ac Qz18 Qz67 Qz4a6 Qz1d7c Qz161d Qze0 Qz1623 Qz230f Qz64e Qz898 Qz17c Qzfda Qze3 Qz4a Qz1dfc Qz784 Qz783 Qz173.
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Import Qz161d.
Import Qz1d7a Qz18 Qz4a Qz1c Qze0 Qze3.
Import Base.
Import Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Import Qze1.
Import Qz64e.
Import Qz64f Qz318.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import Qz54.
Import finite_map alist.
Import Qz5 Qz3 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173.
Import Qz327 Qz328.
Import Qz329 Qz32a Qz2ea Qze7.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz9f Qz4a0 Qz8c Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Import Qzaa1 Qz8dd Qz8de Qz66f Qz675 Qz5ae Qz64a Qz50e Qz184 Qz676 Qz770 Qz6a5 Qz5b0 Qz189 Qz4a Qz5ad Qz693.
Import Qzab7.
Import Qze0 Qzfc Qz81 Qz55.
Import Qz64e Qz898 Qz17c Qz1 Qze1.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz13a3 Qze3 Qz1 Qz173 Qz1014 Qzb04 Qze0 Qz3b8 Qz4fa Qz1253 Qzbb4 Qz2316 Qzd2a Qz44f Qz31b Qz5d5 Qz63 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qz450 Qzd4 Qz37e Qz23 Qz2ac Qz159 Qz4a Qzbb5 Qzbb3.
Import Qz231f Qz2312 Qz2314 Qz2320 Qz2321 Qz1d84 Qz1d7c Qz1dfc Qz679 Qzded Qz2e9 Qz230f Qz2322.
Import Qz784 Qz783 Qz1941 Qz161d Qz1623.
Import Qz2323.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the decoded band below a fixed top (the incoming heap at state_fresh_tx): header cells and row keys *)
Definition row_key_band {F}(s:state 64 F)(tx top:word 64):=w2n tx+400<=w2n top /\
forall q n,gas_cell s tx 208=panSem.Word q ->gas_cell s tx 216=panSem.Word n ->
forall j,j<w2n n ->w2n(indexed_word q(n2w j)24)+8<=w2n top.

Example environment_tx_slot:spine_slot array_mark(strlit "tx")environment_allocation=true.
Proof. vm_compute;reflexivity. Qed.

(* reach-only, from the te_new binding: te_new allocates above the heap pointer and the six te stores
   and the access-count prefix write only the fresh record, so every older word reaches al_addrs *)
Theorem environment_to_array_cell {F}(start e u:state 64 F) a hp:
mapped start ->reached Qz1e.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at e hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->memory u a=memory e a.
Proof.
intros M R9 P9 H9 Lo9 Hi9.
destruct array_cut_shapes as(_ & _ & Rs & Fn3 & _ & _ & N3).
destruct price_array_shapes as(_ & _ & _ & _ & N5 & _).
destruct after_edit_shape as(_ & E10).
pose proof(path_code _ _ (proj1 M) _ _ R9)as Cp.
rewrite E10 in P9,R9;rewrite E10 in N5.
destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ N5 P9)as(pc9 & ls9 & rt9 & v9 & z9 & Ent9 & Run9 & Edge9 & P10).
pose proof Ent9 as(vs9 & _ & L9 & _).
assert(Fn9:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ Cp Fn9 L9)as ->.
destruct(new_environment_heap_prefix(set_locals ls9(dec_clock e))z9 v9 Cp Run9)as(ptr & Pp & -> & Older).
change(heap_ptr_at e ptr)in Pp;unfold heap_ptr_at in Pp,H9;rewrite H9 in Pp;injection Pp as <-.
assert(K9:memory z9 a=memory e a)by(apply Older;[change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia|lia]).
pose proof(reached_child _ _ _ _ _ _ R9 Edge9)as R10.
lazymatch type of P10 with caller_path _ _ _ _ ?st=>set(b10:=st)in * end.
assert(Te:has_word b10(strlit "te")hp)by(unfold b10,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(before_mark_state _ _ _ _ _ P10)as(t11 & Ev11 & MG).
assert(Lt:w2n a<w2n hp)by lia.
assert(Fit:w2n hp+200<dimword 64)by(change(w2n hp+200<18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia).
destruct(record_store_prefix_word _ _ _ _ _ _ Rs b10 t11 hp a (path_mapped _ _ _ _ M R10) Te Lt Fit Ev11)
as(mid & Visit & Tail & _ & _ & Words).
destruct environment_count_cut as(_ & _ & Check12).
destruct(normal_cut_prefix _ _ _ _ Fn3 mid t11 Tail)as(u12 & last & Path12 & Rem & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ R10 Visit))as C11.
assert(No12:returning_cell_calls access_count_binding mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(normal_prefix_word _ _ _ mid a _ _ _ _ C11 (returning_tree_sound _ _ mid a C11 No12 8) Path12 (reached_root _ _) Check12)as K12.
assert(Last:last=u12).
{ assert(Bm:before_mark array_mark address_array_allocation=Skip)by(destruct address_array_allocation;cbn[before_mark];rewrite N3;reflexivity).
rewrite Bm,evaluate_eqn in Rem;cbn[evaluate_body]in Rem;injection Rem as <-;reflexivity. }
subst last.
transitivity(memory t11 a);[exact(f_equal(fun mm=>mm a)(eq_sym(f_equal fst MG)))|].
rewrite Mem,K12,Words;exact K9.
Qed.

Theorem environment_array_keys {F}(start e u:state 64 F) tx top P:
mapped start ->reached Qz1e.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
has_word e(strlit "tx")tx ->keyed_table e tx P ->row_key_band e tx top ->
(exists hp,heap_ptr_at e hp /\w2n top<=w2n hp /\w2n hp<=w2n heap_limit) ->
has_word u(strlit "tx")tx /\keyed_table u tx P.
Proof.
intros M R Pa Tx K(Top & Band)(hp & H & Th & Hl).
assert(Kept:forall a,w2n a+8<=w2n top ->memory u a=memory e a).
{ intros a A;exact(environment_to_array_cell start e u a hp M R Pa H ltac:(lia) Hl). }
split;[unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ Pa environment_tx_slot);exact Tx|].
assert(Hd:forall d,d<=216 ->gas_cell u tx d=gas_cell e tx d).
{ intros d Dd;unfold gas_cell;apply Kept;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia. }
intros q n Bq Bn;rewrite Hd in Bq,Bn by lia.
intros j J;destruct(K q n Bq Bn j J)as(kk & Mk & Pk);exists kk;split;[|exact Pk].
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Band q n Bq Bn (w2n(n2w j:word 64)) Jw)as Bj;rewrite n2w_w2n in Bj.
rewrite(Kept _ Bj);exact Mk.
Qed.
End Qz2324.

Module Qz2325.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz1d7e Qz121e Qz709 Qz898 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qze1 Qzc8d Qzab2 Qz15c9 Qz4ff Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7 Qz4a.
Import Qz1d7f Qz1d80 Qzcf0 Qz873 Qz649 Qzf7 Qz64e Qz159 Qzfc Qz4a6.
Import Qz1d82 Qz16f Qz874 Qz1d81.
Import Qzd54 Qzd52 Qz15f6 Qz2310 Qzdd1 Qzdd2 Qz1547 Qz1533 Qzdcb Qzdcd Qzdcc Qz2313 Qz54.





Theorem price_journal_and_key {F}(start c:state 64 F)lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start admission_binding c ->
lower<=clock c ->FLOOKUP(globals c)(strlit "bo")=Some(ValWord bo) ->
exists key log,w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo /\
forall p u,reached admission_binding c p u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M B Prior Saved Root Time Name.
destruct(observed_block_allocation _ _ start c lower admission_after_record M B Prior Saved Root Time)as(b & init & Bo & At & Heap & Path).
rewrite Name in Bo;injection Bo as <-.
destruct(journal_before_block_output start init bo M B At Heap)as(key & log & L & H & Stable).
exists key,log;split;[exact L|split;[exact H|]];intros p u U;exact(Stable _ _ (reached_trans _ _ _ _ _ _ Path U)).
Qed.
End Qz2325.

Module Qz2326.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz1c3 Qz5fa Qzfed Qze3 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qzd54 Qz160d.
Import Qz385 Qz376 Qz679 Qz5f7 Qz63 Qz3ad Qz1c3 Qz4a.
Import Qzce3 Qz160e Qz1255 Qzd1b.
Import SourceSemantics.
Definition ancestor_one_site(p:prog 64):=match p with panLang.Call _ f [Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)|_=>false end.
Example ancestor_after_block_record:
forallb(cut_entry alloc_output_mark ancestor_one_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark ancestor_one_site before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark ancestor_one_site before_block_output history_ancestor_call=false /\
forallb(excluded_entry ancestor_one_site Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site ancestor_one_site Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry ancestor_one_site clear_family)(functions guestAst)=true /\excludes_site ancestor_one_site clear_family clear_output=true /\
ancestor_one_site output_init=false /\ancestor_one_site(Seq clear_output output_tail)=false /\ancestor_one_site history_ancestor_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem history_ancestor_preserves_block input ctxt s0 k s t lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start history_ancestor_call s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->
evaluate(history_ancestor_call,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros D start M B Prior Saved At Time Bo Small Run.
destruct(observed_block_allocation ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & initial & G & Located & Alloc & Path);rewrite Bo in G;injection G as <-.
destruct(initialized_state_record_before_output input ctxt s0 k initial bo D M Located Alloc)as(bs & Older & Keep).
destruct(block_record_at_observer ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(ancestor_return_frame en z bs (n2w 1) (bo+n2w off)%w v (Keep _ _ Path) eq_refl
ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia) Exec)) end.
Qed.
End Qz2326.

Module Qz2327.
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
Import Qz318 Qz44a Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz4f9 Qz4f Qz2ef Qz8f.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz876 Qze4 Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz121e Qz709 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qzc8d Qzab2 Qz15c9 Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7.
Import Qz1d7f Qz1d80 Qzcf0 Qz873 Qz649 Qzf7 Qz159.
Import Qz1d82 Qz16f Qz874 Qz1d81.
Import Qz1d83 Qzbb4.
Import Qz1d84.

Import Qz2310 Qz2311 Qzdd1.
Import Qz679 Qz54 Qz2313.
Import Qz2314.

Import Qze7 Qz1d7e Qz3b8 Qz4ff.
Import Qz2312 Qzded Qz785 Qz1c.
Import Qz2ac Qz18 Qz67 Qz4a6 Qz1d7c Qz161d Qze0 Qz1623 Qz230f Qz64e Qz898 Qz17c Qzfda Qze3 Qz4a Qz1dfc Qz784 Qz783 Qz173.
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Import Qz161d.
Import Qz1d7a Qz18 Qz4a Qz1c Qze0 Qze3.
Import Base.
Import Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Import Qze1.
Import Qz64e.
Import Qz64f Qz318.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import Qz54.
Import finite_map alist.
Import Qz5 Qz3 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173.
Import Qz327 Qz328.
Import Qz329 Qz32a Qz2ea Qze7.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz9f Qz4a0 Qz8c Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Import Qzaa1 Qz8dd Qz8de Qz66f Qz675 Qz5ae Qz64a Qz50e Qz184 Qz676 Qz770 Qz6a5 Qz5b0 Qz189 Qz4a Qz5ad Qz693.
Import Qzab7.
Import Qze0 Qzfc Qz81 Qz55.
Import Qz64e Qz898 Qz17c Qz1 Qze1.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1e Qze3 Qz1 Qz173 Qz1014 Qzb04 Qz1253 Qzbb4 Qz31b Qz5d5 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qzd4 Qz37e Qz2ac Qz159 Qz4a Qzbb3.
Import Qz231f Qz2312 Qz2314 Qz2320 Qz2321 Qz1d84 Qz1d7c Qz1dfc Qz679 Qzded Qz2e9 Qz230f Qz2322.
Import Qz784.
Import Qz2323 Qz2324 Qz2316 Qz1de2 Qz15e5 Qz5be Qz5bd Qzcfc Qz625 Qz23 Qz450 Qzd2a Qz44f Qz319 Qz2db.

Import Qzbb5 Qz13a3 Qz8c7 Qzfdf Qz5f7 Qz2325 Qz1d7e Qz4a6 Qz4fa Qz3b8 Qz81 Qzfda Qz3ad Qz17c Qz1941 Qz161d Qz1623 Qze0 Qz783 Qzdd1 Qz63 Qz459 Qz454.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.










Definition allocation_route:=spine_route array_mark tx_body.



(* reach-only: a heap cell of the admission band (above the state_init buffers, below the block output
   record) and below the transaction descriptor array, keeps its word from the entry to the
   address-array allocation. The htab_set field frames and the descriptor-record geometry stay premises. *)
End Qz2327.

Module Qz2328.
Import Qz54.
Import Qzfc.
Import Qze0.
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
Import Parameters SourceSemantics.
Import Qz4ff Qz176b Qz2326 Qz1940 Qz4fa Qz17c Qzc5c Qz1050 Qz1c2 Qz3b8 Qz1e Qz18 Qz5 Qz3 Qz81 Qz31b Qz5d5 Qz2ac Qzfda Qze3 Qz55 Qzf7.
Import alignment.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz5fa Qzfed Qze3 Qz17c.
Import Qz1255 Qzd54 Qz160d.
Import Qz385 Qz376 Qz679 Qz5f7 Qz63 Qz3ad Qz1c3 Qz4a.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz5fa Qzfed Qze3 Qz17c.
Import Qzd54 Qz160d.
Import Qz385 Qz376 Qz679 Qz5f7 Qz63 Qz3ad Qz1c3 Qz4a.
Import Qzce3 Qz160e Qz1255 Qzd1b.
Import SourceSemantics.
Import Qz1940 Qz2326.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem block_fresh_preserves_older {F}(start s t:state 64 F) lower bo x:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start block_fresh_call s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->
evaluate(block_fresh_call,s)=(None,t) ->memory t x=memory s x.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(block_record_at_observer block_fresh_site block_fresh_call start s lower fresh_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:guest_arenas s).
{ eapply(paired_source_arena block_fresh_site start s block_fresh_call lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(fresh_transaction_preserves en z v x Ms Exec hp fp sp Ptr Ord ltac:(lia))as(next & P & O & Grow & Keep);exact Keep end.
Qed.

Theorem history_ancestor_preserves_older input ctxt s0 k s t lower x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start history_ancestor_call s ->lower<=clock s ->
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->
evaluate(history_ancestor_call,s)=(None,t) ->memory t x=memory s x.
Proof.
intros D start M B Prior Saved At Time Small Run.
destruct(observed_block_allocation ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & initial & G & Located & Alloc & Path).
destruct(initialized_state_record_before_output input ctxt s0 k initial b D M Located Alloc)as(bs & Older & Keep).
pose proof(Small bs (Keep _ _ Path))as Bx.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(ancestor_return_frame en z bs (n2w 1) x v (Keep _ _ Path) eq_refl Bx Exec)) end.
Qed.

(* reach-only: from the first system call to the transaction loop, a cell below the block output
   record and above the block-state record keeps its word, given the system-call frame *)
Theorem systems_loop_word input ctxt s0 k initial lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->
exists b,reached Qz1e.entry_call start first_system_site b /\
follows_route systems_to_loop first_system_site b (Seq tx_loop tx_loop_tail)initial /\
forall x bo,(forall p u v,early_system p=true ->reached first_system_site b p u ->reached Qz1e.entry_call start p u ->
evaluate(p,u)=(None,v) ->lower<=clock v ->memory v x=memory u x) ->
(forall s bs,reached first_system_site b history_ancestor_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->memory initial x=memory b x.
Proof.
intros D start M B U P Site Time.
destruct(systems_before_loop start initial M Site)as(b & At & Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route (proj1 system_effects_checked) C Path)as Way.
exists b;split;[exact At|split;[exact Path|]].
intros x bo Sys Anc Bo Small.
assert(Same:forall (s t:state 64 HostMemory.HostMemory),memory_globals s=memory_globals t ->memory s x=memory b x ->memory t x=memory b x).
{ intros s t E Old;rewrite <-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(loop_prefix_effects _ b initial _ _ _ (fun s=>memory s x=memory b x) Same _ Way (proj2 system_effects_checked) C (reached_root _ _))eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite <-Old.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(classify_loop_effect p Mark)as[->|[->|Early]].
- eapply block_fresh_preserves_older;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
- exact(history_ancestor_preserves_older input ctxt s0 k s t lower x D M B U P Visit ltac:(lia) (fun bs H=>Anc s bs R H) Step).
- exact(Sys p s t Early R Visit Step ltac:(lia)).
Qed.
End Qz2328.

Module Qz2329.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz6f8 Qz8ad Qz173 Qz38a.
Import Qz159 Qzc5b Qz1c2 Qz2ac Qzc5a Qz51 Qz1 Qz8c Qzd4 Qze7.

Import Qz1653 Qzc5e Qz1bf Qz9f Qz8f Qz4f9 Qz2b5 Qz50 Qz3b8 Qz63 Qz1c3 Qzc5f.
Import alignment.

(* reach-only: from output_init to receipt_alloc (alloc bo, memzero bo, alloc txs, store bo+24)
   every heap cell below the heap pointer at output_init keeps its word, and bo is that pointer *)
Theorem publication_older_word {F}(s pub:state 64 F) hp fp sp x:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
follows_route allocation_route output_init s receipt_alloc pub ->w2n x+8<=w2n hp ->
memory pub x=memory s x /\FLOOKUP(globals pub)(strlit "bo")=Some(ValWord hp) /\
exists top,heap_ptr_at pub top /\w2n hp+88<=w2n top<=w2n heap_limit.
Proof.
intros Ms P O Route Low.
destruct Route as(q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
assert(Alloc:evaluate(allocate_output,s)=(None,a)) by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b)) by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a hp fp sp Ms P O Alloc) as(Bo & Pa & Oa & Gap).
assert(Ma:memory a=memory s).
{ clear Ea Eb Clear Bo Pa Oa Gap.
unfold allocate_output in Alloc;rewrite evaluate_eqn in Alloc;cbn [evaluate_body eval extra.OPT_MMAP] in Alloc.
rewrite (proj1 Ms) in Alloc;cbn [option.OPTION_BIND] in Alloc;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate Alloc|];rewrite fix_clock_evaluate in Alloc.
destruct(evaluate(pc,_)) as [[r|] z] eqn:Bd;[destruct r|];try discriminate Alloc.
destruct(negb _);[discriminate Alloc|];destruct(is_valid_value _ _ _ _);[injection Alloc as <-|discriminate Alloc].
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 Ms) P O L Bd) as (_ & _ & _ & _ & Mem).
exact Mem. }
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma'.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
assert(Room:w2n hp+88<=dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 88)));lia).
assert(G:globals b=globals a) by(apply(clearing_block_globals a b hp (proj1 Ma') Bo);[exact Al|exact Room|exact Clear]).
assert(Mb':forall y,w2n y+8<=w2n hp ->memory b y=memory a y).
{ intros y Y;destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Bo in Args;injection Args as <-.
destruct(clear_word_call a mid 88 hp p ls sh ret ltac:(vm_compute;reflexivity) eq_refl (proj1 Ma') Look Al Room Body) as (_ & Keep).
apply Keep;left;lia. }
set(array:=heap_next hp(n2w 88)) in *.
assert(Pb:arena_pointers b array fp sp) by(unfold arena_pointers;rewrite G;exact Pa).
assert(Mb:mapped b) by(exact(mapped_preserved _ _ _ _ Clear Ma')).
destruct(installed_binding_edge [seq_second] at_receipt_array _ _ _ _ _ receipt_alloc b c (proj2(proj2 block_array_path)) (proj1 Mb) Ec) as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(count_bytes_read b vs Args) as(n & Ntx & ->);set(top:=heap_next array(array_bytes n)).
rewrite(proj1 Mb) in L;destruct(alloc_array_call _ _ _ _ (dec_clock b) mid array fp sp val (proj1 Mb) Pb Oa L Run) as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp)).
{ rewrite(Qz2b5.preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);change(globals(set_locals ls(dec_clock b))) with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid)) in *.
assert(Wrote:evaluate(tx_store,bound)=(None,d)) by(inversion Ed;subst;assumption).
assert(V:has_word bound(strlit "txs")array) by(unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(stored_word bound d _ (loc "txs") _ array (gas_address_eval bound _ _ 24 Gb) V Wrote) as(D & Value & Keep).
destruct(store_keeps_bindings _ _ _ _ Wrote) as(Ld & Gd).
split;[|split;[rewrite Gd;exact Gb|exists top;split;[unfold heap_ptr_at;rewrite Gd;exact(proj1 Pm)|split;[unfold top;lia|exact(proj1(proj2 Om))]]]].
rewrite Keep;[|intro E;rewrite E in Low;rewrite frame_slot_offset in Low by(pose proof(w2n_lt array);lia);lia].
change(memory mid x=memory s x);rewrite Mem;change(memory b x=memory s x);rewrite Mb' by exact Low;rewrite Ma;reflexivity.
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz6f8 Qz8ad Qz173 Qz38a.
Import Qz159 Qz1c3 Qzc5b Qz1c2 Qzc5e Qz2ac Qz3b8 Qz4f9 Qzc5a Qz50 Qz51 Qz1 Qz8c Qz2b5 Qzd4 Qze7 Qz9f.
Import Qzc5f.
Import Qz1050 Qz104f Qz13d2 Qzcae Qz378 Qz3ab Qz74 Qz4fa Qzfc Qz17c Qzfda Qz150 Qz1c Qz4a Qz4a6.
Import Qz1653 Qz4ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
Import Qz1c6 Qzc5f Qz3b8 Qzc5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qz1c3 Qz362 Qz1c5.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz17c Qz150.
Import Qz104d Qzcae Qz3ab Qze3 Qz1c6 Qz74 Qz4a Qz51.
Import Qz104f Qz3b7 Qz55 Qz8f Qz40 Qz1d0.
Import Qz174e Qzc61 Qzc62 Qz378 Qz1050 Qz5f7.
Local Opaque evaluate guest_table guestAst.

Lemma declaration_child_frame {F}(p q:prog 64)(s t:state 64 F):
descend declaration_tail p=Some q ->child_run p s q t ->memory t=memory s /\globals t=globals s.
Proof. intros Dq Run;destruct Run;cbn[descend]in Dq;try discriminate;split;reflexivity. Qed.

(* ExecuteBlockCaller.reached_execute_caller, also exposing the call edge *)
Theorem execute_caller_edge {F}(start en:state 64 F):mapped start ->
reached Qz1e.entry_call start block_body en ->
exists u,reached Qz1e.entry_call start exec_call u /\reached exec_call u block_body en /\
globals en=globals u /\memory en=memory u.
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents Qz1e.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & E)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls Qz1e.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[eapply reached_child;[apply reached_root|exact Edge]|subst en;split;reflexivity]].
Qed.

Example block_environment_checked:
forallb(Qz17c.entry_ok(strlit "be")outside_block_callers)(functions guestAst)=true /\
keeps_key(strlit "be")outside_block_callers block_body=true.
Proof. vm_compute;split;reflexivity. Qed.

(* reach-only: from the execute_block call to the first system transaction, a heap cell below the
   heap pointer at the call keeps its word, and bo is that pointer *)
Theorem block_entry_word {F}(start b:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start first_system_site b ->lower<=clock b ->
exists before,reached Qz1e.entry_call start exec_call before /\reached exec_call before first_system_site b /\
FLOOKUP(globals b)(strlit "be")=FLOOKUP(globals before)(strlit "be") /\
forall x hp,heap_ptr_at before hp ->w2n x+8<=w2n hp ->memory b x=memory before x /\FLOOKUP(globals b)(strlit "bo")=Some(ValWord hp).
Proof.
intros M B U P At Cut.
destruct array_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start b Route (proj1 M) At)as(pub & Pub & Path1).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(route_reaches _ _ _ _ _ Path1)as R1.
pose proof(path_clock_bound _ _ _ _ R1)as T1.
destruct(recover_route _ _ _ _ start pub block_array_path (proj1 M) Pub)as(s & Rs & Path2).
pose proof(route_reaches _ _ _ _ _ Path2)as R2;pose proof(path_clock_bound _ _ _ _ R2)as T2.
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B U P eq_refl Rs _).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- lia. }
destruct Arenas as(hs & fs & ss & Ps & Os).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(recover_route _ _ _ _ start s (proj1 count_read_path) (proj1 M) Rs)as(e0 & Re & Path3).
pose proof(route_reaches _ _ _ _ _ Path3)as R3.
assert(Me:memory s=memory e0 /\globals s=globals e0).
{ destruct Path3 as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & -> & ->).
destruct(declaration_child_frame _ _ _ _ D1 E1)as(Ma & Ga);destruct(declaration_child_frame _ _ _ _ D2 E2)as(Mb & Gb).
split;congruence. }
destruct(execute_caller_edge start e0 M Re)as(before & Rb & Edge & Gb & Mb).
exists before;split;[exact Rb|split;[exact(reached_trans _ _ _ _ _ _ Edge(reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2 R1)))|split]].
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_environment_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Re)) (proj2 block_environment_checked)
(reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2 R1)))),Gb;reflexivity. }
intros x hp Hp Low.
assert(Eh:hs=hp).
{ unfold heap_ptr_at in Hp;pose proof(proj1 Ps)as H;rewrite(proj2 Me),Gb,Hp in H;injection H as ->;reflexivity. }
subst hs.
destruct(publication_older_word s pub hp fs ss x Ms Ps Os Path2 Low)as(Kpub & Bo & top & Top & Fit).
set(fr:=word_points_to x(memory pub x)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n hp+32)by(intros a ->;lia).
assert(Ready:funded_block_frame pub hp(w2n hp+88)fr).
{ split;[exact Bo|split;[exists top;split;[exact Top|lia]|reflexivity]]. }
destruct(transaction_array_to_first _ pub b hp fr Mp Own Ready (lexical_prefix _ _ _ _ _ pub b Route Scan (proj1 Mp) Path1))as(Bb & _ & Cell).
split;[|exact Bb].
change(memory b x=memory pub x)in Cell;rewrite Cell,Kpub,(proj1 Me),Mb;reflexivity.
Qed.
End Qz2329.

Module Qz232a.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qzfc Qz4a6.
Import Qz783 Qz77d Qz4a Qz1d7b Qz40 Qz1d7c Qz1623 Qzd76 Qz2ef Qz150.
Example address_allocation_after_record:
forallb(cut_entry alloc_output_mark (binding_name "al_addrs") before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark (binding_name "al_addrs") before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark (binding_name "al_addrs") before_block_output address_array_allocation=false /\
forallb(excluded_entry (binding_name "al_addrs") Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site (binding_name "al_addrs") Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry (binding_name "al_addrs") clear_family)(functions guestAst)=true /\excludes_site (binding_name "al_addrs") clear_family clear_output=true /\
(binding_name "al_addrs") output_init=false /\(binding_name "al_addrs")(Seq clear_output output_tail)=false /\(binding_name "al_addrs") address_array_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz232a.

Module Qz232b.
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
Import Qz318 Qz44a Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz4f9 Qz4f Qz2ef Qz8f.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz876 Qze4 Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz121e Qz709 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qzc8d Qzab2 Qz15c9 Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7.
Import Qz1d7f Qz1d80 Qzcf0 Qz873 Qz649 Qzf7 Qz159.
Import Qz1d82 Qz16f Qz874 Qz1d81.
Import Qz1d83 Qzbb4.
Import Qz1d84.

Import Qz2310 Qz2311 Qzdd1.
Import Qz679 Qz54 Qz2313.
Import Qz2314.

Import Qze7 Qz1d7e Qz3b8 Qz4ff.
Import Qz2312 Qzded Qz785 Qz1c.
Import Qz2ac Qz18 Qz67 Qz4a6 Qz1d7c Qz161d Qze0 Qz1623 Qz230f Qz64e Qz898 Qz17c Qzfda Qze3 Qz4a Qz1dfc Qz784 Qz783 Qz173.
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Import Qz161d.
Import Qz1d7a Qz18 Qz4a Qz1c Qze0 Qze3.
Import Base.
Import Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Import Qze1.
Import Qz64e.
Import Qz64f Qz318.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import Qz54.
Import finite_map alist.
Import Qz5 Qz3 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173.
Import Qz327 Qz328.
Import Qz329 Qz32a Qz2ea Qze7.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz9f Qz4a0 Qz8c Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Import Qzaa1 Qz8dd Qz8de Qz66f Qz675 Qz5ae Qz64a Qz50e Qz184 Qz676 Qz770 Qz6a5 Qz5b0 Qz189 Qz4a Qz5ad Qz693.
Import Qzab7.
Import Qze0 Qzfc Qz81 Qz55.
Import Qz64e Qz898 Qz17c Qz1 Qze1.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1e Qze3 Qz1 Qz173 Qz1014 Qzb04 Qz1253 Qzbb4 Qz31b Qz5d5 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qzd4 Qz37e Qz2ac Qz159 Qz4a Qzbb3.
Import Qz231f Qz2312 Qz2314 Qz2320 Qz2321 Qz1d84 Qz1d7c Qz1dfc Qz679 Qzded Qz2e9 Qz230f Qz2322.
Import Qz784.
Import Qz2323 Qz2324 Qz2316 Qz1de2 Qz15e5 Qz5be Qz5bd Qzcfc Qz625 Qz23 Qz450 Qzd2a Qz44f Qz319 Qz2db.

Import Qzbb5 Qz13a3 Qz8c7 Qzfdf Qz5f7 Qz2325 Qz1d7e Qz4a6 Qz4fa Qz3b8 Qz81 Qzfda Qz3ad Qz17c Qz1941 Qz161d Qz1623 Qze0 Qz783 Qzdd1 Qz63 Qz459 Qz454.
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
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Import Qz1770 Qz1255 Qz160e.
Import SourceSemantics.

Import Qz1.

Import Qzc5c Qzc56 Qz31b.
Import Qz1c7 Qzc57 Qzc59 Qz3b8 Qz32b Qz383.
Import Qz1774.
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qz1e.
Import Qz1770 Qz1255 Qz160e.
Import Qzf Qz6ad Qz17c Qz71f Qzd1c Qz469 Qze3 Qz8b8 Qzccc Qzcca.
Import Qz1775.
Import Qz54.
Import Qzfc.
Import Qze0.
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
Import Parameters SourceSemantics.
Import Qz4ff Qz176b Qz2326 Qz1940 Qz4fa Qz17c Qzc5c Qz1050 Qz1c2 Qz3b8 Qz1e Qz18 Qz5 Qz3 Qz81 Qz31b Qz5d5 Qz2ac Qzfda Qze3 Qz55 Qzf7.
Import alignment.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz5fa Qzfed Qze3 Qz17c.
Import Qz1255 Qzd54 Qz160d.
Import Qz385 Qz376 Qz679 Qz5f7 Qz63 Qz3ad Qz1c3 Qz4a.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz5fa Qzfed Qze3 Qz17c.
Import Qzd54 Qz160d.
Import Qz385 Qz376 Qz679 Qz5f7 Qz63 Qz3ad Qz1c3 Qz4a.
Import Qzce3 Qz160e Qz1255 Qzd1b.
Import SourceSemantics.
Import Qz1940 Qz2326.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz6f8 Qz8ad Qz173 Qz38a.
Import Qz159 Qzc5b Qz1c2 Qz2ac Qzc5a Qz51 Qz1 Qz8c Qzd4 Qze7.

Import Qz1653 Qzc5e Qz1bf Qz9f Qz8f Qz4f9 Qz2b5 Qz50 Qz3b8 Qz63 Qz1c3 Qzc5f.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz6f8 Qz8ad Qz173 Qz38a.
Import Qz159 Qz1c3 Qzc5b Qz1c2 Qzc5e Qz2ac Qz3b8 Qz4f9 Qzc5a Qz50 Qz51 Qz1 Qz8c Qz2b5 Qzd4 Qze7 Qz9f.
Import Qzc5f.
Import Qz1050 Qz104f Qz13d2 Qzcae Qz378 Qz3ab Qz74 Qz4fa Qzfc Qz17c Qzfda Qz150 Qz1c Qz4a Qz4a6.
Import Qz1653 Qz4ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
Import Qz1c6 Qzc5f Qz3b8 Qzc5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qz1c3 Qz362 Qz1c5.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz17c Qz150.
Import Qz104d Qzcae Qz3ab Qze3 Qz1c6 Qz74 Qz4a Qz51.
Import Qz104f Qz3b7 Qz55 Qz8f Qz40 Qz1d0.
Import Qz174e Qzc61 Qzc62 Qz378 Qz1050 Qz5f7.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz8f Qz2ac.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz876 Qze4 Qz173 Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qzfc Qz4a6.
Import Qz783 Qz77d Qz4a Qz1d7b Qz40 Qz1d7c Qz1623 Qzd76 Qz2ef Qz150.
Import Qz2327 Qz1776 Qz2328 Qz2329 Qz232a Qzbb5 Qz176b Qzc61 Qzfdf Qz17c Qzfda Qzd2a Qz3ab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the same proposition as AllocationBeneficiaryKey.beneficiary_execution_frame_at on the lead branch *)



(* remaining obligations, each for the block environment word be+32 *)
Definition system_environment_word {F}(start:state 64 F) lower:=forall p u v be,early_system p=true ->
reached Qz1e.entry_call start p u ->FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->
evaluate(p,u)=(None,v) ->lower<=clock v ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w.
End Qz232b.

Module Qz232c.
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
Import Qze1 Qz55 Qz4ff Qzc14 Qz318 Qz1011 Qz6f8 Qz624 Qz625.
Import Qzc63 Qzc60 Qzcac Qz1918 Qz191c Qz191a Qz191b Qzd3e Qz191f Qz18f9 Qz1628 Qz191e Qz2309 Qz230a Qz8f5 Qz230d Qz2308 Qz44a Qz8ea Qz42 Qz31e Qz8f4 Qze3 Qz787 Qz23 Qz450 Qz44f Qz191d Qzc49.
Import Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc5e Qz9f Qz1bf Qzf0 Qz74 Qz2e9 Qzfc Qz4fa Qz51 Qz1c.
Import Qz5d5.
Import Qz230e Qz232b Qz786 Qzd2a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition heads:=match environment_prefix with Seq a (Seq b (Seq c (Seq d (Seq e _))))=>[a;b;c;d;e] |_=>[] end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0) end.
Local Example prefix_shape:environment_prefix=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq write_beneficiary beneficiary_prefix)))).
Proof. vm_compute. reflexivity. Qed.

Local Lemma environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

(* the block environment allocation: be is the old heap pointer and the heap moves past its 120 bytes *)
Theorem environment_heap_word {F}(s t:state 64 F) hp fp sp:mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(before_mark(before_call "execute_block")environment_setup,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\heap_ptr_at t(heap_next hp(n2w 120)) /\w2n hp+120<=w2n(heap_next hp(n2w 120)).
Proof.
intros M P O Run.
change(evaluate(Seq panLang.Skip(Seq env_alloc(Seq clear_environment environment_prefix)),s)=(None,t)) in Run.
destruct(seq_done _ _ _ _ Run) as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(seq_done _ _ _ _ R) as(b & Alloc & Rest).
destruct(seq_done _ _ _ _ Rest) as(c & Clear & Writes).
destruct(environment_block_frontier s b hp fp sp M P O Alloc) as(B & Pb & _ & Fit & _).
assert(Mb:=mapped_preserved _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 120)));lia).
pose proof(mapped_preserved _ _ _ _ Clear Mb)as Mc.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 Mb) Look (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(lia) Body) as(G & _).
assert(Gc:globals(set_locals(locals b)mid)=globals b)by exact G.
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(rewrite Gc;exact B).
rewrite prefix_shape in Writes.
destruct(environment_store_step _ _ 0 _ _ hp ltac:(lia) Mc Bc Room Writes)as(d1 & W1 & M1 & L1 & G1 & _).
destruct(environment_store_step _ _ 8 _ _ hp ltac:(lia) M1 ltac:(rewrite G1;exact Bc) Room W1)as(d2 & W2 & M2 & L2 & G2 & _).
destruct(environment_store_step _ _ 16 _ _ hp ltac:(lia) M2 ltac:(rewrite G2,G1;exact Bc) Room W2)as(d3 & W3 & M3 & L3 & G3 & _).
destruct(environment_store_step _ _ 24 _ _ hp ltac:(lia) M3 ltac:(rewrite G3,G2,G1;exact Bc) Room W3)as(d4 & W4 & M4 & L4 & G4 & _).
destruct(seq_done _ _ _ _ W4)as(u & Put & Tail).
pose proof(proj2(store_keeps_bindings _ _ _ _ Put))as Gu.
assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord hp))by(rewrite Gu,G4,G3,G2,G1;exact Bc).
destruct(beneficiary_prefix_safe F u t hp(mapped_preserved _ _ _ _ Put M4) Bu Room Tail)as(Gt & _).
assert(All:globals t=globals b)by(rewrite Gt,Gu,G4,G3,G2,G1;exact Gc).
split;[rewrite All;exact B|split;[unfold heap_ptr_at;rewrite All;exact(proj1 Pb)|exact Fit]].
Qed.

(* execute_environment_heap from the actual environment allocation, under the lower cut *)
End Qz232c.

Module Qz232d.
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
Import Qze1 Qz55 Qz4ff Qzc14 Qz318 Qz1011 Qz6f8 Qz624 Qz625.
Import Qzc63 Qzc60 Qzcac Qz1918 Qz191c Qz191a Qz191b Qzd3e Qz191f Qz18f9 Qz1628 Qz191e Qz2309 Qz230a Qz8f5 Qz230d Qz2308 Qz44a Qz8ea Qz42 Qz31e Qz8f4 Qze3 Qz787 Qz23 Qz450 Qz44f Qz191d Qzc49.
Import Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc5e Qz9f Qz1bf Qzf0 Qz74 Qz2e9 Qzfc Qz4fa Qz51 Qz1c.
Import Qz5d5.
Import Qz230e Qz232b Qz786 Qzd2a.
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
Import alignment.
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz8e9 Qz5fa Qz382 Qz600 Qz333 Qz3ac Qze1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qz8f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c3 Qz3 Qz17c Qz32a Qz6ad Qzd52 Qz876 Qz18 Qze1 Qz81 Qz88f Qz3ab Qz330 Qzd53 Qz32b Qze3 Qz5 Qz1e Qzd51 Qz6ac Qz600 Qz890 Qz159 Qz173 Qz8f Qz4f.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz2ac Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc49 Qzc47 Qz96d Qzc4a Qz876 Qz6ad Qz877 Qze3 Qz81 Qze1 Qz31e Qz318 Qz32a Qz1e Qz8ea Qz42 Qz56 Qz55 Qz3 Qz5 Qz1 Qz1c5 Qz44a Qz2d2 Qzd4 Qze6 Qz8eb.
Import Qz3b8 Qzd3b.
Import SourceSemantics.
Import Qzc46 Qz8ec Qz8f3 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qzb5c Qzc48 Qz23 Qzb9c.
Import Qz232c Qzab6 Qzcca Qzd54 Qz8d4 Qzd52 Qzd3b Qz2e9 Qz55 Qz4fa Qz17c Qz624 Qz6ac Qz8e9 Qz8e8 Qz6ad Qz3ae Qz3ad Qz927.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the block state record and the journal lie below the heap after state_init *)
Theorem initialized_tail_state_record input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
exists bs stop,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\heap_ptr_at st stop /\w2n bs+80<=w2n stop.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0)by exact(returned_discard_has_clock _ _ _ _ Returned).
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_record_tables _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(base & stop & B & _ & H & _ & Lo & _).
exists base,stop;split;[exact B|split;[exact H|exact(proj1 Lo)]].
Qed.

Example header_observer_checked:
List.forallb(excluded_entry header_bind_mark before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry header_bind_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma before_header_site {F} a b(s u:state 64 F):code s=guest_table ->
header_bind_mark(Seq a b)=false ->excludes_site header_bind_mark before_database_calls a=true ->
reached(Seq a b)s header_binding u ->exists t,evaluate(a,s)=(None,t) /\reached b t header_binding u.
Proof.
intros C Off Clean Path;assert(Mark:header_bind_mark header_binding=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 header_observer_checked) _ _ _ _ C Clean Rest);congruence|eauto].
Qed.

(* as WrapperNibbleWorkspace.wrapper_nibble_workspace, at the payload header binding *)
Theorem header_nibble_workspace {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start header_binding u ->heap_ptr_at u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached header_binding u p st ->
FLOOKUP(globals st)nibble_key=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry header_binding u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_header_site first_initializer _ entry u (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_header_site sha_start _ a u (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_header_site sponge_start _ b u (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_header_site mpt_ssz_start _ c u (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_header_site mpt_start _ d u (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
assert(Within:keeps_key nibble_key after_mpt_calls header_binding=true)by(vm_compute;reflexivity).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ header_bind_mark (proj2 header_observer_checked) Marks Writes Floor header_binding u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) Within Visit)).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.

Example location_keys_checked:
forallb(Qz17c.entry_ok sk_key after_init_name)(functions guestAst)=true /\
forallb(Qz17c.entry_ok(strlit "journal")after_init_name)(functions guestAst)=true /\
forallb(Qz17c.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\
forallb(Qz17c.entry_ok nibble_key after_mpt_calls)(functions guestAst)=true /\
forallb(Qz17c.entry_ok workspace_key post_workspace_function)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

(* the block environment word lies above every startup and state_init buffer *)
Definition environment_located {F}(before:state 64 F)(a:word 64):=
w2n sponge_frontier<=w2n a /\
(forall ws,FLOOKUP(globals before)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall buf,FLOOKUP(globals before)nibble_key=Some(ValWord buf) ->w2n buf+64<=w2n a) /\
(forall key,FLOOKUP(globals before)sk_key=Some(ValWord key) ->w2n key+64<=w2n a) /\
(forall log,FLOOKUP(globals before)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n a) /\
(forall bs,FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n a).

Theorem environment_locations_cut input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall before,reached Qz1e.entry_call start exec_call before ->lower<=clock before ->
exists be hp,FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\heap_ptr_at before hp /\w2n(be+n2w 32)%w+8<=w2n hp /\
digit_workspace_before start(be+n2w 32)%w /\environment_located before(be+n2w 32)%w.
Proof.
intros D start Prior Saved before A Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h2 & bindings & rt & To2 & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h2 D To2)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(header_input_before_payload input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront & Gap & SiDigit & Keys).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act Ar)as(_ & Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:has_word e(strlit "si")si) end.
{ unfold has_word;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(header_beneficiary_return input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(path_clock_bound _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))
as(-> & st & raw & Rst & Raw & Hst & W & Fl).
destruct(raw_header_source start st (proj1 M) Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold has_word in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(payload_header_binding_entry start en3 (proj1 M) En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(unique_header_binding_state start h3 h2 (proj1 M) To3 To2)as ->.
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold has_word in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold gas_cell in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(header_binding_raw input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:allocated_through(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(execution_constructor_to_validation_cut start resumed before (hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(reached_validator_workspace start v validation_site M Base (declared_workspace_zero _ _ D) eq_refl Root)as(ws & HpW & Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(execution_validated_memory_above_workspace input ctxt s0 k v before (hdr+n2w 40)%w (w2n(hdr+n2w 24)%w) D Root Next Arenas Floor
(ex_intro _ ws (conj Wv WsLow)))
as(env & E & Rest & Ae & Words).
destruct(execution_environment_preserves_cut start env before (hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab & _).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w (N.le_refl _) ltac:(lia) ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia) ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(environment_arenas start env lower M Base Prior Saved E ltac:(pose proof(path_clock_bound _ _ _ _ Rest);lia))as(hp & fp & sp & P & O).
destruct Ae as(ptr & Pp & Lo & _);rewrite(proj1 P)in Pp;injection Pp as <-.
destruct(environment_route _ env before (proj1 Me) Rest)as(t & Path & Tail).
pose proof(route_reaches _ _ _ _ _ Path)as At.
pose proof(execute_suffix_caller t before (path_code _ _ (proj1 Me) _ _ At) Tail)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Me) Path))as(last & Run & Mg).
destruct(environment_heap_word env last hp fp sp Me P O Run)as(Be & Ht & Grow).
unfold heap_ptr_at in Ht;rewrite(f_equal snd Mg:globals last=globals before)in Be,Ht.
assert(HpLim:w2n hp<=scratchStart)by exact(proj1(proj2 O)).
assert(Off:w2n(hp+n2w 32)%w=w2n hp+32)by(apply frame_slot_offset;change scratchStart with 2952790016 in HpLim;change(dimword 64)with 18446744073709551616;lia).
(* state_init buffers, read at the header binding *)
pose proof(path_code _ _ (proj1 M) _ _ To2)as C2.
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) (proj1 M) To2)as(sti & Reach & Route).
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cst.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ sti h2 (proj1 header_scan_checked) (proj1(proj2 header_scan_checked)) Cst Route))as(mid & RunB & MgB).
pose proof(read_only_sound _ (@no_reads_sound _) _ (proj2(proj2 header_scan_checked)) _ _ _ Cst RunB)as MgS.
assert(Gh:globals h2=globals sti)by(change(snd(memory_globals h2)=snd(memory_globals sti));rewrite <-MgB,MgS;reflexivity).
destruct(initialized_tail_journal start sti M Base Reach)as(buf & log & stop & (Sk & J & _ & Ps) & Gbl & Glog & _).
destruct(initialized_tail_state_record input ctxt s0 k sti D Reach)as(bs & stop' & Bs & Ps' & Gbs).
unfold heap_ptr_at in Ptr,Ps';rewrite Gh in Ptr;rewrite Ptr in Ps,Ps';injection Ps as <-;injection Ps' as <-.
destruct(header_nibble_workspace start h2 hdr M Base To2 ltac:(unfold heap_ptr_at;rewrite Gh;exact Ptr))as(nib & Gnib & Nk).
pose proof(Nk _ _ (reached_root _ _))as N2.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
(* carried from the header binding to the execute_block call *)
assert(Carry:forall key allowed val,forallb(Qz17c.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed payload_header_body=true ->keeps_key key allowed Qz8f4.constructor_tail=true ->
FLOOKUP(globals h2)key=Some val ->FLOOKUP(globals before)key=Some val).
{ intros key allowed val Cl K1 K2 V.
rewrite(proj2(reached_keeps_key _ _ Cl _ _ _ _ (path_code _ _ (proj1 M) _ _ Resume) K2 To)).
change(FLOOKUP(globals fin)key=Some val).
rewrite(run_keeps_key _ _ Cl (payload_header_body,_) (path_code _ _ (proj1 M) _ _ En) K1 _ _ Whole);exact V. }
assert(SkB:FLOOKUP(globals before)sk_key=Some(ValWord buf))by(apply(Carry _ _ _ CSk);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Sk]).
assert(JB:FLOOKUP(globals before)(strlit "journal")=Some(ValWord log))by(apply(Carry _ _ _ CJ);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact J]).
assert(BsB:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(apply(Carry _ _ _ CBs);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Bs]).
assert(NB:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(apply(Carry _ _ _ CNib);[vm_compute;reflexivity|vm_compute;reflexivity|exact N2]).
assert(WB:FLOOKUP(globals before)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ CWs _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function validation_site=true) Next));exact Wv. }
(* Limit arithmetic to allocation bounds. In particular, keep the
    reconstructed states out of the arithmetic context. *)
clear - Be Ht Off Grow SiDigit SiFront Gap Low Room WsLow Slot Top Lo Gnib Gbl Glog Gbs WB NB SkB JB BsB.
exists hp,(heap_next hp(n2w 120));split;[exact Be|split;[exact Ht|split;[rewrite Off;lia|split]]].
{ intros w Hw;pose proof(SiDigit w Hw);rewrite Off;lia. }
unfold environment_located;rewrite !Off;split;[lia|split;[intros w Hw;rewrite WB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite NB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite SkB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite JB in Hw;injection Hw as <-;lia|intros w Hw;rewrite BsB in Hw;injection Hw as <-;lia]]]]].
Qed.
End Qz232d.

Module Qz232e.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz44f Qz2ac.
Import Qz8ec Qzbe7 Qz624.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import alignment.
Import Qz152a Qz138e Qz138f Qz138d Qz152b Qz1a9 Qzc84 Qzc85.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1aaa Qz1aab Qzcca Qzd52 Qzd54 Qz8f2 Qz10d5 Qzdf7.
Import Qz159 Qz232d Qz1d10.
Theorem dispatch_key_limits input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
exists bs kb,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) /\
w2n kb+32<=w2n heap_limit /\w2n(block_key_address bs)+52<=w2n heap_limit.
Proof.
intros D start Site.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(bs & kb & Lo & Al & Bs & Wk & Space).
exists bs,kb;split;[exact Bs|];split;[exact Wk|].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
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
End Qz232e.

Module Qz232f.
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
Import Qz1d10 Qz188a Qz1a9 Qzde Qz127b Qz23 Qz1aac Qz1aad Qzd52 Qz1bef Qz1ef2 Qz18 Qz2ac Qz81 Qze97 Qz5 Qz1e.
Import Qz1c2b Qz21e2 Qz1d07 Qz1899 Qzd4 Qz473 Qz2306.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3 Qz2307 Qz232e Qz1eef Qz186f Qz8f2 Qze3 Qz54.

Definition store_sites lower (s:S)(ev rec:word 64):=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->table_store_frames s h ev rec lower.

Theorem store_initialized_target input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->store_observation s ev rec t.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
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
End Qz232f.

Module Qz2330.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2144 Qz229e Qz2164 Qz17c Qz1bfb Qz1c03 Qz1c23 Qz1bef Qz18 Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Definition store_allow f:=gs_allow f ||gallow["get_account_optional";"get_pre_state_account_optional";"get_storage_original";"htab_has";"htab_new";"jset";"set_storage";"warm_storage_key"]f.
Lemma store_allow_checked:List.forallb store_allow storage_table_writers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma store_keys_checked:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
List.forallb(Qz17c.entry_ok k store_allow)(functions guestAst))Qz1c23.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem table_write_keys {F}(s x z:state 64 F) ev rec f args body ls rt v:
mapped x ->List.In f storage_table_writers ->qbb s ev rec x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall k,List.In k Qz1c23.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M In Live En Run k K.
pose proof(proj1(List.forallb_forall _ _)store_keys_checked k K)as Check.
apply orb_true_iff in Check as[E|Chk].
- apply bool_decide_spec in E;subst k.
destruct(proj1(proj2(proj1(proj1 Live))))as(base & cap & top & _ & _ & Ptr & _).
assert(W:List.In f sstore_writers)by(exact(or_intror(or_intror In))).
rewrite Ptr;exact(write_scratch x z top f args body ls rt v M W Ptr En Run).
- pose proof(proj1(List.forallb_forall _ _)store_allow_checked f In)as A.
exact(Qz17c.run_keeps_key k store_allow Chk(body,set_locals ls(dec_clock x))(proj1 M)
(Qz17c.allowed_callee k store_allow Chk x f args body ls rt (proj1 M) En A)_ _ Run).
Qed.
End Qz2330.

Module Qz2331.
Import Qz182f Qz1d09.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c14 Qz212c Qz212f Qz2130 Qz3 Qz1387 Qzde Qz1454 Qzf21 Qz18 Qzdf7 Qz31e Qz54 Qz55 Qz127d Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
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
pose proof(Qz1c14.rfq_of bs pl rows n bo arr tx log builder msg fence first ev kb Lo Hi u (proj1 Lu))as R.
destruct Eff as[Stack|[Key|Sk]].
- refine(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B _)).
intros addr (Low & _);apply Stack;intro Bad;pose proof(stack_cells_high ev addr Fr Bad);change scratchStart with (w2n heap_limit)in Low;lia.
- exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B(fun addr H=>Key addr(proj2 H)))).
- exact(runtime_storage_key_frame u z bs pl rows n bo arr tx log builder msg fence first
(proj1 Lu)(proj1 Order)(proj2 Order)Gl D B Sk). }
exact(proj2(Move (state_frame x) x eq_refl(sstore_before_warm h x Q site args(proj1 M)
(Move h (state_frame h)eq_refl Initial)Calls At Here))).
Qed.
End Qz2331.

Module Qz2332.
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
Import Qz2164 Qz1c10 Qz3 Qz1d10 Qz1eef Qz1899 Qz188a Qz1388 Qz1531 Qz1a9 Qzde Qz23 Qz1aac Qz1aad Qz11ff Qz1bef Qz232f Qzf21 Qz18 Qz2ac Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz2330 Qz2331.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import asm.
Import alignment.
Import Qz182f Qz1862 Qz1d0b.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition store_memory lower(s:S)(ev rec:word 64):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.

Import Qz2307 Qz22ea Qzd4.

Lemma warm_store_words input ctxt s0 k (s:S) ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->qbb s ev rec x ->
Qz81.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
(preserves_reservations s x bs tx msg fence first /\
packet_reservations x z bs tx msg fence first (fun _ _=>True)) /\
gas_cell z msg 32=gas_cell x msg 32 /\(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Proof.
intros D start Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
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
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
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
reached Qz1e.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
store_memory lower s ev rec ->store_sites lower s ev rec.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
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
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
memory z watch=memory x watch.

Definition store_recipient_calls {F} lower(s:state 64 F)(ev rec msg:word 64):=
store_packet_calls lower s ev rec (msg+n2w 32)%w.

Theorem store_recipient_frames input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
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

Import Qz22fe.
Theorem store_packet_frames input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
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
End Qz2332.

Module Qz2333.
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
Import Qz8d7 Qz2219 Qz229a Qz182f Qz22f3 Qz22f6 Qz129a Qz6a5 Qz8c5 Qz221a Qz21de Qz1c32 Qz210a Qzd4 Qz3 Qz1 Qz1388 Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qz54 Qz22fb Qze3 Qze97 Qz12ad Qz5 Qz1e Qz4f.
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
reached Qz1e.entry_call start body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
receipt_write_layout s msg ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Visit U P (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & target & kb &
Tables & Sponge & B & L & Addr & Key & Route & Post) Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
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
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Kp Kb Arg Ta).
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
End Qz2333.

Module Qz2334.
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
Import Qz1c13 Qz2164 Qz1c11 Qz105f Qzd4 Qz3 Qz1 Qz1a9 Qz1aad Qz11ff Qz1bef Qzdf7 Qz185f Qz5d5 Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz2303 Qz2305 Qz2302 Qze3 Qz5 Qzc08 Qz1010 Qz1e Qz2332.
Import Qz22ec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Import Qz2333.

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
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->store_read_layout start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->store_read_layout start(set_locals ls(dec_clock x))msg false) /\
(f=strlit "set_storage" ->receipt_write_layout(set_locals ls(dec_clock x))msg).

Theorem store_calls_from_layout input ctxt s0 k lower (s:S) ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_table_duties start lower s ev rec msg ->store_recipient_calls lower s ev rec msg.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old & Current & Write).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=guest_table)by exact(path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
pose proof(lreach_code _ _ _ _ (path_code _ _ Cs _ _ At) Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP guest_table(strlit "get_storage_original")=Some
([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Work & Low & Sep & Cache & addr & Key & Addr).
exact(original_recipient input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb
D Site Visit U P Cut Work Low Sep Cache Key Addr Run).
- assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Work & Low & Sep & Cache & Order).
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site Visit)as(b & Hb & Sk).
pose proof Cache as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
rewrite Bs in Hb;injection Hb as <-.
exact(current_recipient input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb
D Site Visit U P Cut Work Low Sep Cache Sk Order Run).
- assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some
([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(set_storage_recipient input ctxt s0 k lower _ z msg v D
(reached_trans _ _ _ _ _ _ Site Visit) U P (Write eq_refl) Run Time).
Qed.
End Qz2334.

Module Qz2335.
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
Import Qz1c13 Qz2164 Qz1c11 Qz105f Qzd4 Qz3 Qz1 Qz1a9 Qz1aad Qz11ff Qz1bef Qzdf7 Qz185f Qz5d5 Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz2303 Qz2305 Qz2302 Qze3 Qz5 Qzc08 Qz1010 Qz1e Qz2332.
Import Qz22ec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Import Qz22fd Qzf0d Qz670.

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
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch true) /\
(f=strlit "get_storage" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch false) /\
(f=strlit "set_storage" ->receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch).

Theorem packet_calls_from_layout input ctxt s0 k lower (s:S) ev rec msg watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
packet_table_duties start lower s ev rec msg watch ->store_packet_calls lower s ev rec watch.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old & Current & Write).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=guest_table)by exact(path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
pose proof(lreach_code _ _ _ _ (path_code _ _ Cs _ _ At) Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP guest_table(strlit "get_storage_original")=Some
([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & X & base & len & RT & Own & Cell & High & Floor & Work & Low & Sep & Cache & addr & Key & Addr).
exact(original_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & X & base & len & RT & Own & Cell & High & Floor & Work & Low & Sep & Cache & Order).
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site Visit)as(b & Hb & Sk).
pose proof Cache as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
rewrite Bs in Hb;injection Hb as <-.
exact(current_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run).
- assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some
([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(set_storage_packet input ctxt s0 k lower _ z msg watch v D
(reached_trans _ _ _ _ _ _ Site Visit) U P (Write eq_refl) Run Time).
Qed.
End Qz2335.

Module Qz2336.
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
Import Qz2164 Qz3 Qz1a9 Qz1bef Qz31e Qz81 Qz54 Qz22fd Qz2334 Qz2335 Qz2302 Qzf0d Qz5 Qz670 Qzc08 Qz1010 Qz159 Qzc0d.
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
Qz81.entry_call x f args body ls rt ->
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
End Qz2336.

Module Qz2337.
Import Qz212c Qz212d.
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
Import Qz133c Qz1c09 Qz1f0d Qz182f Qzd4 Qz3 Qz1d10 Qz1eef Qz1a9 Qz23 Qz1aad Qz1bef Qzf26 Qz18 Qz2ac Qz31e Qz81 Qz54 Qzed2 Qz22ef Qz22f1 Qz22f2 Qz2336 Qz22fd Qz1981 Qz1377 Qze96 Qze3 Qz5 Qz670 Qzc08 Qz1010 Qz1e Qz8f2 Qz6ac.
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
reached Qz1e.entry_call start frame_dispatch_call s ->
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
Qz81.entry_call x (strlit "set_storage") args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch.

Lemma store_sites_with_original {F}(s:state 64 F) lower ev rec msg watch:
(forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site x args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
cache_packet_word (set_locals ls(dec_clock x))msg watch) ->
(forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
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
End Qz2337.

Module Qz2338.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz1f4d.
Import Qz1b6d Qzf2 Qzd4 Qz1893 Qz188f Qz4a Qz3d1 Qz8b1 Qz1874 Qz1374 Qz2e5 Qz6f6 Qz3b9 Qz3ca Qz1375.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


(* A creation return can only witness first loss if its continuation
   names a different message from the active child. *)
Definition creation_mismatch (before:S):Prop:=
exists child rec parent prev message rest,
current_chain before child rec ((parent,prev)::rest) /\
frame_link before rec parent prev (n2w 2) message /\
gas_cell before child 112<>panSem.Word message.

(* Include suspended frames so the property can be recovered on a pop. *)
Definition creation_pairs (s:S) (frames:list(word 64*word 64)):Prop:=
forall p r,List.In(p,r)frames ->gas_cell s r 16=panSem.Word(n2w 2) ->
gas_cell s p 112=gas_cell s r 40.

Definition creation_links (s:S):Prop:=
forall ev rec tail,current_chain s ev rec tail ->creation_pairs s ((ev,rec)::tail).

Lemma creation_matches s:creation_links s ->~creation_mismatch s.
Proof.
intros Keep (e & r & p & prev & m & tail & C & (_ & _ & Tag & Msg) & Bad).
apply Bad;exact(eq_trans(Keep e r _ C e r (or_introl eq_refl) Tag)Msg).
Qed.

Lemma creation_seed head n:reflected_potential 1 head=Some n ->
creation_links(dec_clock(initial_frames head)).
Proof.
intros Meter ev top tail (A & B & Ch).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(dec_clock(initial_frames head))e r Tag))as Eq.
injection Eq as ->;intros p q [Z|[]] T;injection Z as <- <-.
change(gas_cell head r 16=panSem.Word(n2w 2))in T;rewrite Tag in T;discriminate.
Qed.

Lemma creation_chain (s:S) ev rec tail:
current_chain s ev rec tail ->creation_pairs s ((ev,rec)::tail) ->creation_links s.
Proof.
intros (A & B & Chain) Good e r fs (E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma nested_pair_gap root stack frames:
nested_frames root stack frames ->forall p r,List.In(p,r)frames ->w2n r+104<=w2n p.
Proof.
intro N;induction N;intros p r [Eq|I];try(injection Eq as <- <-;assumption).
- contradiction.
- exact(IHN p r I).
Qed.

Lemma creation_pairs_observed (s t:S) ev rec tail root stack:
nested_frames root stack ((ev,rec)::tail) ->
observed_equal s t ev rec ->gas_cell t ev 112=gas_cell s ev 112 ->
creation_pairs s ((ev,rec)::tail) ->creation_pairs t ((ev,rec)::tail).
Proof.
intros N Obs Msg Old.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
intros p r I Tag.
assert(Keep:forall i,List.In i link_offsets ->gas_cell t r i=gas_cell s r i)
by(intros i W;exact(Obs _ (Links (p,r) I i W))).
rewrite Keep in Tag by(cbn;tauto);rewrite Keep by(cbn;tauto).
refine(eq_trans _ (Old p r I Tag)).
destruct I as[Eq|InTail];[injection Eq as <- <-;exact Msg|].
destruct(nested_records_above _ _ _ _ _ N p r InTail)as(Above & _ & Roof & _).
pose proof(nested_pair_gap _ _ _ N p r (or_intror InTail)).
pose proof(nested_pair_gap _ _ _ N ev rec (or_introl eq_refl)).
change scratchEnd with 2965299200 in Roof.
unfold gas_cell;apply Obs;split.
- right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_observed (s t:S) ev rec tail root stack:
spill_chain s ev rec ((ev,rec)::tail) ->nested_frames root stack ((ev,rec)::tail) ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->gas_cell t ev 112=gas_cell s ev 112 ->
creation_pairs s ((ev,rec)::tail) ->creation_links t.
Proof.
intros Chain N A R Obs Msg Old.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
apply(creation_chain t ev rec tail(conj A(conj R(transport_spill_links s t ev rec _ _ Chain Links Obs)))).
exact(creation_pairs_observed s t ev rec tail root stack N Obs Msg Old).
Qed.

Lemma creation_pop (s t:S) child top parent prev tail root stack:
current_chain s child top ((parent,prev)::tail) ->
nested_frames root stack ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->gas_cell t parent 112=gas_cell s parent 112 ->
creation_links s ->creation_links t.
Proof.
intros C N A R Obs Msg Old.
refine(creation_observed s t parent prev tail root stack _ N A R Obs Msg _).
- destruct C as(_ & _ & Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub.
- intros p r I;exact(Old child top _ C p r (or_intror I)).
Qed.

(* On a push, the new child stores its own message and the suspended
   chain only needs the same observed words as on an ordinary dispatch. *)
Lemma creation_push (s t:S) ev rec tail root stack child top:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
current_chain t child top ((ev,rec)::tail) ->
observed_equal s t ev rec ->gas_cell t ev 112=gas_cell s ev 112 ->
(gas_cell t top 16=panSem.Word(n2w 2) ->gas_cell t child 112=gas_cell t top 40) ->
creation_links s ->creation_links t.
Proof.
intros C N Ct Obs Msg New Old.
apply(creation_chain t child top _ Ct).
intros p r [Eq|I];[injection Eq as <- <-;exact New|].
exact(creation_pairs_observed s t ev rec tail root stack N Obs Msg (Old ev rec tail C) p r I).
Qed.

Lemma creation_return (start s t:S) child top parent prev tail:
banked_buffer_head start s ->current_chain s child top ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->gas_cell t parent 112=gas_cell s parent 112 ->
creation_links s ->creation_links t.
Proof.
intros (ev & r & fs & root & stack & Ex & N & Spill & _) Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
exact(creation_pop s t child top parent prev tail root stack0 Chain Sub).
Qed.
End Qz2338.

Module Qz2339.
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
Import Qzd4 Qzd2 Qz3 Qz46d Qz1 Qz8c Qz8b1 Qz54 Qz5 Qz173 Qz8f Qzf0.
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
exact(read_cell_word _ _ _ _ (Qz1.increment_eval s _ _ (n2w 160) Kid) Read).
- injection Test as <-;discriminate B.
Qed.

Lemma payment_clean_epilogue {F}(mid ep:state 64 F) child:
code mid=guest_table ->active_child mid child ->gas_cell mid child 160=panSem.Word(n2w 0) ->
evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid.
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
End Qz2339.

Module Qz233a.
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




(* The transaction sender is allocated before the message. An aligned,
   reserved address suffices for queries and reservation transport. *)
Definition reserved_address_key {F}(x:state 64 F)bs tx msg fence first ca:Prop:=
aligned 3 ca /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24.

Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>reserved_address_key z bs tx msg fence first ca).

Lemma reserved_address_key_keep:preserves_reservations x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass (Al & owns & R & Own);split;[exact Al|exists owns;auto].
Qed.

Lemma reserved_address_key_reads:Key x ->read_indexes x bs tx ->
table_resident_key_at x tx 8 20 ca /\table_resident_key_at x bs 72 20 ca.
Proof. intros(Al & R) Ix;exact(address_queries x bs tx msg fence first ca R Al Ix). Qed.

(* Includes the account, storage directory and created-account rows. *)
Lemma reserved_address_key_row spec hp row:
Key x ->List.In spec tx_rows ->record_key_size spec=20 ->
gas_cell x tx(record_offset spec)=panSem.Word(table_address row) ->
heap_ptr_at x hp ->reusable_instance_ready x hp row ->resident_read_key hp row ca.
Proof.
intros(Al & owns & (top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _ & Group & _ & Bounds) & Own)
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
End Qz233a.

Module Qz233b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4f5 Qz2025 Qz3 Qz201c Qzcf7 Qzaa2 Qz17b Qz8b1 Qz477 Qz18 Qz1c6c Qz2ac Qz81 Qz55 Qz60c Qz5 Qz86 Qz173.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz86.global_env F (arithmetic_reader 12)).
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

(* Before installation the only stores touch fee counters in the child.
   This also covers a fee helper that raises after a partial charge. *)
Definition child_fee_frame {F}(x y:state 64 F) child:Prop:=
globals y=globals x /\memaddrs y=memaddrs x /\be y=be x /\
forall a,outside_fee_words child a ->memory y a=memory x a.

Section CaughtFee.
Context {F:Type}(start:state 64 F)(child:word 64).
Let P(x:state 64 F):=child_fee_frame start x child.
Let live(x:state 64 F):=P x /\active_child x child.
Local Lemma Move x y:mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros M E D B (G & T & U & W).
refine(conj(eq_trans(f_equal snd E)G)(conj(eq_trans D T)(conj(eq_trans B U)_))).
intros a H;rewrite(f_equal fst E:memory y=memory x);exact(W a H).
Qed.
Local Lemma lift x y:mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B (Px & Ev);split;[exact(Move x y M H D B Px)|unfold active_child;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=invariant_check (arithmetic_read_only(arithmetic_reader 5)) fee_entry p.
Local Lemma fee_fields p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->launch_flow r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(mapped_invariant_check p x live _ _ p M lift _ _ Check x r z (reached_root _ _) L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(lift s t Ms (arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Test s t res (proj1 Ms) Run) D B Ps).
- intros q f args Fee Here s b ls rt res t At ((G & Dom & Byte & W) & Ev) Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
pose proof(fee_globals f Fee vs b ls rt Look en t res (proj1 Ms) Run)as Eq.
change(globals t=globals s)in Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[|unfold active_child;now rewrite Eq].
refine(conj(eq_trans Eq G)(conj(eq_trans D Dom)(conj(eq_trans B Byte)_))).
intros a Away;refine(eq_trans _ (W a Away)).
exact(run_memory_cell b en a (proj1 Ms)
(separated_fee_writes s _ _ _ _ _ child a (proj1 Ms) Ev Away Fee Enter)
(_,_) (reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 Ms)Enter)res t Run).
Qed.
Local Definition caught(p:prog 64):=forall (s t:state 64 F) err,mapped s ->live s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->P t.
Local Lemma caught_decl k sh e q:caught q ->caught(Dec k sh e q).
Proof.
intros Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Run in E;injection E as -> <-.
eapply(Move u);[exact(mapped_preserved _ _ _ _ Run M)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err M (lift s en M eq_refl eq_refl eq_refl L)Run).
Qed.
Local Lemma caught_seq p q:before_deposit p=true ->caught q ->caught(Seq p q).
Proof.
intros Check Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[res|]u]eqn:Run.
- injection E as -> <-;exact(proj1(fee_fields p Check s _ u M L Run eq_refl)).
- exact(Next u t err(mapped_preserved _ _ _ _ Run M)(fee_fields p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@preserves_call F f ->caught q ->caught(DecCall k sh f args q).
Proof.
intros Read Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:B.
rewrite(proj1 M)in Look;pose proof(Read _ _ _ _ Look (set_locals ls(dec_clock s)) z o (proj1 M) B)as Same.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Bt & _).
assert(Keep:forall u:state 64 F,memory_globals u=memory_globals z ->memaddrs u=memaddrs z ->be u=be z ->live u).
{ intros u H U V;exact(lift s u M (eq_trans H Same)(eq_trans U D)(eq_trans V Bt)L). }
destruct o as[[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool eqn:C in E;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Q in E;injection E as -> <-.
assert(Me:mapped en)by exact(mapped_preserved _ _ _ _ B M).
eapply(Move u);[exact(mapped_preserved _ _ _ _ Q Me)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err Me (Keep en eq_refl eq_refl eq_refl)Q).
- injection E as -> -> <-;apply(proj1(Keep (empty_locals z) eq_refl eq_refl eq_refl)).
Qed.
Local Lemma caught_body:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(arithmetic_reader_sound 5 (strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(creation_install_avoids_evm s t err(proj1 M)E).
Qed.
Theorem caught_fee_frame t err:
mapped start ->active_child start child ->
evaluate(body,start)=(Some(Exception(strlit "EvmErr")err),t) ->child_fee_frame start t child.
Proof.
intros M A R;refine(caught_body start t err M _ R);split;[repeat split;intros;reflexivity|exact A].
Qed.
End CaughtFee.
End Qz233b.

Module Qz233c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4b0 Qz233b Qzd4 Qz3 Qz1 Qz88c Qz201e Qzde Qze50 Qz8b1 Qz2dd Qz18 Qz2ac Qz1e84 Qz81 Qz6e3 Qz55 Qz5 Qz8f.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Theorem normal_install_prefix {F}(s t:state 64 F) child message ret:
mapped s ->active_child s child ->has_word s(strlit "child")child ->has_word s(strlit "msg")message ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s creation_install_tail c /\has_word c(strlit "n")n /\w2n n<=65536 /\
gas_cell s child 128=panSem.Word n /\has_word c(strlit "msg")message /\active_child c child /\
child_fee_frame s c child /\evaluate(creation_install_tail,c)=(Some(panSem.Return ret),last) /\
memory_globals last=memory_globals t.
Proof.
intros M A Kid Msg Run.
destruct(returned_deposit_message s t child ret Kid Run)as(n & x & u & Length & Message & Size & Nx & Cx & Dx & Same & End & Site & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:child_fee_frame s s child)by(repeat split;intros;reflexivity).
pose proof(Qz233b.Move s child s x M Same Dx (Qze50.reached_byte_order _ _ _ _ Site) Ps)as Px.
unfold create_deposit_tail in Tail;cbn [function_body guestFn_create_finish panLang.body] in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & p & ls & rt & val & z & last & Args & Look & _ & Words & At & Fees & ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(arithmetic_read_env (strlit "words_of")eq_refl _ _ _ _ Look (set_locals ls(dec_clock x)) z _ (proj1 Mx) Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D & _ & B & _).
assert(Pa:child_fee_frame s a child)by(exact(Qz233b.Move s child x a Mx Read D B Px)).
assert(Aa:active_child a child)by(unfold active_child;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:has_word a(strlit "n")n)by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest a _ _ (frame_statement_exit q eq_refl) Fees)as(b & Reg & Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest b _ _ (frame_statement_exit q eq_refl) Fees')as(c & Bank & Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(Qz233b.fee_fields s child q eq_refl a None b Ma (conj Pa Aa) Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(Qz233b.fee_fields s child q eq_refl b None c (mapped_preserved _ _ _ _ Reg Ma) Pb Bank I)as Pc end.
assert(Visit:reached body s creation_install_tail c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:has_word c(strlit "n")n).
{ unfold has_word;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj (proj2 Pc)(conj(proj1 Pc)(conj Install End)))))))).
unfold has_word;rewrite McSlot;exact Msg.
Qed.
End Qz233c.

Module Qz233d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz21de Qz21ff Qz1848 Qz1849 Qzd4 Qz3 Qz1 Qz1684 Qz4a Qz1466 Qz1ba Qz1321 Qz18 Qz54 Qzed2 Qze9a Qze98 Qze9f Qze97 Qz5 Qz670 Qz10bf Qzc08 Qzf79 Qz6a5 Qz159 Qzd60 Qz8c5.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Import SourceSemantics.
Local Opaque evaluate guest_table.

(* The two transaction marks are peers of every journal target. *)
Lemma undo_record_word {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall p,record_word s tx msg p ->undo_read_cell s bs tx msg old fresh warm p.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
p [->|(spec & Kind & [->|(h & r & b & len & Ptr & Slot & Tr & Seg & Cell)])].
- right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold contained_word;destruct Kind as[->| ->];cbn[record_offset];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q I))as Ready.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) Ready Same)as Id;subst q.
right;right;right;exists r,b,len;refine(conj I(conj _ (conj Seg Cell))).
right;right;exists(record_offset spec);split;[destruct Kind as[->| ->];cbn;tauto|exact Slot].
Qed.

Theorem beacon_replay_records {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/registered_storage_table prior tab) ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
call_records w fin tx msg.
Proof.
intros(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame M Tr T K Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold gas_cell in Tr;rewrite Mem in Tr.
destruct(replay_target_separation w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv Tr)as(r & Addr & Ready & Apart).
assert(Rs:reusable_instance_ready en hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w en hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T.
assert(Keep:forall a,undo_read_cell w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite <-Mem.
destruct(replay_region w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & R & Low & Sz & End & C).
destruct Run as[Del|(value & V & SetRun)].
- apply(runtime_delete_writes en fin r hp rv Rs(proj1 M)T Del).
intros(c & k & Hit & Cont);pose proof(Apart b len c k R Hit);unfold segment_apart,contained_word in *;lia.
- apply(separated_row_set_word en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(apart_as_segments _ r)Apart b len R)C)))). }
assert(Words:forall a,record_word w tx msg a ->memory fin a=memory w a).
{ intros a A;exact(Keep a (undo_record_word w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a A)). }
destruct Run as[Del|(value & V & SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
assert(P:heap_ptr_at fin hp)by(unfold heap_ptr_at;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(records_from_words w fin tx msg hp hp H P (N.le_refl _) (eq_trans D Dom)(eq_trans B Byt) Words).
- destruct(evaluate_invariants _ _ _ _ SetRun)as(D & _ & B & _).
destruct(setter_layout_globals en fin hp rv M Hen Al Lim SetRun)as(_ & top & P & _ & Span).
exact(records_from_words w fin tx msg hp top H P (proj1 Span) (eq_trans D Dom)(eq_trans B Byt) Words).
Qed.
End Qz233d.

Module Qz233e.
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
Import Qzd65 Qz21de Qz183d Qz1841 Qz1833 Qz1736 Qz182c Qz184a Qz233d Qz182f Qz184b Qz183a Qz1847 Qz1837 Qz8b7 Qzd4 Qz3 Qz2b5 Qz1 Qz1729 Qzd52 Qz5f3 Qzdcb Qz1ba Qz18 Qz54 Qz1576 Qz1550 Qze9a Qzeff Qz11ab Qz11fb Qze9f Qzf0d Qz5 Qz670 Qz64c Qzdde Qz159.
Open Scope N_scope.
Local Opaque guest_table evaluate.


(* A creation snapshot is read from the continuation, not the epilogue.
   The loop invariant below is independent of the source of the snapshot. *)
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem creation_replay(x ep e last:state 64 F):
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame e=state_frame x ->witer journal_guard journal_body e last ->state_frame ep=state_frame last ->
(G ep /\preserves_reservations x ep bs tx msg fence first) /\epilogue_protected x ep /\replay_extension x ep bs tx msg /\call_records x ep tx msg /\group_pass x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Fe W Fl.
enough(End:(G last /\preserves_reservations x last bs tx msg fence first) /\epilogue_protected x last /\replay_extension x last bs tx msg /\call_records x last tx msg /\group_pass x last log).
{ destruct End as((Gt & Pres) & Prot & R & Words & Pass).
exact(conj(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last ep Fl Gt)(preserve_reservations_trans x last ep bs tx msg fence first Pres(preserve_reservations_frame last ep bs tx msg fence first Fl)))(conj(epilogue_trans x last ep Prot(epilogue_frame last ep Fl))
(conj(replay_trans x last ep bs tx msg R(replay_frame last ep bs tx msg Fl))(conj(call_records_trans x last ep tx msg Words(call_records_frame last ep tx msg Fl))(pass_end x last ep log Fl Pass))))). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite Fe;exact M).
destruct(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x e Fe Lx)
as(prior & (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) & Floor).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last /\(G last /\preserves_reservations x last bs tx msg fence first) /\epilogue_protected x last /\replay_extension x last bs tx msg /\call_records x last tx msg /\group_pass x last log)by exact(proj2 Post).
pose proof(epilogue_frame x e Fe)as Pe.
pose proof(replay_frame x e bs tx msg Fe)as Re.
pose proof(preserve_reservations_frame x e bs tx msg fence first Fe)as PeR.
pose proof(call_records_frame x e tx msg Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw & (Gw & Pres) & Pw & Rw & KeepW & PassW).
pose proof(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia) Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & _).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(mapped_preserved _ _ _ _ B Mw)|].
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply beacon_state_frame;[exact FrEn|].
eapply beacon_heap_transfer;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(selected_undo_target head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(pass_end x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW & Keep).
destruct Target as(h & rr & Hh & Addr & Row & Zone & _).
pose proof(proj1(proj1 Gx))as(h0 & os & fs & ws & P0 & _ & Lim0 & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw & Hw & Lhw & _).
assert(Hen:heap_ptr_at en hw).
{ unfold heap_ptr_at;rewrite(f_equal (@globals _ _) FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold heap_ptr_at in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1 & os1 & fs1 & ws1 & P1 & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(h1=h)by(unfold heap_ptr_at in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(journal_group_step w en fin log b len extra tab count h rr key rv GrW Lo Sz
ltac:(pose proof(FitB h0 P0);lia) Low ltac:(lia) Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K
ltac:(destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right];
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]))
as(GrF & Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
refine(call_records_trans x w u tx msg KeepW _).
refine(call_records_trans w fin u tx msg _ (call_records_frame fin u tx msg FrU)).
refine(beacon_replay_records w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
refine(replay_trans x fin u bs tx msg _ (replay_frame fin u bs tx msg FrU)).
apply(replay_trans x w fin bs tx msg Rw);intro R.
refine(beacon_replay_reads w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
refine(epilogue_trans x fin u _ (epilogue_frame fin u FrU)).
apply(epilogue_trans x en fin).
- apply(epilogue_trans x w en Pw).
refine(epilogue_trans w (set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) en _ (epilogue_frame _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low (p & P & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h & rr & Hh & Addr & Row & _).
pose proof(proj1(proj1 Gen))as(h0 & os & fs & ws & P0 & _ & Lim & _).
assert(h=h0)by(unfold heap_ptr_at in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low (p & P & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;auto)(proj1 Men) Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(setter_keeps_frontier low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(runtime_delete_writes en fin rr h rv (proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(row_segments_below en h rr c len Row Seg);unfold contained_word in C;lia.
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
exact(reusable_set_high en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval). }
enough(End:G fin /\preserves_reservations en fin bs tx msg fence first).
{ split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u FrU(proj1 End))|].
apply(preserve_reservations_trans x w u bs tx msg fence first Pres).
apply(preserve_reservations_trans w en u bs tx msg fence first(preserve_reservations_count w en bs tx msg fence first count FrEn)).
exact(preserve_reservations_trans en fin u bs tx msg fence first(proj2 End)(preserve_reservations_frame fin u bs tx msg fence first FrU)). }
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ destruct Target as(h & r0 & Hp & Addr & Row & _ & [(off & Ioff & Slot)|(Reg & Width & High)]).
* destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(beacon_tx_delete head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row)))) T Eval).
exact(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row)))) T Eval).
* exact(beacon_inner_delete head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia) T Eval).
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
pose proof Target as(h & r0 & Hp & Addr & Row & Zone & [TxSlot|(Reg & Width & High)]).
* destruct TxSlot as(off & Ioff & Slot).
destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(beacon_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone))))) T K V Eval).
exact(set_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone))))) T K V Eval).
* exact(beacon_inner_set head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia) T K V Eval).
Qed.
End Restore.
End Qz233e.

Module Qz233f.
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
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition excludes_zero_error {F}(p:prog 64):=forall (s t:state 64 F),code s=guest_table ->
evaluate(p,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 0))),t).
Lemma nz_seq {F} p q:@excludes_zero_error F p ->@excludes_zero_error F q ->@excludes_zero_error F(Seq p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:B;[injection E as -> ->;exact(P _ _ C B)|exact(Q _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E)].
Qed.
Lemma nz_dec {F} k sh e p:@excludes_zero_error F p ->@excludes_zero_error F(Dec k sh e p).
Proof. intros P s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_)) as[r u] eqn:B;injection E as -> _;exact(P (set_var k v s) _ C B). Qed.
Lemma nz_branch {F} g p q:@excludes_zero_error F p ->@excludes_zero_error F q ->@excludes_zero_error F(If g p q).
Proof. intros P Q s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) in E;[exact(P _ _ C E)|exact(Q _ _ C E)]. Qed.
Definition callee_nonzero {F}(name:mlstring):=forall (args:list(panSem.v 64)) p ls rt,
lookup_code guest_table name args=Some(p,(ls,rt)) ->@excludes_zero_error F p.
Lemma nz_bound {F} name k sh args tail:@callee_nonzero F name ->@excludes_zero_error F tail ->
@excludes_zero_error F (DecCall k sh name args tail).
Proof.
intros Fn P s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
destruct(evaluate(tail,_)) as[o u] eqn:R in E;injection E as -> _.
exact(P (set_var k v(set_locals(locals s)z)) _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) R).
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ C B).
Qed.
Lemma nz_plain_call {F} name args dst:@callee_nonzero F name ->@excludes_zero_error F (panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ C B).
Qed.

(* Refuse any dynamic EvmErr payload. Check literal errors by reduction. *)
Fixpoint nonzero_errors (allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>nonzero_errors allow a && nonzero_errors allow b
|Dec _ _ _ q=>nonzero_errors allow q
|panLang.Call (Some(_,None)) f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && nonzero_errors allow q
|Raise _ e=>match e with panLang.Const w=>negb(bool_decide(w=n2w 0))|_=>false end
|_=>nonthrowing_loop_code p end.
Lemma nz_literal {F} tag e:
(match e with panLang.Const w=>negb(bool_decide(w=n2w 0))|_=>false end)=true ->
@excludes_zero_error F (Raise tag e).
Proof.
destruct e;intro B;try discriminate B;intros s t C E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP _ _)in E;try discriminate E;destruct(_ && _)%bool in E;try discriminate E.
injection E as _ Eq _;subst;discriminate B.
Qed.
Lemma nonzero_errors_sound {F} allow: (forall f,allow f=true ->@callee_nonzero F f) ->
forall p,nonzero_errors allow p=true ->@excludes_zero_error F p.
Proof.
intros Env p;induction p;intro B;cbn [nonzero_errors] in B.
all:try solve[intros s t C;exact(nonthrowing_loop_sound (_,s) B _ (ValWord(n2w 0)) t)].
all:try solve[intros s t C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply nz_dec;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply nz_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply nz_branch;auto].
all:try solve[apply nz_literal;exact B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply nz_bound;auto].
destruct o as[[dst [[tag[key h]]|]]|];[discriminate B|apply nz_plain_call;auto|discriminate B].
Qed.
Fixpoint nonzero_callee (fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP guest_table name with
|Some(_, (p,_))=>nonzero_errors(nonzero_callee k)p|None=>false end end.
Lemma nonzero_callee_sound {F} fuel name:nonzero_callee fuel name=true ->@callee_nonzero F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn [nonzero_callee] in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP guest_table name) as[[ps[b sh]]|] eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(nonzero_errors_sound _ (fun f=>IH f) b H).
Qed.

Import Qz201c Qz1e84.
Theorem deposit_error_nonzero {F}(s t:state 64 F) err:
code s=guest_table ->
evaluate(function_body guestFn_create_finish,s)=(Some(Exception(strlit "EvmErr")(ValWord err)),t) ->
err<>n2w 0.
Proof.
intros C Run Eq;subst err.
enough(H:@excludes_zero_error F (function_body guestFn_create_finish))by exact(H s t C Run).
apply nz_dec,nz_dec,nz_seq;[apply(nonzero_errors_sound _ (@nonzero_callee_sound F 4));vm_compute;reflexivity|].
apply nz_seq;[apply(nonzero_errors_sound _ (@nonzero_callee_sound F 4));vm_compute;reflexivity|].
apply nz_bound;[apply(nonzero_callee_sound 4);vm_compute;reflexivity|].
apply nz_seq;[apply(nonzero_errors_sound _ (@nonzero_callee_sound F 4));vm_compute;reflexivity|].
apply nz_seq;[apply(nonzero_errors_sound _ (@nonzero_callee_sound F 4));vm_compute;reflexivity|].
exact(fun x y=>creation_install_avoids_evm x y (ValWord(n2w 0))).
Qed.
End Qz233f.

Module Qz2340.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 ProtectedGlobal Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.
Import Qz3c9 Qz1ae Qz3c4 Qz3c7.
Import Qz613 Qz1e83 Qz499 Qz493 Qz712 Qz1884 Qz48b Qz18d Qz173 Qz17c.
Import extra.
Import Qzc Qz10 Qz4bf Qz7 Qz51 Qz50 Qz68.
Definition deposit_clear:=Seq(clear_cell 120 (Var Global(strlit "evm_empty")))(clear_cell 128 (panLang.Const(n2w 0))).
Definition deposit_refill:=discard "refill_frame_state_gas" [].
Definition deposit_halt:=unary_statement(strlit "frame_halt")(Var Local(strlit "err")).
Example deposit_exception_shape:create_exception_handler=
Seq failed_create_restore (Seq deposit_refill (Seq deposit_halt deposit_clear)).
Proof. reflexivity. Qed.
End Qz2340.

Module Qz2341.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz4f5 Qz48b Qzd4 Qz3 Qz1 Qz2340 Qz3c9 Qz493 Qzd1 Qz4a Qzde Qz51 Qz50 Qz8c Qz8b1 Qz2dd Qz18 Qz3d2 Qz5 Qz86 Qz149 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst guest_table evaluate.



Definition outside_recovery (child a:word 64):=forall i,List.In i [64;72;120;128;160;184;192] ->a<>(child+n2w i)%w.
Lemma recovery_globals {F} p(s t:state 64 F) r:
(p=function_body guestFn_refill_frame_state_gas \/p=function_body guestFn_frame_halt) ->
code s=guest_table ->evaluate(p,s)=(r,t) ->globals t=globals s.
Proof.
intros P C Run;refine(globals_check_sound (arithmetic_reader 12) _ p _ s t r C Run).
- intros g H args q loc ret L u v o Code E;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code E)).
- destruct P as[->| ->];vm_compute;reflexivity.
Qed.
Theorem refill_frame {F}(s t:state 64 F)child:
mapped s ->frame_record child ->active_child s child ->evaluate(deposit_refill,s)=(None,t) ->
globals t=globals s /\forall a,outside_recovery child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(gas_cell en child 64)as[reg]eqn:R;destruct(gas_cell en child 192)as[spill]eqn:S.
pose proof(frame_slot_read en child 64 reg Ev (scalar_frame_access en child 64 M Fr ltac:(lia) eq_refl)R)as G.
pose proof(frame_slot_read en child 192 spill Ev (scalar_frame_access en child 192 M Fr ltac:(lia) eq_refl)S)as D.
split;[exact(recovery_globals _ en z _ (or_introl eq_refl) (proj1 M) Body)|].
intros a Warm;apply(refill_frame_writes en z child reg spill rv Ev G D Body).
intros i [<-|[<-|[<-|[]]]];apply Warm;cbn;tauto.
Qed.

Theorem halt_frame {F}(s t:state 64 F)child err:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->evaluate(deposit_halt,s)=(None,t) ->
globals t=globals s /\gas_cell t child 160=panSem.Word err /\forall a,outside_recovery child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (Var Local(strlit "err")) err _ Fn Err Run)as(rv & z & Body & ->).
set(en:=unary_entry s(strlit "err")err)in *.
destruct(gas_cell en child 64)as[reg]eqn:R;destruct(gas_cell en child 184)as[spent]eqn:S.
pose proof(frame_slot_read en child 64 reg Ev (scalar_frame_access en child 64 M Fr ltac:(lia) eq_refl)R)as G.
pose proof(frame_slot_read en child 184 spent Ev (scalar_frame_access en child 184 M Fr ltac:(lia) eq_refl)S)as D.
split;[exact(recovery_globals _ en z _ (or_intror eq_refl) (proj1 M) Body)|].
split;[exact(proj2(proj2(frame_halt_balance en z child spent reg err rv Ev eq_refl D G Body)))|].
intros a Warm;apply(halt_frame_writes en z child spent reg err rv Ev eq_refl D G Body).
intros i [<-|[<-|[<-|[]]]];apply Warm;cbn;tauto.
Qed.


Definition recovery_suffix:=Seq deposit_refill (Seq deposit_halt deposit_clear).
Theorem recovery_frame {F}(s t:state 64 F) child err empty:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(recovery_suffix,s)=(None,t) ->
globals t=globals s /\gas_cell t child 160=panSem.Word err /\
forall a,outside_recovery child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Empty Run.
destruct(sequence_normal_parts _ _ _ _ Run)as(v & Refill & End).
destruct(sequence_normal_parts _ _ _ _ End)as(w & Halt & Clear).
destruct(refill_frame s v child M Fr Ev Refill)as(Gv & Wv).
assert(Ev':active_child v child)by(unfold active_child;now rewrite Gv).
assert(Errv:has_word v(strlit "err")err).
{ unfold has_word;rewrite(frame_slot_sound _ deposit_refill eq_refl _ _ _ Refill Logic.I);exact Err. }
destruct(halt_frame v w child err (mapped_preserved _ _ _ _ Refill M) Fr Ev' Errv Halt)as(Gw & Flag & Ww).
assert(Ew:active_child w child)by(unfold active_child;now rewrite Gw,Gv).
assert(EmptyW:FLOOKUP(globals w)(strlit "evm_empty")=Some(ValWord empty))by(now rewrite Gw,Gv).
destruct(sequence_normal_parts _ _ _ _ Clear)as(z & A & B).
destruct(store_keeps_bindings _ _ _ _ A)as(_ & G).
destruct(store_keeps_bindings _ _ _ _ B)as(_ & J).
assert(Ez:active_child z child)by(unfold active_child;rewrite G;exact Ew).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ 120 Ew) (EmptyW:eval w (Var Global(strlit "evm_empty"))=_) A)as(_ & _ & X).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ 128 Ez) (eq_refl:eval z (panLang.Const(n2w 0))=_) B)as(_ & _ & Y).
split;[now rewrite J,G,Gw,Gv|split].
- unfold gas_cell;rewrite Y,X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);exact Flag.
- intros a H;rewrite Y,X by(apply H;cbn;tauto);now rewrite Ww,Wv by exact H.
Qed.
End Qz2341.

Module Qz2342.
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
Import Qz21de Qz233e Qz233f Qz233b Qz2341 Qz1736 Qz182c Qz182f Qz184b Qz8b7 Qzd4 Qz3 Qz1 Qz1e83 Qz2340 Qz499 Qz493 Qz167f Qz1729 Qz4a Qzde Qz8b1 Qz2dd Qzd52 Qz1ba Qz18 Qz54 Qz11fb Qz5 Qz159 Qz173 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition recovery_change {F}(x y:state 64 F) child:Prop:=
globals y=globals x /\memaddrs y=memaddrs x /\be y=be x /\
forall a,outside_recovery child a ->memory y a=memory x a.

Lemma recovery_low {F}(x y:state 64 F)child:
frame_record child ->recovery_change x y child ->forall a,w2n a+8<=scratchStart ->memory y a=memory x a.
Proof.
intros(L & Roof & _)(_ & _ & _ & K) a Low;apply K;intros i I Eq.
change(w2n child+280<=2965299200)in Roof;change(scratchStart<=w2n child)in L.
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
Qed.
Lemma caught_before_restore {F}(s en z h:state 64 F)child err:
mapped s ->active_child s child ->state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->
err<>n2w 0 /\recovery_change s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Pre;exact M).
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);rewrite Pre;exact A).
split;[exact(deposit_error_nonzero en z err(proj1 Me)Run)|].
destruct(caught_fee_frame en child z (ValWord err) Me Ae Run)as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals _ _)End)(eq_trans G(f_equal (@globals _ _)Pre)))
(conj(eq_trans(f_equal (@memaddrs _ _)End)(eq_trans D(f_equal (@memaddrs _ _)Pre)))
(conj(eq_trans(f_equal (@be _ _)End)(eq_trans B(f_equal (@be _ _)Pre)))_))).
intros a H;rewrite(f_equal (@memory _ _)End:memory h=memory z),<-(f_equal (@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.

Lemma handler_replay_path {F}(x u:state 64 F):
mapped x ->evaluate(failed_create_restore,x)=(None,u) ->
exists e w,state_frame e=state_frame x /\witer journal_guard journal_body e w /\state_frame u=state_frame w.
Proof.
intros M Body.
destruct(ordinary_call_exit _ _ _ _ _ Body Logic.I)as(vs & b & ls & rt & rv & z & _ & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
destruct(restore_exit _ _ _ B)as(w & W & _ & ->).
exists(set_locals ls(dec_clock x)),w;exact(conj eq_refl(conj W eq_refl)).
Qed.

Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Lemma recovery_state (x y:state 64 F) child:
mapped x ->frame_record child ->recovery_change x y child ->G x ->G y.
Proof.
intros M Fr R Gx;pose proof R as(G0 & D & B & W).
eapply beacon_heap_transfer;[exact M|exact D|exact B|intros;now rewrite G0|now rewrite G0|exact(recovery_low _ _ _ Fr R)|exact Gx].
Qed.
Lemma recovery_live (x y:state 64 F) child:
frame_record child ->recovery_change x y child ->G x ->Live x ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->Live y.
Proof.
intros Fr R Gx Lx Before After;pose proof R as(G0 & D & B & W).
destruct(proj1(proj1 Gx))as(hp & os & fs & ws & H & Al & Cap & _).
refine(floored_live_heap x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)
Lx _ ltac:(now rewrite G0) ltac:(now rewrite G0) ltac:(now rewrite G0) Before After).
constructor;[exact H|unfold heap_ptr_at;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(recovery_low _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.

Theorem caught_deposit_replay(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
gas_cell t child 160<>panSem.Word(n2w 0) /\G t /\recovery_change s h child /\
exists u,mapped h /\mapped u /\G h /\G u /\epilogue_protected h u /\preserves_reservations h u bs tx msg fence first /\
replay_extension h u bs tx msg /\call_records h u tx msg /\recovery_change u t child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
destruct(handler_replay_path h u Mh Restore)as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }
split.
- unfold gas_cell in Flag|-*;rewrite(f_equal (@memory _ _)End:memory t=memory last);rewrite Flag;congruence.
- refine(conj(recovery_state u t child Mu Fr Change Gu)(conj Fee _)).
exists u;exact(conj Mh(conj Mu(conj Gh(conj Gu(conj High(conj Pres(conj Replay(conj Records Change)))))))).
Qed.
End Handler.
End Qz2342.

Module Qz2343.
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
Import Qz21de Qz2342 Qz2341 Qz1848 Qz182f Qz184b Qz2200 Qzd4 Qz4a Qzde Qze99 Qze97 Qz1828 Qz5 Qz670 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Definition recovery_safe {F}(x y:state 64 F) child:Prop:=
(forall a,scratchStart<=w2n a ->outside_recovery child a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k).

Lemma recovery_resources {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:
frame_record child ->recovery_change s t child ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first /\call_records s t tx msg /\replay_extension s t bs tx msg.
Proof.
intros Fr Change Tables;pose proof Change as(G & D & B & _).
pose proof(recovery_low _ _ _ Fr Change)as W.
split;[intros owns R;exact(runtime_tables_heap_frame s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G) W)|].
split;[exact(proj1(low_return_records tx msg s t(tables_room bs pl rows n bo arr tx log builder msg fence first s Tables)D B ltac:(now rewrite G) W))|].
destruct Tables as(hp & old & fresh & warm & L).
pose proof L as(H & _ & Max & O1 & O2 & O3 & O4 & O5 & _ & _ & _ & _ & _ & Group & _).
change(w2n hp<=scratchStart)in Max.
intros Reads;split.
- refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm L
ltac:(unfold heap_ptr_at;now rewrite G) (N.le_refl _) D B Reads _).
intros a A;apply W;destruct A as[C|[C|[C|(r & b & len & I & _ & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End);lia.
- intros i I;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma recovery_sandwich {F}(s h u t:state 64 F) child:
recovery_change s h child ->epilogue_protected h u ->recovery_change u t child ->recovery_safe s t child.
Proof.
intros(G & _ & _ & A)(H & K & _)(J & _ & _ & B);split.
- intros a High Out;rewrite(B a Out),(H a High);exact(A a Out).
- intros k I;rewrite J,(K k I),G;reflexivity.
Qed.
End Qz2343.

Module Qz2344.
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
Import Qz2341 Qz2343 Qzf0c Qzd4 Qz4a Qzde Qz127b Qze6f Qz54 Qz6f5 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




Lemma recovery_away child a:frame_record child ->
(w2n a<w2n child \/w2n child+280<=w2n a) ->outside_recovery child a.
Proof.
intros(_ & End & _) L i I E;apply(f_equal w2n)in E.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset in E by(cbn in I;lia);cbn in I;lia.
Qed.
Lemma recovery_from_frame {F}(s en mid:state 64 F)child:
state_frame en=state_frame s ->recovery_safe en mid child ->recovery_safe s mid child.
Proof.
intros Frame(H & K);split.
- intros a A I;rewrite(H a A I);exact(f_equal(fun z:state 64 F=>memory z a)Frame).
- intros k I;rewrite(K k I);exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Frame).
Qed.

Section Cells.
Context {F:Type}(s t:state 64 F)(child p:word 64).
Hypothesis Safe:recovery_safe s t child.
Hypothesis Fr:frame_record p.
Hypothesis Pos:p=child \/w2n child+280<=w2n p.

Lemma recovery_slot i:List.In i [8;16;24;32;40;168;176;232] ->
memory t(p+n2w i)%w=memory s(p+n2w i)%w.
Proof.
intros I;destruct Fr as(L & H & _).
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(B:i<=232)by(cbn in I;lia).
apply(proj1 Safe);[rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq.
assert(C:j<=192)by(cbn in J;lia).
destruct Pos as[->|P];rewrite !frame_slot_offset in Eq by lia;[cbn in I,J;lia|lia].
Qed.
Lemma recovery_stack:placed_stack s p ->placed_stack t p.
Proof.
intros(base & sp & cap & fp & top & R);exists base,sp,cap,fp,top;unfold gas_cell in *.
rewrite(recovery_slot 8),(recovery_slot 16),(recovery_slot 232) by(cbn;tauto).
rewrite(proj2 Safe(strlit "scratch_ptr"))by(cbn;tauto);rewrite(proj2 Safe(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma recovery_buffer:placed_frame_buffer s p ->placed_frame_buffer t p.
Proof.
unfold placed_frame_buffer,load_table;intros R.
rewrite(recovery_slot 24),(recovery_slot 32),(recovery_slot 40) by(cbn;tauto).
rewrite(proj2 Safe(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma recovery_links msg:
(forall i,i=152 \/i=160 ->gas_cell t msg i=gas_cell s msg i) ->
child_message_links s p msg ->child_message_links t p msg.
Proof.
intros Cells;unfold child_message_links,load_table;unfold gas_cell in Cells.
rewrite(recovery_slot 168),(recovery_slot 176)by(cbn;tauto);rewrite !Cells by auto;exact(fun H=>H).
Qed.
End Cells.
End Qz2344.

Module Qz2345.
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
Import Qz21de Qz2342 Qz233b Qz21ff Qz21c2 Qz1848 Qz2343 Qz2344 Qz182f Qz184b Qz2025 Qzd4 Qz1386 Qz4a Qzde Qz1864 Qz1ebf Qze99 Qze97 Qz5 Qz670 Qz159 Qzddd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Lemma fee_then_install {F}(en c x:state 64 F) child hp top:
frame_record child ->child_fee_frame en c child ->table_heap_frame c x hp top ->
table_heap_frame en x hp top.
Proof.
intros Fr(G & D & B & Fee)[H T Al Span Bs Ts Dom Byte Words].
assert(Low:forall a,w2n a+8<=scratchStart ->memory c a=memory en a).
{ apply(recovery_low en c child Fr);refine(conj G(conj D(conj B _))).
intros a A;apply Fee;intros i I;apply A;cbn in I|-*;tauto. }
constructor.
- unfold heap_ptr_at in H;now rewrite G in H.
- exact T.
- exact Al.
- exact Span.
- now rewrite Bs,G.
- now rewrite Ts,G.
- now rewrite Dom,D.
- now rewrite Byte,B.
- intros a A;rewrite(Words a A);apply Low;change(w2n heap_limit)with scratchStart in Span;lia.
Qed.

Lemma install_resources {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:
table_heap_frame s t hp top ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first /\call_records s t tx msg /\replay_extension s t bs tx msg.
Proof.
intros Frame(h & old & fresh & warm & L).
destruct Frame as[Ptr P Al Span Bs Ts D B W].
pose proof L as(H & _ & Max & O1 & O2 & O3 & O4 & O5 & _ & _ & _ & _ & _ & Group & _).
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
split.
{ intros owns R;exact(reserved_tables_across_fresh_region s t bs tx msg fence first hp top owns owns
(fun _ _ I=>or_introl I) R Ptr P Al Span Bs Ts D B W). }
split.
{ refine(records_from_words s t tx msg hp top Ptr P(proj1 Span)D B _).
intros a I;apply W;exact(record_word_bound s tx msg hp Ptr ltac:(lia) ltac:(lia) a I). }
intros Reads;split.
- refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P (proj1 Span) D B Reads _).
intros a A;apply W;destruct A as[C|[C|[C|(r & b & len & I & _ & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End);lia.
- intros i I;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma install_high {F}(en c x:state 64 F) child top:
child_fee_frame en c child ->globals x=globals c |+ (strlit "heap_ptr",ValWord top) ->
(forall a,scratchStart<=w2n a ->memory x a=memory c a) ->
recovery_safe en x child /\
(forall a,scratchStart<=w2n a ->outside_fee_words child a ->memory x a=memory en a).
Proof.
intros(G & _ & _ & Fee) Gl High.
assert(Keep:forall a,scratchStart<=w2n a ->outside_fee_words child a ->memory x a=memory en a).
{ intros a A I;rewrite(High a A);exact(Fee a I). }
split;[split|exact Keep].
- intros a A I;apply Keep;[exact A|intros i J;apply I;cbn in J|-*;tauto].
- intros k I;rewrite Gl,G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma install_key (en x:state 64 HostMemory.HostMemory) child msg bs tx message key:
frame_record child ->target_location en child msg bs ->gas_cell en child 112=panSem.Word message ->
call_records en x tx msg ->recovery_safe en x child ->gas_cell x message 32=panSem.Word key ->
separated_block_account_key bs key.
Proof.
intros Fr(pm & addr & Ptr & Field & Sep & Loc) Msg (Root & _) (High & _) Cell.
rewrite Msg in Ptr;injection Ptr as <-.
enough(E:gas_cell x message 32=gas_cell en message 32)by(rewrite E,Field in Cell;injection Cell as <-;exact Sep).
destruct Loc as[->|A];[exact Root|].
unfold gas_cell;apply High;[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror A))].
Qed.
End Qz2345.

Module Qz2346.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c5 Qzd4 Qz3 Qzfd Qz1 Qz16a Qz4a Qzde Qz18 Qz1e84 Qz323 Qze1 Qz81 Qz6e3 Qz54 Qz679 Qz5 Qz159 Qzddd Qz8f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.

(* The operand is read after copying the code. A nested message can be
   in scratch, so retain the exact cell at the setter entry. *)
Definition installed_address {F}(s en:state 64 F):=exists msg key,
has_word s(strlit "msg")msg /\has_word en(strlit "addr")key /\
gas_cell en msg 32=Word key.

Theorem install_target {F}(s t:state 64 F)hp n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")n ->w2n n<=65536 ->
evaluate(creation_install_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached creation_install_tail s(function_body guestFn_set_code)en /\
has_word en(strlit "code")hp /\has_word en(strlit "code_len")n /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame s en hp (heap_next hp (n+n2w 8)%w) /\
globals en=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w)) /\
evaluate(function_body guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qz54.state_frame t=Qz54.state_frame fin /\installed_address s en /\
(forall addr,w2n heap_limit<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & AlAt & Al & At & Tail & ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (n+n2w 8)%w val (proj1 M) ltac:(unfold has_word;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity) Al)as(p & Ptr & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Range:w2n hp+w2n n<=w2n heap_limit).
{ specialize(Grow Fit);rewrite frame_slot_offset in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(seq_return_after q _ _ _ _ (frame_statement_exit q eq_refl) Tail)as(u & Copy & Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(seq_return_after q _ _ _ _ (frame_statement_exit q eq_refl) Next)as(v & SetCall & End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(returning_local_call c u None _ _ Copy)as(bd & lc & sc & rv & copied & (vs & A & L & _) & Eval & Frame & Names).
assert(CodeAt:code c=guest_table)by exact(path_code _ _ (proj1 M)_ _ At).
assert(Dst:has_word c(strlit "stored_code")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "n")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as <-|discriminate A].
assert(Fc:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(copied_range st copied hp (w2n n) rv eq_refl ltac:(rewrite n2w_w2n;reflexivity) ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _).
destruct(returning_local_call u v None _ _ SetCall)as(bd & env & sh & value & fin & Ent & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs & A & L & Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u (panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(scalar_load_word u _ _ Read)as(key & ->).
destruct(frame_operand_cell u (strlit "msg") 32 key Read)as(msg & Message & Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as <-.
assert(Fs:FLOOKUP guest_table(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal (@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(memcpy_globals st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/ scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n heap_limit)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp (heap_next hp (n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(return_zero_state _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj Gu (conj Body (conj Last (conj _ _))))))))).
- eapply(table_heap_frame_exit s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+ unfold has_word in Message|-*;rewrite Names in Message;unfold c in Message;cbn [set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+ exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End Qz2346.

Module Qz2347.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6aa Qzd4 Qzef0 Qz4a Qzed2 Qze99 Qzf0d Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qzd60 Qz8c5 Qzeed Qzebc Qz22e7.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem payment_links_from_index {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet /\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs+72 ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Grow After Own BG TG Dom Byte Bound Prefix Write Links b u B U.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
rewrite BG,Bs in B;injection B as <-;rewrite TG,Ts in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
truncate_row t stop r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item((old++fresh)++warm) /\
gas_cell s base(record_offset spec)=Word(table_address item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item I)as(Ready & Apart).
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(widen_truncate_row t hp stop r Grow);apply(truncate_row_segments s t hp r Tr Dom Byte).
intros x len a Seg [Low End];destruct Ready as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide x len Seg)as(Lo & _ & Upper).
assert(Below:low<=w2n x).
{ destruct Prefix as[->|Guard];[lia|].
pose proof(Apart _ _ _ _ Guard Seg)as Away;unfold segment_apart in Away.
change(w2n(n2w 88:word 64))with 88 in Away;lia. }
apply Write;[lia|lia|destruct Own as[O| ->];[|left;lia]].
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);[lia|lia|destruct After as[Late|Early];[left|right];lia]. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists stop,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists stop,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Write;[exact Val| | |]];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);[lia|lia|left;lia].
+ exact(conj(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb) Wb).
Qed.

Theorem payment_links_window {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet /\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Low.
exact(payment_links_from_index s t bs tx msg fence first hp stop owns packet bytes low
Group H T Grow Room Guard B G Dom Byte (N.le_trans _ _ _ Low (N.le_add_r _ _))).
Qed.

Theorem payment_links_interval {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
w2n hp<=w2n stop ->w2n fence<=w2n packet ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Keep.
exact(payment_links_window s t bs tx msg fence first hp stop owns packet bytes 0
Group H T Grow (or_introl Room) Guard B G Dom Byte (N.le_0_l _) (or_introl eq_refl) (fun a _=>Keep a)).
Qed.

Theorem payment_links_packet {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
w2n hp<=w2n stop ->w2n msg+176<=w2n packet ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group H T Grow Room.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Low & _).
exact(payment_links_interval s t bs tx msg fence first hp stop owns packet bytes Group H T Grow ltac:(lia)).
Qed.
End Qz2347.

Module Qz2348.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qz3 Qz1 Qz201c Qz477 Qz18 Qz1e84 Qz201b Qz81 Qz2347 Qz15bf Qz15c3 Qzf0d Qz159 Qzddd Qz1018 Qz22e7 Qz4f.
Open Scope N_scope.

Lemma payment_runtime_frame {F}(s t:state 64 F)bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->table_heap_frame s t h top ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group [H T A S B G Dom Byte Keep].
pose proof Group as(h0 & os & fs & ws & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as ->.
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 Group H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound)).
Qed.

Theorem payment_install_links {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns (watch:word 64->Prop)n r:
let reg:=fun st=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->has_word s(strlit "n")n ->w2n n<=65536 ->
(forall en fin hp ret,reached creation_install_tail s(function_body guestFn_set_code)en ->
has_word en(strlit "code")hp ->has_word en(strlit "code_len")n ->
w2n hp+w2n n<=w2n heap_limit ->heap_ptr_at s hp ->deposit_address s en hp ->reg en ->
evaluate(function_body guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->
caller_table_links en ->reg fin /\caller_table_links fin /\forall a,watch a ->memory fin a=memory en a) ->
evaluate(creation_install_tail,s)=(r,t) ->launch_flow r ->reg s ->caller_table_links s ->
reg t /\caller_table_links t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init Links.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(creation_install_avoids_evm s t err(proj1 M)Run). }
2:{ exfalso;refine(deccall_no_fall _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(placed_code_install s t hp n ret M Ptr Max Narg Small Run)as(en & fin & v & At & Code & Len & Range & Heap & A & I & Exec & Last & Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr
(registered_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec (payment_runtime_frame s en bs tx msg fence first owns _ _ (proj1 Init) Heap Links))as(Rt & L & W).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
split;[exact(caller_table_links_frame fin t Last L)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End Qz2348.

Module Qz2349.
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
Import Qz662 Qz233c Qz2345 Qz2346 Qz2025 Qzd4 Qz3 Qz1 Qz4a Qzde Qze50 Qz8b1 Qz473 Qz18 Qz15b0 Qz2ac Qz673 Qz81 Qz8b8 Qz55 Qz2348 Qz15bf Qze3 Qzf0d Qz670 Qz233a Qz159 Qzddd Qz22e7 Qz4f.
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
unfold Qz670.contained_word;rewrite(query_cell_address key 20 j)by lia.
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
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qze50.reached_byte_order _ _ _ _ Visit);reflexivity.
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
End Qz2349.

Module Qz234a.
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
Import Qz1bcd Qz1011.
Import Qz1010 Qz1bcc Qz101e Qz148 Qzd4 Qz31e Qz5 Qz3 Qz1.
Import Qz2054 Qz1b3d Qz8b1 Qz54 Qz81.
Import extra.
Import Qz182f Qz233a Qz2349.
Import Qz2339.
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
2:{ exfalso;exact(Qz2054.message_no_create e u q args rec kind Cur Tag Other R Here). }
split;[exact Eq|].
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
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
Qz81.entry_call u(strlit "create_finish")args b ls rt ->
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
End Qz234a.

Module Qz234b.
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

Import Qz229a Qz182f Qz184b Qz21f7 Qz1f4d Qzd4 Qz46d Qz464 Qzf2 Qz4a Qzde Qz3d1 Qz8b1 Qz54 Qz2339 Qz234a Qz5 Qz233a Qz4f.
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
evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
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
End Qz234b.

Module Qz234c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz21bc Qz229a Qz2338 Qzd4 Qz1893 Qz188f Qz4a Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qzf46 Qzf Qz1374 Qz234b Qz60b Qz3b9 Qz3ca Qz1375.
Import Qz233a.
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
End Qz234c.

Module Qz234d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b3 Qz1b4 Qzf46 Qzf Qz1da Qz2e5 Qz10 Qz81 Qz54 Qz5 Qzc Qz895.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
(* Every earlier enabled iteration in the same execution already returned
   the live invariant. A later site can use those states without assuming
   preservation for arbitrary starts or subsequent iterations. *)
Inductive live_history {F}(Live:state 64 F->Prop)(s:state 64 F):state 64 F ->Prop:=
| history_entry:live_history Live s (initial_frames s)
| history_next x y:live_history Live s x ->Qzf46.driver_prefix s x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
Live x ->(enters_loop frame_guard y=true ->Live y) ->live_history Live s y.

Theorem history_continuing_invariant {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,Qzf46.driver_prefix s pre /\live_history Live s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
Result y /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qzf46.driver_prefix s u ->live_history Live s u ->reached driver s frame_loop u ->Result u ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact Before|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl)))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter (More On) L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (history_entry Live s) (reaches_frame_loop s));[exact(Rf s (initial_frames s) eq_refl R0)|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.
End Qz234d.

Module Qz234e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz1 Qz1a9 Qz1b3 Qz18 Qz1da Qz2ac Qz15af Qz81 Qz2348 Qz15bf Qz15c3 Qz5 Qz159 Qzddd Qz22e7 Qz1576.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_origin (Live:state 64 F->Prop) (s a:state 64 F) lower:=exists pre,
Qzf46.driver_prefix s pre /\enters_loop frame_guard pre=true /\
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
End Qz234e.

Module Qz234f.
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

Import Qz1b3 Qz1b9 Qz1b0 Qz8c Qz54 Qz81 Qzc Qz1b4 Qz10 Qz22e5 Qz22c2 Qz22c3 Qz22c5 Qz2338 Qz2060 Qz1f4d Qz209b Qz1ba8 Qz1afa.

Import Qz3b9 Qz1b65.
Lemma creation_frame (s t:S):state_frame t=state_frame s ->creation_links s ->creation_links t.
Proof.
intros Frame Keep ev rec tail (A & B & Ch).
pose proof(f_equal (@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
pose proof(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)as Sp.
unfold creation_pairs,gas_cell;rewrite Mem;exact(Keep ev rec tail(conj A(conj B Sp))).
Qed.

Definition creation_dispatch (s t:S):Prop:=
exists pc (op:word 8) u,let en:=frame_call_state(before_selection s)pc in
eval s(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
reached frame_iteration s frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame t=state_frame u /\saved_long en op.

Lemma creation_after_short (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
creation_links s ->~creation_links(dec_clock t) ->
cleanup_step s t k \/creation_dispatch s t.
Proof.
intros M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & _) & (Own & Rt & _) & _) Run W Old Bad.
destruct(classic(cleanup_step s t k))as[Finish|Go];[now left|right].
destruct(frame_iteration_split s t k(proj1 M)Run W)as[Finish|(pc & u & op & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
assert(Block:bank_words en u ev rec ->gas_cell u ev 112=gas_cell s ev 112 ->False).
{ intros (((A & R & _) & _) & Obs) Msg;apply Bad.
apply(creation_frame u (dec_clock t) End).
exact(creation_observed s u ev rec tail root stack Spill Nest A R Obs Msg(Old ev rec tail(conj Ev(conj Cur Spill)))). }
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(reached_iteration_dispatch _ _ _ _ k pc(proj1 M)(reached_root _ _)Run W Go Pc)
(conj Call(conj End _))))).
split.
- destruct(extended_bank_byte(w2n op))eqn:Test;[exfalso|exact(outside_bank op Test)].
destruct Rt as(hp & _ & _ & _ & H & _ & Max & _).
apply(Block(extended_bank_byte_frame en u ev rec hp (w2n op) Test Fetch M Fr Low Gap H Max Live Call)).
exact(proj1(proj2(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op) Test Fetch M Nest H Max
(conj Xs(logFields_refl s ev))Call))).
- enough(Reject:~(early_dispatch_exit en op \/short_stack_at en op))
by(exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E)))).
intro Short;refine(Block _ (proj1(proj2(short_target_words en u ev rec op Short Fetch M Fr Gap (proj1 Xs) Call)))).
destruct Short as[E|(other & Active & Test)].
+ exact(early_bank en u ev rec op E Fetch M Fr Gap Live Call).
+ change(active_child s other)in Active;unfold active_child in Active;rewrite Ev in Active;injection Active as <-.
exact(short_operand_dispatch_bank en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End Qz234f.

Module Qz2350.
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

Import Qz21de Qz234f Qz2338 Qz21c2 Qz182f Qz22e0 Qz22e5 Qz21f8 Qz1f3a Qzd4 Qz1893 Qz1386 Qz4a Qz1376 Qz3d1 Qz8b1 Qz1374 Qze93 Qz54 Qze99 Qz5 Qz670 Qz6a5 Qz159 Qz129d Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition launcher_state bs tx msg fence first (s:S):Prop:=
located_target s msg bs /\remaining_links s tx /\
saved_callers bs tx msg fence first s /\creation_links s.

Lemma launcher_same bs tx msg fence first (s t:S):
state_frame t=state_frame s ->launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros Frame (Loc & Marks & Saved & Links).
refine(conj _(conj (proj2(call_records_frame s t tx msg Frame)Marks)
(conj(saved_frame bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold active_child in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
unfold target_location,gas_cell;rewrite(f_equal (@memory _ _)Frame:memory t=memory s);exact(Loc ev Act).
Qed.

(* Use the post-handler heap pointer. The two linked rows include their
   own segment bounds, so no pre-handler catalog is needed. *)
Lemma launcher_low_marks (s t:S) tx hp:
heap_ptr_at t hp ->w2n tx+72<=w2n hp ->w2n hp<=scratchStart ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
remaining_links s tx ->remaining_links t tx.
Proof.
intros Hp Bound Hi Key Dom Be Words (A & B).
assert(Pass:forall spec,record_offset spec<=56 ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Small (h & r & H & Slot & Tr).
assert(He:heap_ptr_at s hp)by(unfold heap_ptr_at;rewrite <-Key;exact Hp).
pose proof(heap_fold s hp h He H)as Eq;subst h.
exists hp,r;split;[exact Hp|split].
- unfold gas_cell;rewrite Words;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- refine(truncate_row_segments s t hp r Tr Dom Be _).
intros b len a Seg Cell;apply Words.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;lia. }
split;[apply Pass;[cbn;lia|exact A]|apply Pass;[cbn;lia|exact B]].
Qed.

Lemma launcher_local (s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
startup_stack t ev rec ->observed_equal s t ev rec ->
preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
gas_cell t ev 112=gas_cell s ev 112 ->(remaining_links s tx ->remaining_links t tx) ->
launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark (Loc & Marks & Saved & Links).
pose proof St as(A & B & _).
refine(conj _(conj (Mark Marks)(conj
(saved_observed s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved)
(creation_observed s t ev rec tail root stack (proj2(proj2 C)) N A B Obs Slot (Links ev rec tail C))))).
intros e E;unfold active_child in E,A;rewrite A in E;injection E as <-.
destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & K & Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj K Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans (Obs _ _) Field);split;[right;exact High|].
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
intro Eq;rewrite Eq,frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qz2350.

Module Qz2351.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz1cfe Qz21e6 Qz21c1 Qz2226 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz50 Qz2c8 Qz8b1 Qz127b Qz1aff Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz1cc Qz5 Qz173 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Definition record_words (b t:state 64 F) (ptr:word 64):Prop:=
forall i,i<=96 ->gas_cell t ptr i=gas_cell b ptr i.

Lemma record_low i:i<=96 ->w2n(rec+n2w i)%w+8<=w2n ev.
Proof. intros Small;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. Qed.

Lemma record_store (x z:state 64 F) dst val r:
slot_write[72;184]dst val=true ->active_child x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->record_words x z rec.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).

intros j J;unfold gas_cell;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
intro Eq;pose proof(record_low j J)as L;rewrite Eq,Off in L by(cbn in In;lia);lia.
Qed.

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).

Lemma record_step (e y:state 64 F) f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e Inv site f args) ->
Inv e ->evaluate(started_prefix(function_body f0),e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Kind M Writers Ie Run Flow.
assert(Check:checked_extra_effects launch_store(effect_function launch_bnd 5)(started_prefix(function_body f0))=true)
by(destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(checked_extra_effects_sound _ e Inv T0 _(checked_function_invocation _ _ Inv T0 launch_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix & W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:stack_effect f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(saved_writer_cell _ e ev rec (rec+n2w i)%w _ M Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At (conj Sx(W i I)) Enter Body Fl)). }
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
* exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M (or_introl Chg) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T0 x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
* exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M (or_intror Pop) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite <- (W i I);unfold gas_cell.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;pose proof(record_low i I);lia. }
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(setup_mask o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).
+ exact(Writers site f args Wr Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At (Ix & W0) Body Fl;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

End Prefix.
End Qz2351.

Module Qz2352.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz22e0 Qz21f7 Qz21c2 Qz1f47 Qz182f Qzf0c Qzd4 Qz378 Qz1596 Qz1376 Qz1374 Qzde Qz4a Qzf64 Qz6f5 Qz3d1 Qz3b9 Qz1375.
Import Qz22e1 Qz2338 Qz2350 Qz1f3a Qz21f8 Qz2351 Qz2ec Qz1893 Qz188b Qz8b1.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


(* A new child takes scratch below the old continuation. The parent
   changes its output bookkeeping but retains its log and message. *)
Definition upper_switch (s t:S) ev (top:word 64):Prop:=
above_active_frame s t ev /\record_words s t top /\
(forall l,gas_cell s ev 88=panSem.Word l ->
forall i,i=0 \/i=16 ->gas_cell t l i=gas_cell s l i) /\
forall i,List.In i [88;112;168;176] ->gas_cell t ev i=gas_cell s ev i.

Lemma switch_log (s t:S) ev top bs tx msg fence first:
upper_switch s t ev top ->frame_record ev ->full_packet s ev top ->
preserves_reservations s t bs tx msg fence first ->
reserved_log s bs tx msg fence first ev ->reserved_log t bs tx msg fence first ev.
Proof.
intros (_ & _ & Keep & Slots) (_ & Roof & _) (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Pres R.
intros l' a c Slot Ptr Cap Small Low.
rewrite(Slots 88 (or_introl eq_refl)),L in Slot;injection Slot as <-.
rewrite (Keep l L) in Ptr,Cap by auto.
destruct(R l a c L Ptr Cap Small Low)as(Fit & owns & Rt & O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.

Lemma switch_saved (s t:S) ev top tail root stack child next bs tx msg fence first:
current_chain s ev top tail ->current_chain t child next ((ev,top)::tail) ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
upper_switch s t ev top ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
parent_ready t bs tx msg fence first ev next ->target_location t ev msg bs ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros Cs (At & Bt & Ct) N Full (Hi & Keep & _ & Slots) Pres Msg Ready Loc Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(chain_determined t child next _ Ct _ Ch)as Eq;injection Eq as <-.
destruct Edge as[New|Edge];[injection New as <- <-;exact(conj Ready Loc)|].
destruct(nested_frame_geometry _ _ _ N)as(((_ & Top & _) & Space & _) & _).
change scratchEnd with 2965299200 in Top.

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
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)].
* apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
* destruct Pos as[->|Up];[apply Keep;cbn in Off;lia|].
apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.

Theorem switch_launcher (s t:S) ev top tail root stack child next bs tx msg fence first:
current_chain s ev top tail ->current_chain t child next ((ev,top)::tail) ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
child_message_links s ev msg ->full_packet s ev top ->reserved_log s bs tx msg fence first ev ->
upper_switch s t ev top ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(remaining_links s tx ->remaining_links t tx) ->
holds(suspended_output ev next)(memory t) ->target_location t child msg bs ->
(gas_cell t next 16=panSem.Word(n2w 2) ->gas_cell t child 112=gas_cell t next 40) ->
launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros C Ct N Full Links Packet Log Up Pres Msg Mark Out Target Tag (Loc & Marks & Saved & Creation).
pose proof Up as(Hi & Keep & _ & Slots).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Obs:observed_equal s t ev top).
{ intros a ([(i & Small & ->)|High] & _);[apply Keep;lia|exact(Hi a High)]. }
refine(conj _(conj (Mark Marks)(conj
(switch_saved s t ev top tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved)
(creation_push s t ev top tail root stack child next C N Ct Obs (Slots 112 ltac:(cbn;tauto)) Tag Creation)))).
- intros p E;pose proof(proj1 Ct)as A;unfold active_child in E,A;rewrite A in E;injection E as <-;exact Target.
- refine(conj _(conj Out(switch_log s t ev top bs tx msg fence first Up Fr Packet Pres Log))).
unfold child_message_links,load_table in Links |- *;unfold gas_cell in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans (Slots 112 ltac:(cbn;tauto)) Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.
End Qz2352.

Module Qz2353.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf64 Qz2352 Qzd4 Qz4a Qzde Qz1376.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition log_between (s:S) (ev rec:word 64):Prop:=
forall l,gas_cell s ev 88=panSem.Word l ->w2n rec<=w2n l /\w2n l+24<=w2n ev.

Lemma log_between_switch (s t:S) ev rec:
upper_switch s t ev rec ->log_between s ev rec ->log_between t ev rec.
Proof.
intros (_ & _ & _ & Slots) Log l P;rewrite (Slots 88(or_introl eq_refl)) in P;exact(Log l P).
Qed.

Lemma log_between_packet (s:S) ev rec:full_packet s ev rec ->log_between s ev rec.
Proof.
intros (tab & k & n & o & cap & size & stride & _ & _ & (A & B & C & D & E) &
(p & data & count & mx & L & _ & _ & Room & _) & Lower & Above & _) l P.
pose proof(Above l P);rewrite L in P;injection P as <-;lia.
Qed.

(* The child message is below sp. Only output fields of the parent
   can be overwritten above sp during its allocation. *)
Lemma message_upper (s t:S) ev rec (sp:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->w2n sp<=w2n rec ->
log_between s ev rec ->
(forall a,w2n sp<=w2n a ->(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->
memory t a=memory s a) ->
upper_switch s t ev rec.
Proof.
intros (_ & Roof & _) Gap Below Log Keep.
change(w2n ev+280<=2965299200)in Roof.
assert(Low:forall (p:word 64) i,w2n rec<=w2n p ->w2n p+i<w2n ev ->gas_cell t p i=gas_cell s p i).
{ intros p i A B;unfold gas_cell;apply Keep.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off I E;apply(f_equal (@w2n 64))in E.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia. }
repeat split.
- intros a H;apply Keep;[lia|intros off I;apply above_field_disjoint;[exact H|cbn in I;lia]].
- intros i I;apply Low;lia.
- intros l P i I;destruct(Log l P);apply Low;lia.
- intros i I;unfold gas_cell;apply Keep.
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ intros off J Eq;apply(f_equal (@w2n 64))in Eq;cbn in I,J.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2353.

Module Qz2354.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import extra.
Import alist.
Import Qz18d Qz1331 Qze4c.
Theorem clear_at_call_capacity {F}(s t:state 64 F) ev empty:
code s=guest_table ->has_word s(strlit "empty")empty ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(clear_at_call,s)=(None,t) ->
gas_cell t ev 216=Word(n2w 0).
Proof.
intros Code Local Ev Empty E.
destruct(source_work_total statement_steps clear_at_call s) as(k & W).
destruct(discard_returned_grade s t _ _ k E W) as(vs & p & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Local in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct (_ && _)%bool eqn:Valid in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(empty_retdata_capacity_body entry z ev rv) end;try assumption.
unfold has_word;cbn [set_locals locals];vm_compute;reflexivity.
Qed.
End Qz2354.

Module Qz2355.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz1c8 Qz176 Qz178 Qz177 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz1b9 Qz1b4 Qz18 Qzc Qz10 Qz3 Qz8c Qz2c Qzec Qz1 Qz54 Qzfc Qze0.
Open Scope N_scope.

Import Qz1c9 Qz1cd Qzed Qz5 Qz81 Qzdf Qz1cb Qz1cc.
Import Qz1ca Qz1d1 Qzfc Qz80 Qz106 Qzcf Qzc7 Qz11.
Import panLang.
Import panProps.
Import extra.
Import Qza1 Qz8f Qzde Qzf7 Qz1c7.
Local Opaque evaluate source_work guest_table.
Import Qz1d2 Qze3 Qz2c2 Qz2ac Qz6f5 Qz320 Qz3de.
Import Qz2354 Qz86c Qz3e6 Qz55 Qz4d Qz175 Qz67 Qzc Qzde Qzd78 Qz8b1.
Definition after_child_scratch:=match snd depth_parts with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition call_data_exp:=match snd depth_parts with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example capture_child_scratch:snd depth_parts=Dec(strlit "call_data")One call_data_exp(DecCall(strlit "child_mark")One(strlit "scratch_mark")[]after_child_scratch).
Proof. reflexivity. Qed.
End Qz2355.

Module Qz2356.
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
Import Qz2e9 Qzd7f Qzd4 Qz1b3c Qz712 Qz1 Qz1ca Qz19d2 Qzde Qz8c Qze4c Qz2355 Qz42 Qze0 Qz16d Qz81 Qz54 Qz55 Qzf7 Qz5 Qz4d Qz86c Qz1d2 Qz8f Qz30f Qz2354.
Open Scope N_scope.
Lemma cleared_generic_slots {F}(s t:state 64 F) ev empty keys:
(forall key,List.In key keys ->framed key clear_at_call=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u last,reached begin_generic s (snd depth_parts) u /\
evaluate(snd depth_parts,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
same_slots keys s u /\ state_frame t=state_frame last /\ globals u=globals s /\gas_cell u ev 216=panSem.Word(n2w 0) /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in Run;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit clear_at_call eq_refl) Next) as(y & Clear & Body).
assert(Local:has_word x(strlit "empty")empty) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame x y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body) as(v & last & V & Tail & End2).
destruct(Qz16d.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(panSem.Return(ValWord(n2w 1))),last)) in Tail.
rewrite (evaluate_eqn (Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u)) as[[r|] mid] eqn:Guard.
{ injection Tail as -> ->;discriminate(depth_test_returns_zero _ _ _ Guard). }
destruct(success_depth_test _ _ Guard) as(-> & _).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D (seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member) as(Fk & Kmsg & Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(framed_sound key clear_at_call Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G(conj (clear_at_call_capacity x y ev empty Code Local Ev Empty Clear) Foot))].
Qed.

Theorem output_binding_slots {F}(s t:state 64 F) ev empty keys:
prefix_target child_msg_mark keys (snd depth_parts)=Some child_msg_site ->
(forall key,List.In key keys ->framed key clear_at_call=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s child_msg_site v /\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots keys s v /\globals v=globals s /\
gas_cell v ev 216=panSem.Word(n2w 0) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->has_word v(strlit "child_mark")sp) /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(cleared_generic_slots s t ev empty keys Keys C E Empty Run)as(u & z & At & Tail & Slots & Outer & G & Zero & Foot).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ At Tail)as(v & last & Path & Here & Args & Bind).
destruct(before_mark_state _ _ _ _ _ Path) as(w & Prefix & Data).
assert(Cu:code u=guest_table)by(rewrite(reached_code _ _ _ _ At);exact C).
pose proof(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Exit).
rewrite Tail in Back;injection Back as <-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold gas_cell;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp Sp.
rewrite capture_child_scratch in Path.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(arg & _ & Next).
destruct(path_binding_result child_msg_mark _ _ _ (strlit "child_mark") One (strlit "scratch_mark") [] after_child_scratch eq_refl Next)as(pc & ls & rt & val & mid & (vs & A & L & _) & B & Rest).
injection A as <-.
set(st:=set_var(strlit "call_data")arg u)in *.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))
by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))
by(unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(mark_binding_return _ _ _ _ _ _ _ _ _ Fn Hs L B)as(_ & _ & ->).
assert(Test:spine_keeps(strlit "child_mark")child_msg_mark after_child_scratch=true)by(vm_compute;reflexivity).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest Test);apply lk_same.
Qed.
End Qz2356.

Module Qz2357.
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
Import Qz21b6 Qz2356 Qze4d Qze4b Qze49 Qzd4 Qz2c0 Qzf5c Qz1 Qz4a Qze4c Qzf59 Qze0 Qz3b5 Qz67 Qz1d1 Qz3d2 Qzf57 Qze5f Qz81 Qz54 Qzf7 Qz5 Qz86c Qz1c7 Qz175 Qze4a Qz68.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.


Definition saved_keys:=strlit "out_start"::strlit "caller"::strlit "to"::child_argument_keys.
Theorem saved_binding {F}(s t:state 64 F) ev empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s Qze4c.child_msg_site v /\
evaluate(Qze4c.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots saved_keys s v /\globals v=globals s /\
gas_cell v ev 216=panSem.Word(n2w 0) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->has_word v(strlit "child_mark")sp) /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply output_binding_slots;[reflexivity|].
intros key [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate ||reflexivity.
Qed.

Theorem saved_transfer_launch {F}(s t:state 64 F) ev rec tail empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->separated_records ev rec tail ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 152=gas_cell s ev 168 /\gas_cell site m 160=gas_cell s ev 176 /\
gas_cell site ev 216=panSem.Word(n2w 0) /\has_word site(strlit "child_mark")sp /\
same_slots [strlit "out_start";strlit "out_size"] s site /\
gas_cell site ev 32=gas_cell s ev 32 /\
state_frame t=state_frame last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(quiet_generic_arguments s ->quiet_transfer site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(saved_binding s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Zero & Mark & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qze4c.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body) as Shape.
destruct(rv) as[[m]| |];try discriminate Shape.
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body) as Launch.
assert(Cv:code v=guest_table) by(rewrite(reached_code _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(child_entry_arguments(dec_clock v) vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(child_message_inherits_access (set_locals ls(dec_clock v)) endc ev fp sp gas bank (ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia) Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(child_message_globals (set_locals ls(dec_clock v)) endc fp sp (ValWord m) Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).
assert(Old:forall off,off=168 \/off=176 ->gas_cell v ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply Frame;intros i In Eq;apply Qz68.offset_equal in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(constructed_child_message_footprint (set_locals ls(dec_clock v)) endc fp sp gas bank (ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(reached_domain _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A (Old 168 (or_introl eq_refl)))|split;[exact(eq_trans B (Old 176 (or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(gas_cell endc ev 216=panSem.Word(n2w 0));unfold gas_cell;rewrite Far by lia;exact Zero|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Mark;now rewrite <-G|].
split.
{ intros key [<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold saved_keys,child_argument_keys;cbn;auto 10. }
split.
{ change(gas_cell endc ev 32=gas_cell s ev 32);unfold gas_cell;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(generic_child_addresses v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold has_word;rewrite Slots by (unfold saved_keys;cbn;auto);assumption. }
intro Q;change(quiet_transfer endc m);eapply constructed_generic_quiet;[exact Cv|exact(quiet_arguments_at_binding s v Q (fun k I=>Slots k (or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a [LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite frame_slot_offset in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qz2357.

Module Qz2358.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz21b6 Qz2353 Qz2352 Qzd4 Qz2c0 Qz1 Qz188a Qzde Qz1d1 Qz3d2 Qzf57 Qze5f Qz81 Qz54 Qz5 Qz86c Qz63.
Import Qz2357 Qze0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition message_site_mode (quiet:bool) (s t:S) ev rec:Prop:=
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 152=gas_cell s ev 168 /\gas_cell site m 160=gas_cell s ev 176 /\
state_frame t=state_frame last /\upper_switch s site ev rec /\
(forall a,w2n a<scratchStart ->memory site a=memory s a) /\
(if quiet then quiet_transfer site m else True) /\transfer_arguments s site m /\
gas_cell site ev 216=panSem.Word(n2w 0) /\has_word site(strlit "child_mark")sp /\
same_slots [strlit "out_start";strlit "out_size"] s site /\gas_cell site ev 32=gas_cell s ev 32.

Lemma reached_message_site_mode (quiet:bool) (s t:S) ev rec:
code s=guest_table ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->(if quiet then quiet_generic_arguments s else True) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
message_site_mode quiet s t ev rec.
Proof.
intros C (hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Fit & _) Fr Gap
((Ev & _ & (empty & Empty) & _) & (base & cap & top & _ & _ & T & B & _) & _) Log Quiet Run.
rewrite Sp in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr(conj Gap _));intros f I;inversion I).
destruct(saved_transfer_launch s t ev rec [] empty C Ev Empty Ar Geo Run)
as(site & last & m & fp' & sp' & R & Launch & Cm & Valid & Sp' & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
assert(Q:if quiet then quiet_transfer site m else True)by(destruct quiet;[exact(Qt Quiet)|exact Logic.I]).
exists site,last,m,fp,sp.
refine(conj R(conj Launch(conj Cm(conj Valid(conj Sp(conj Fp(conj Low(conj High(conj B
(conj G(conj Addr(conj Stor(conj Outer(conj _ (conj _ (conj Q (conj Args(conj Zero(conj Mark(conj Keys Len)))))))))))))))))))).
- apply(message_upper s site ev rec sp Fr Gap B Log);intros a H Ne;apply Older;auto.
- intros a H;apply Older;left;lia.
Qed.

Definition message_site:=message_site_mode true.
Definition reached_message_site:=reached_message_site_mode true.
End Qz2358.

Module Qz2359.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz223d Qz223f Qz2238 Qz1f39 Qz8b7 Qz3 Qz1 Qz1197 Qzf94 Qz3c9 Qz44f Qz1a9 Qzde Qz8b1 Qz480 Qz23 Qzd52 Qz12bc Qz1aff Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation C:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition setup_lookup_failure (start d:S) op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f0 /\
reached Qz1e.entry_call start(function_body f0)h /\reached frame_dispatch_call d(function_body f0)h /\
state_frame h=state_frame s /\
active_child s ev /\frame_record ev /\w2n rec+104<=w2n ev /\
copy_clear ev rec a /\handler_outside ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of") /\calls_here site f args /\
reached(started_prefix(function_body f0))h site x /\C ev rec a x /\
Qz81.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->
let en:=set_locals ls(dec_clock x) in
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,has_word en(strlit "addr")target /\lookup_key en bs tx target) /\~C ev rec a z.

Lemma reduce_lookup input ctxt s0 k sys d op lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
setup_leaf_failure s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->
setup_lookup_failure start d op.
Proof.
intros D start main Sys Dispatch U P Time Sponge KeyGap After Order Layout
(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Lost).
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
intros -> en Idx (target & Addr & Mode);apply Lost.
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Handler.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
exact(proj1(lookup_setup_context input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode
(setup_read s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live) Idx Run)).
Qed.
End Loss.
End Qz2359.

Module Qz235a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cfd Qz3c9 Qz1aff Qz4a Qzde Qz188a Qz1895 Qzd4.
Import Parameters.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_site (s:S) ev rec i:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
(i=112) ->let a:=(ev+n2w i)%w in
kept_class ev rec a /\handler_outside ev rec a /\operand_untouched ev a /\
w2n rec<=w2n a /\cellP s ev rec a(memory s a).
Proof.
intros(_ & Roof & _) Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia.
Qed.
End Qz235a.

Module Qz235b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2073 Qz3 Qz1 Qz318 Qzde Qz2c8 Qz12fd Qz44a Qz18 Qz872 Qz701 Qz12fe Qzf8a Qz2071 Qz1c63 Qz185 ReachKey Qz1c65 Qz81 Qz1cc Qze3 Qz5 Qzf73 Qz2072 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section PriceReach.
Variables (m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(excluded_entry m ax)(functions guestAst)=true.
(* Carry the setup invariant and the masked key along the actual reach path through nn priced operand bindings. *)
Lemma price_chain {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
forall p cut(s u:state 64 F) q bound,
nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->
price_entry_state s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->has_word s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->
exists z,reached p s cut z /\reached cut z q u /\mapped z /\
price_entry_state z ev rec root bs pl rows n0 bo arr tx log builder msg fence first /\
(scanned_to key nn p bound=true ->has_word z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as <-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(operand_binding_price _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=guest_table)by exact C.
pose proof(excluded_reach m ax closed _ _ _ _ Ce Off More);congruence.
+ lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>
lazymatch goal with E:Qz81.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>
assert(Bind:binding_reaches s(set_var k val(set_locals(locals s)z0))k f args)
by(destruct E as(vs & A & L & _);exists vs,b,ls,rt,val,z0;auto);
pose proof(mapped_preserved _ _ _ _ B M)as Mu;
pose proof(ready_binding s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place (proj1 Ps) Bind)as Pm;
pose proof(operand_binding_lookup_handles s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe (proj1(proj1(proj2(proj2(proj1 Ps))))) Bind (proj2 Ps))as Im;
pose proof(proj1 Ps)as(_ & _ & Stack & _);
pose proof(binding_tracks_to key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;
destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(tracks_to key bound k f)Cut Dn Mu (conj Pm Im) Km More Mark)as(z & Path & Last & Mz & Pz & Kz);
exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];
cbn[scanned_to];rewrite Price;exact Kz
end end.
Qed.
End PriceReach.

Import ListNotations.
Definition bad_price:=Eval vm_compute in grow_bad price_site [] 20.
Definition outside_price f:=negb(member_name bad_price f).
Example closed_price:forallb(excluded_entry price_site outside_price)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example price_scan op:(op=244 \/op=250) ->
donly price_site outside_price 7(started_prefix(function_body(launch_fn op)))=true /\
rrk_check price_site price_descendants (wlf op) wal (masked_operand_name op)(setup_prefix op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem setup_price_reached {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->frame_record ev ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(started_prefix(function_body(launch_fn op)))e goal x ->price_site goal=true ->
J x /\has_word x(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(price_scan op Op)as(Scan & Check).
destruct(price_chain price_site outside_price (masked_operand_name op) closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr (or_introl eq_refl)
_ _ e x goal false(cut_setup op Op)Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
split.
- exact(reached_price_entry op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr (or_introl eq_refl) Pz Kz Rs Mk).
- exact(proj2(rrk_sound price_site price_descendants (wlf op) wal (masked_operand_name op)(setup_prefix op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)price_spine_checked(setup_prefix op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End Qz235b.

Module Qz235c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf97 Qz3 Qz318 Qz2c8 Qz44a Qz4f9 Qzf96 Qz1c63 Qz81 Qz1cc Qze3 Qz5 Qzf73 Qz2072 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Section Route.
Variables (target leaf:prog 64->bool) (allow:funname->bool).
Fixpoint route_to(p:prog 64):option(prog 64):=
if target p then Some p else if leaf p then None else
match p with
|Seq a b=>if excludes_site leaf allow a then route_to b else None
|Dec _ _ _ b=>route_to b
|DecCall _ _ f _ b=>if allow f then route_to b else None
|_=>None end.
Hypothesis closed:forallb(excluded_entry leaf allow)(functions guestAst)=true.
Lemma route_to_sound {F} p node:route_to p=Some node ->forall (s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->leaf goal=true ->
exists x,reached p s node x /\reached node x goal t.
Proof.
induction p;intros Scan st last goal C Reach Mark;cbn[route_to]in Scan;
destruct(target _)eqn:Test in Scan;try solve[injection Scan as <-;exists st;split;[constructor|exact Reach]].
all: repeat match type of Scan with context[if ?b then _ else _]=>destruct b eqn:? in Scan end;try discriminate Scan.
all: destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try congruence;
pose proof(child_code _ _ _ _ C Edge)as Cu;
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) Edge)as Here.
- inversion Edge;subst.
destruct(IHp Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+ match goal with H:excludes_site leaf allow _=true|-_=>pose proof(excluded_reach leaf allow closed _ _ _ _ Cu H Tail);congruence end.
+ destruct(IHp2 Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _,H:allow _=true|-_=>pose proof(excluded_body leaf allow closed _ _ _ _ _ _ C E H)as No end.
pose proof(excluded_reach leaf allow closed _ _ _ _ Cu No Tail);congruence.
+ destruct(IHp Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
Qed.
End Route.

Definition price_leaf(q:prog 64):bool:=
wmark(strlit "code_address")q || match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")
|_=>false end.
Definition price_leaf_bad:=Eval vm_compute in grow_bad price_leaf [] 20.
Definition price_leaf_safe f:=negb(member_name price_leaf_bad f).
Example price_leaf_closed:forallb(excluded_entry price_leaf price_leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition actual_price op:=price_and_warm(masked_operand_name op)(lookup_tail op).
Example price_route op:(op=244 \/op=250) ->
route_to price_site price_leaf price_leaf_safe(started_prefix(function_body(launch_fn op)))=Some(actual_price op).
Proof. intros[->| ->];reflexivity. Qed.
End Qz235c.

Module Qz235d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition below_binding(q:prog 64):bool:=
match q with
|DecCall _ _ f _ b=>price_leaf_safe f &&excludes_site price_leaf price_leaf_safe b
|panLang.Call (Some(_,None)) f _=>price_leaf_safe f
|_=>false end.

Lemma only_binding q (s x:S) site:
below_binding q=true ->mapped s ->reached q s site x ->price_leaf site=true ->
site=q /\x=s.
Proof.
intros Scan M At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(a & u & Edge & Tail)];[auto|].
pose proof(proj1 M)as C;pose proof(child_code _ _ _ _ C Edge)as Cu.
assert(No:excludes_site price_leaf price_leaf_safe a=true).
{ destruct Edge;try discriminate Scan.
- destruct kind as[[d [hand|]]|];try discriminate Scan.
exact(excluded_body _ _ price_leaf_closed _ _ _ _ _ _ C H Scan).
- apply andb_true_iff in Scan as[A B].
exact(excluded_body _ _ price_leaf_closed _ _ _ _ _ _ C H A).
- apply andb_true_iff in Scan;exact(proj2 Scan). }
pose proof(excluded_reach _ _ price_leaf_closed _ _ _ _ Cu No Tail);congruence.
Qed.

Lemma binding_checks op:(op=244 \/op=250) ->
below_binding cost_program=true /\below_binding(lookup_tail op)=true /\
below_binding delegated_warm=true /\excludes_site price_leaf price_leaf_safe delegation_charge=true.
Proof. intros[->| ->];vm_compute;auto. Qed.

Lemma charge_site (s x:S) site:
mapped s ->reached (Seq delegation_charge delegated_warm)s site x ->price_leaf site=true ->
site=delegated_warm /\evaluate(delegation_charge,s)=(None,x).
Proof.
intros M At Mark.
destruct(binding_checks 244(or_introl eq_refl))as(_ & _ & Check & No).
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & u & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ price_leaf_closed _ _ _ _ (proj1 M)No Tail);congruence.
- assert(Mu:mapped u)by(eapply mapped_preserved;[eassumption|exact M]);destruct(only_binding _ _ _ _ Check Mu Tail Mark)as(-> & ->);auto.
Qed.

Section Exclusion.
Context (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Local Abbreviation J:=(fun x:S=>price_entry_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first).

Definition missing_key site (x:S):Prop:=
exists f args p ls rt, calls_here site f args /\Qz81.entry_call x f args p ls rt /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "ext_code_of" ->
let en:=set_locals ls(dec_clock x) in
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,has_word en(strlit "addr")target /\lookup_key en bs tx target).

Lemma lookup_ready (x:S) k sh name tail key:
mapped x ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
has_word x name key ->lookup_key x bs tx key ->
~missing_key (DecCall k sh(strlit "ext_code_of")[Var Local name]tail)x.
Proof.
intros M Handles Word Key (f & args & p & ls & rt & (<- & <-) & (vs & Args & Look & _) & _ & Bad).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
apply(Bad eq_refl).
- match goal with |-lookup_handles ?st _ _ _ _ _ _ _ _ _ _ _ _=>exact(conj(lookup_indexes_data x st _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Handles)eq_refl eq_refl eq_refl)(proj2 Handles)) end.
- exists key;split;[reflexivity|eapply lookup_key_data;[exact Key|reflexivity|reflexivity|reflexivity]].
Qed.

Lemma gate_ready (g x:S) val site:
mapped g ->frame_record ev ->J g ->priced_address g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached delegation_gate g site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros M Fr (Live & _) Priced Dl Project At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold delegation_gate in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g site x)in Tail.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(? & ? & Impossible & _)];[discriminate Mark|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g site x)in Tail.
destruct(charge_site g x site M Tail Mark)as(-> & Run).
destruct(delegation_charge_key g x ev rec ev bs pl rows n bo arr tx log builder msg fence first key M Fr Fr (or_introl eq_refl) Live Rel Run)as(_ & K & Loc).
intros(f & args & p & ls & rt & (<- & <-) & Enter & Bad & _).
apply(Bad eq_refl);exists key;split;[|exact K].
exact(warm_actual_operand x (strlit "code_address") key p ls rt (mapped_preserved _ _ _ _ Run M) ltac:(unfold has_word;rewrite Loc;exact Word) Enter).
Qed.

Lemma after_price_ready tail (g x:S) val site:
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped g ->frame_record ev ->J g ->
priced_address g ev val ->priced_lookup_key g bs tx val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached (Seq delegation_gate tail) g site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros Op M Fr Entry Placed Pr Dl Project At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- exact(gate_ready u x val site M Fr Entry Placed Dl (Project 1) Tail Mark).
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate M)as Mu.
destruct(only_binding _ _ _ _ (proj1 Op) Mu Tail Mark)as(-> & ->).
destruct Entry as(Live & Ix & Handles).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl) Live Ix Pr Placed Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
pose proof(priced_gate_handles g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl) Live Handles Placed Dl (Project 1) Gate)as Hu.
destruct(proj2 Op)as(rest & ->);unfold actual_code_binding.
refine(lookup_ready u _ _ _ _ key Mu (conj Iu Hu) _ Ku).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.

Lemma after_price_binding tail (mid x:S) val site:
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped mid ->frame_record ev ->J mid ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price tail) mid site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros Op M Fr Entry Placed Pr Dl At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
refine(after_price_ready tail g x val site Op M Fr (price_entry_data mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Entry)
(priced_address_data mid g ev val eq_refl Placed)(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl) _ _ Tail Mark).
- exact Dl.
- intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same.
Qed.
End Exclusion.
End Qz235d.

Module Qz235e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3 Qzf6f Qz1 Qzf90 Qz1cc5 Qz44f Qzde Qz12fd Qz23 Qz12bc Qz12e2 Qz12de Qz18 Qzdf7 Qz2ac Qz5d5 Qzf92 Qz81 Qz3ab Qze3 Qz5 Qz1cc4 Qz1e Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import ListNotations.
Theorem pricing_return_state input ctxt s0 k sys en z lower orig val ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys cost_program en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
frame_record ev ->J en ->has_word en(strlit "addr")orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(cost_program,en)=(Some(panSem.Return val),z) ->
J z /\priced_address z ev val /\priced_lookup_key z bs tx val.
Proof.
intros D start main Sys RealPrice U Saved Time Floor Order J Fr (Live & Ix & Handles) Aen High Fit Call.
pose proof(reached_root main sys)as Active.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys RealPrice))as Ms.
set(P:=fun u:state 64 HostMemory.HostMemory=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first).
assert(PriceEntry:forall pc l sh v z,Qz81.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms:code en=guest_table) Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(reached_initialized_ext_setup input ctxt s0 k sys sys (set_locals l(dec_clock en)) y orig v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry]) U Saved Time Floor (lookup_indexes_data en (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Arg0 (or_introl(conj High Fit)) Fr Fr (N.le_refl _) (message_setup_same en (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact Hy|]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,Qz81.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(delegation_price_handles en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(PriceEntry pc l sh v y Entry E))).
pose proof(delegation_from_code en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Pz.
pose proof(delegation_returns_placed_address en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Placed.
destruct(initialized_priced_lookup input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active RealPrice) U Saved Time Floor (lookup_indexes_data en en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Aen High Fit Call)as(Iz & Pr).
exact(conj(conj Pz(conj Iz Hz))(conj Placed Pr)).
Qed.
End Qz235e.

Module Qz235f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2359 Qz235b Qz235c Qz235d Qz235e Qz2238 Qz8b7 Qz3 Qz1 Qz1197 Qzf90 Qz44f Qz1a9 Qz4a Qzde Qz12fd Qz8b1 Qz23 Qz44a Qz133e Qz12de Qz18 Qzdf7 Qz2ac Qz5d5 Qzf92 Qzf96 Qz1c63 Qz31e Qz81 Qz55 Qz1cc Qze3 Qz5 Qz1e Qzf73 Qz173 Qz2072 Qz63 Qz4f.
Import Qzf97 Qzfc Qz12e9.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import ListNotations.

Lemma pricing_ready input ctxt s0 k sys h s x f0 mark name tail site lower ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped h ->frame_record ev ->
let J:=fun u:state 64 HostMemory.HostMemory=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J s ->has_word s name(ev+n2w 240)%w ->
reached(before_mark mark(function_body f0))h(price_and_warm name tail)s ->
reached(price_and_warm name tail)s site x ->price_leaf site=true ->
~missing_key ev bs pl rows n bo arr tx log builder msg fence first site x.
Proof.
intros D start main Sys Handler U P Time Floor Order Op Mh Fr J Js Orig Price At Mark.
pose proof(path_mapped _ _ _ _ Mh Price)as M.
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz81.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Look)as ->;
set(en:=set_locals ls(dec_clock s))in *;
assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look];reflexivity);
assert(Je:J en)by exact(price_entry_data s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Js).
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244(or_introl eq_refl))) (M:mapped en) Tail Mark)as(-> & ->).
exact(lookup_ready ev bs pl rows n bo arr tx log builder msg fence first en (strlit "code")(Comb[One;One])(strlit "addr")cost_validate orig M(proj2 Je) Aen (or_introl Range)).
- assert(Real:reached main sys cost_program en).
{ destruct(reached_cut_call mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local name] Handler Price (conj eq_refl eq_refl))as(a & R & Here).
eapply reached_child;[exact R|];destruct a;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Run end.
destruct(pricing_return_state input ctxt s0 k sys en _ lower orig _ ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Real U P Time Floor Order Fr Je Aen (proj1 Range)(proj2 Range)Run)as(Jz & Placed & Pr).
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end.
match type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
refine(after_price_binding ev rec bs pl rows n bo arr tx log builder msg fence first tail mid x rv site Op (mapped_preserved _ _ _ _ Run M) Fr
(price_entry_data z mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Jz)
(priced_address_data z mid ev rv eq_refl Placed)(priced_lookup_key_data z mid _ _ _ Pr eq_refl eq_refl eq_refl) _ Tail Mark)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem lookup_failure_impossible input ctxt s0 k sys s d op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
~setup_lookup_failure s bs pl rows n bo arr tx log buf address msg fence first lo start d op.
Proof.
intros D start main builder Sys Dispatch U P Time Floor Order Arena
(Ix & (child & r & aa & ak & _ & _ & _ & (E' & _) & Linked) & _)
(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Bad & Lost).
unfold active_child in E',Ev;rewrite Ev in E';injection E' as <-.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Mark:price_leaf site=true).
{ destruct Names as[W| ->].
- rewrite(proj1(Site W));reflexivity.
- unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_route opcode Op)
h x site (proj1 Mh) At Mark)as(mid & Price & Tail).
assert(Entry:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)
(conj(setup_message bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
(proj1 Cell)(ex_intro _ aa(ex_intro _ ak Linked)))Ix)). }
destruct(setup_price_reached opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(pricing_ready input ctxt s0 k sys h mid x (launch_fn opcode) started_mark (masked_operand_name opcode) (lookup_tail opcode) site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys
(reached_trans _ _ _ _ _ _ Dispatch LocalHit) U P Time Floor Order
(conj(proj1(proj2(binding_checks opcode Op)))(ex_intro _ _ (handler_code_binding opcode Op))) Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold Bad))).
Qed.
End Qz235f.

Module Qz2360.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz21bf Qz21ab Qz2238 Qz223c Qz2235 Qz1f39 Qz8b7 Qz3 Qz17c Qz1 Qz1899 Qz12c8 Qz12c7 Qz44f Qzde Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz1cbf Qz1cc4 Qz1e Qz8f2.
Import Qz2223 Qz1f3a Qz129f Qzf64.
Import Qz1300 Qz473 Qz31e Qz173 Qz2351 Qz165e Qzf98 Qz1abc Qz1b1e Qz4a Qz188a Qz1197 Qz1cc Qz127b Qz63 Qzd4 Qz477 Qze89 Qz2243 Qzfc.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma record_scratch (s t:S) ev rec:
executing_stack_state s ev rec ->w2n rec+104<=w2n ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->record_words s t rec.
Proof.
intros St Gap Keep i I;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);pose proof(executing_stack_floor s ev rec St);lia.
Qed.
Lemma record_trans (s x t:S) rec:record_words s x rec ->record_words x t rec ->record_words s t rec.
Proof. intros A B i H;exact(eq_trans(B i H)(A i H)). Qed.

Lemma record_extend (start x z:S) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
record_words x z rec.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).

intros i I;unfold gas_cell;apply Hz.
all: pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
try (intro Eq;apply(f_equal w2n)in Eq);
rewrite ?frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run (target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(executing_stack_floor x ev rec St)as Low.
intros i I;unfold gas_cell.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.
End Qz2360.

Module Qz2361.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2237 Qz1b56 Qz2073 Qz3 Qzf6f Qzf94 Qz318 Qzde Qzfc Qz480 Qz18 Qz872 Qzf8a Qzf8b Qz2071 Qz2ac ReachKey Qz31e Qz81 Qz5 Qzf73 Qz2070.
Import Qz2c8 Qz1 Qz4f Qz223b Qzf90 Qz2243 Qz4a.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Definition cost_call(q:prog 64):bool:=match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")
|_=>false end.
Definition cost_bad:=Eval vm_compute in grow_bad cost_call [] 20.
Definition cost_clear f:=negb(member_name cost_bad f).
Definition unexpected_cost op q:=cost_call q && match q with
|panLang.DecCall _ _ _ [Var Local name] _=>negb(bool_decide(name=masked_operand_name op))
|_=>true end.

Example cost_closed:forallb(excluded_entry cost_call cost_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example funds_cost_scan op:(op=241 \/op=242) ->
donly cost_call cost_clear 8(funds_setup op)=true /\
rrk_check cost_call cost_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)=true /\
forallb(excluded_entry(unexpected_cost op)cost_clear)(functions guestAst)=true /\
excludes_site(unexpected_cost op)cost_clear(funds_setup op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma funds_cost_operand {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "calculate_delegation_cost")args ->
Qz81.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(funds_scan op Op)as(Cut & _ & Scan & _).
destruct(funds_cost_scan op Op)as(Only & Check & Closed & No).
assert(Mk:cost_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(chain_reach cost_call cost_clear(masked_operand_name op)cost_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(rrk_sound cost_call cost_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)cost_closed(funds_rest op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)No At)as E.
unfold unexpected_cost in E;rewrite Mk in E.
assert(Args:args=[Var Local(masked_operand_name op)]).
{ destruct site;try discriminate E;destruct Here as(_ & <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs & Av & Look & _).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.

Lemma cost_lookup_arg (e:state 64 HostMemory.HostMemory) ev bs tx p ls rt:
mapped e ->frame_record ev ->has_word e(strlit "addr")(ev+n2w 240)%w ->
Qz81.entry_call e(strlit "ext_code_of")[Var Local(strlit "addr")]p ls rt ->
lookup_arg bs tx(set_locals ls(dec_clock e)).
Proof.
intros M (Floor & Roof & _) Key (vs & Av & Look & _).
exists(ev+n2w 240)%w;split.
- cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
- left;change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qz2361.

Module Qz2362.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz1c09 Qz21bf Qz223e Qz2238 Qz2235 Qz1c32 Qz8b7 Qz3 Qzf94 Qzf90 Qz3c9 Qz1899 Qz4a Qzde Qzf8d Qz8b1 Qz480 Qzd52 Qz1aff Qz1321 Qz18 Qz1c51 Qz2ac Qz31e Qz81 Qz54 Qz55 Qz1cc Qz5 Qz670 Qz1e Qz12c1 Qz159 Qz173.
Import Qz2361 Qz1 Qzf45 Qz63 Qz1b56 Qzfc Qz2243 Qz223f Qz2224 Qz2223 Qz21bb Qz21c2 Qze99 Qz1302 Qz12fe Qz1300 Qz6f5 Qz12cd.
Import Qz2240.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma paid_fresh ev rec a (x y:S):
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fresh_step x y ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After Step ((Wa & Lx & (((Rt & Cache & Idx) & Handles) & O & L) & Saved) & Bg).
destruct(setup_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y
Fr Gap Clear Before After Step (conj(conj Wa Lx)Bg))as((Wy & Ly) & By).
destruct Step as(hp & stop & Frame & Keys & Hi).
pose proof(runtime_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt Frame)as Ry.
destruct Frame as[H P Al Bounds _ _ D B Keep].
destruct(proj2(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rt Ry H D B
(fun q _=>Keep q)) O L)as(Low & Rest).
refine(conj(conj Wy(conj Ly(conj(conj(conj(conj Ry _) _) Rest) (target_trans s x y ev msg Saved(conj Low _)))))By).
- exact(bounded_message_indexes x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt H P (proj1 Bounds) Cache Idx D B(fun q End _=>Keep q End)).
- pose proof Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Top & End & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Slots:forall j,j+8<=176 ->load_table(memory y)msg j=load_table(memory x)msg j).
{ intros j Off;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
- intros q High;apply Hi;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
Qed.

Lemma paid_data ev rec a (x y:S):
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After E D B ((Wa & Lx & (Ix & Rest) & Saved) & Bg).
destruct(setup_read s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Fr Gap Clear Before After x y E D B (conj(conj Wa Lx)Bg))as((Wy & Ly) & By).
destruct(paid_fields_data x x y tx msg(conj eq_refl Rest) E D B)as(Low & More).
refine(conj(conj Wy(conj Ly(conj(conj(lookup_handles_data x y _ _ _ _ _ _ _ _ _ _ _ _ Ix E D B)More)
(target_trans s x y ev msg Saved(conj Low _)))))By).
intros q _;exact(f_equal(fun m=>m q)(f_equal fst E)).
Qed.
Definition paid_leaf_failure (h:S) f0 ev:Prop:=
exists u a site f args x p ls rt val z,
frame_record ev /\w2n u+104<=w2n ev /\
copy_clear ev u a /\handler_outside ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive") /\calls_here site f args /\
reached(before_mark funds_mark(function_body f0))h site x /\Live ev u a x /\
Qz81.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->~lookup_arg bs tx (set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.

Theorem reduce_paid_price h op ev:
(op=241 \/op=242) ->let f0:=opcode_decl op in
state_frame h=state_frame s ->guest_arenas s ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
mapped h ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
paid_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
paid_leaf_failure h f0 ev.
Proof.
intros Op f0 E Ga Root Mh Before After Safe (rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Cold & Site & Ext & Sender & Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive")by tauto.
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Addr:has_word en(strlit "addr")(ev+n2w 240)%w).
{ exact(funds_cost_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args _ ls rt At Here Enter). }
exfalso;apply Lost.
refine(price_suffix en z val (Live ev rec a) Mx Run
(fun u v=>paid_data ev rec a u v Fr Gap Clear Before After) (fun u I=>proj2(proj2 I))
(fun u v=>paid_fresh ev rec a u v Fr Gap Clear Before After) _).
intros b l ty v y Ent Body.
assert(AtEn:Live ev rec a en)by exact(paid_data ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX).
assert(Call:calls_here cost_program(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
exact(Safe rec a _ _ en b l ty v y Fr Gap Clear Call Path AtEn Ent Body
(cost_lookup_arg en ev bs tx b l ty Mx Fr Addr Ent)).
Qed.
End Loss.
End Qz2362.

Module Qz2363.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2243 Qz235b Qz235c Qz235f Qz235d Qz2238 Qzf97 Qz8b7 Qz3 Qz1197 Qz188a Qz44f Qzde Qz12fd Qz23 Qz12e9 Qzf45 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz1cc Qze3 Qz5 Qz1e Qzf73 Qz2072 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Quiet.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition priced_sites (h:S) f0 ev:Prop:=
forall site x,reached(started_prefix(function_body f0))h site x ->price_leaf site=true ->
~missing_key ev bs pl rows n bo arr tx log builder msg fence first site x.

Lemma quiet_priced_sites input ctxt s0 k sys h f0 ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->guest_arenas s ->frame_record ev ->executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
priced_sites h f0 ev.
Proof.
intros D start main Sys Hit U P Time Floor Order Kind E Arena Fr Live Root Ix site x At Mark.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Sys Hit))as Mh.
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_route opcode Op)
h x site (proj1 Mh) At Mark)as(mid & Price & Tail).
assert(Entry:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)
(conj(setup_message bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
Live Root)Ix)). }
destruct(setup_price_reached opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(pricing_ready input ctxt s0 k sys h mid x (launch_fn opcode) started_mark (masked_operand_name opcode) (lookup_tail opcode) site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys
Hit U P Time Floor Order
(conj(proj1(proj2(binding_checks opcode Op)))(ex_intro _ _ (handler_code_binding opcode Op))) Mh Fr Js Orig Price Tail Mark).
Qed.

(* These two opcodes have no insufficient-funds branch, so the funds
   marker used by paid_lookup leaves their entire handler intact. *)
Lemma quiet_lookup_safe h f0 ev:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
forall u a site args x p ls rt val z,
frame_record ev ->w2n u+104<=w2n ev ->Qz21bf.copy_clear ev u a ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev u a x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev u a z.
Proof.
intros Kind Safe u a site args x p ls rt val z Fr Gap Cl Here At.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ (reached_root _ _) At Here)as(q & R & H).
refine(Safe u a q args x p ls rt val z Fr Gap Cl H _).
destruct Kind as[->| ->];exact R.
Qed.
End Quiet.
End Qz2363.

Module Qz2364.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz222d Qz235a Qz21c2 Qz2243 Qz2362 Qz21bb Qz223a Qz235c Qz223e Qz2363 Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz2226 Qz1f39 Qz2237 Qz8b7 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qzde Qz2c8 Qz127b Qzd52 Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qze89 Qz2ac Qz31e Qz81 Qz54 Qz55 Qz1cc Qz5 Qz1e Qzf73 Qz173 Qz2072 Qz2070 Qz63 Qz68.
Import Qz2351 Qz2360 Qz12fe.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_tables start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz1e.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive) Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit (I0 & Rx) Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(quiet_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(remaining_warm_site opcode h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(setup_masked_argument opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High))].
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(started_prefix(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp).
exact(conj Ly(record_trans s x y rec Rx Kp)).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz(record_trans s x z rec Rx Kp)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz2364.

Module Qz2365.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz1eff Qz1f02 Qz1f01 Qz1f00 Qz12d2 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qz1c5a Qzc14 Qz127b Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qzdf7 Qz1374 Qze6a Qz2ac Qz5d5 Qz81 Qz129a Qz55 Qze3 Qz5 Qz1cf9 Qz1e Qz12c1 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_buffer input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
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
placed_frame_buffer h ev ->placed_frame_buffer t ev.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Buf.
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
as[(_ & _ & Done)|(u1 & l1 & _ & S1 & M1 & B1 & _ & Keep1 & _ & R1 & F1)];[exact(Done Buf)|apply(buffer_data_transfer l1 t ev(f_equal (@memory_globals _)F1))].
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & _ & Keep2 & A2 & _ & R2 & F2);apply(buffer_data_transfer l2 l1 ev(f_equal (@memory_globals _)F2)).
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & _ & Done)|(u3 & l3 & c & S3 & M3 & B3 & _ & Keep3 & Loc3 & R3 & F3)];[exact(Done(Keep2(Keep1 Buf)))|apply(buffer_data_transfer l3 l2 ev(f_equal (@memory_globals _)F3))].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
assert(Buf3:placed_frame_buffer u3 ev)by exact(Keep3(Keep2(Keep1 Buf))).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(proj2(buffered_phrase chg u3 l3 ev rec 2 _ Cc M3 Fr (conj(proj1 LF3)Buf3) E Lf)). }
pose proof(proj2(buffered_phrase chg u3 u4 ev rec 2 _ Cc M3 Fr (conj(proj1 LF3)Buf3) E Logic.I))as Buf4.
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
apply(buffer_data_transfer last l3 ev(f_equal (@memory_globals _)Ft)).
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
assert(BufZ:buffered_stack z ev rec).
{ assert(BufE:placed_frame_buffer en ev)by exact(Keep5 Buf4).
destruct ext.
- destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(_ & Keep & _ & _ & _ & _ & (S & _) & _).
exact(conj S(Keep BufE)).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|apply(buffer_fields_transfer en z ev)].
+ exact(get_account_frame_keys en z _ (proj1 M5) Body _ (or_intror(or_intror(or_intror eq_refl)))).
+ intros i I;unfold gas_cell;unfold buffer_offset in I.
pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
refine(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In) (proj1(proj2(proj1(proj2(proj2 Ben))))) _ Kp Kaddr Spen _ _ U P Body _).
all:try rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
+ exact BufE. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(proj2(buffered_phrase T u6 last ev rec 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr BufZ Tail Lf)).
Qed.
End Qz2365.

Module Qz2366.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2365 Qz1f02 Qz2064 Qz20c2 Qz20ba Qz3 Qz1d05 Qz44f Qz1a9 Qz127b Qz23 Qz1b51 Qzf21 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz1c5c Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.

Theorem account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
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
placed_frame_buffer s ev ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev) /\
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
split.
2:{ exact(account_dispatch_reads input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call). }
refine(simple_packet_dispatch main sys s t root stack ev rec tail l op bs tx msg fence first Byte At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[exact Jy|].
destruct Kind as[->|[->| ->]].
- exact(account_tail_buffer input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Bh).
- exact(account_tail_buffer input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Bh).
- exact(account_tail_buffer input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Bh).
Qed.
End Qz2366.

Module Qz2367.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz21bc Qz1f01 Qz22af Qz3 Qz1 Qz44f Qz4a Qzd52 Qzdf7 Qz1374 Qz5d5 Qze93 Qz81 Qz8b8 Qz5 Qz1e Qz8f2 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Theorem size_read_regions input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
startup_stack z ev rec /\preserves_regions en z bs tx msg fence first.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & _) & _);exact Stack.
- pose proof(reached_return_time _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(ext_code_regions input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys Site U P (N.le_trans _ _ _ Time Ck) Sponge Gap After (proj1(proj1(proj1(proj2 B)))) R Cache Idx Order Key Hi Fit Run).
Qed.
End Qz2367.

Module Qz2368.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz21bc Qz21be Qz2189 Qz1f02 Qz1f0e Qz20ba Qz2367 Qz2187 Qz1c32 Qz3 Qz1d05 Qz44f Qz184e Qz1a9 Qz23 Qzd52 Qz1b51 Qzf21 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz1c51 Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz1c5c Qz1e Qz8f2 Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.

Lemma region_return {F}(s x y:state 64 F)bs tx msg fence first:
dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
preserves_regions s x bs tx msg fence first ->preserves_regions s y bs tx msg fence first.
Proof.
intros[Eq|(_ & D & B & K & _)] W H;[exact(regions_frame s x y _ _ _ _ _ Eq H)|].
refine(regions_compose s x y _ _ _ _ _ H _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp & _ & _ & _ & P & A & Max & _).
refine(owning_heap_frame x y bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold heap_ptr_at;rewrite K by(apply in_or_app;left;cbn;tauto);exact P|exact A|exact(conj(N.le_refl _)Max)|
apply K;apply in_or_app;left;cbn;tauto|apply K;apply in_or_app;left;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.

Theorem account_dispatch_regions input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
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
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(proj1(proj2(placed_rows_dispatch (fun y=>preserves_regions s y bs tx msg fence first)
(fun x y=>region_return s x y bs tx msg fence first) main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split.
2:{ split;[|exact(proj1 Ly)].
assert(Zero:preserves_regions s s bs tx msg fence first)by(intros owns R0;exists owns;auto).
refine(regions_compose s h y _ _ _ _ _ (regions_frame s s h _ _ _ _ _ Eq Zero) _).
destruct Kind as[->|[->| ->]].
- exact(account_tail_regions input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty ltac:(discriminate)).
- exact(account_tail_regions input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty ltac:(discriminate)).
- refine(account_tail_regions input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty _).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Pre.
destruct(size_read_regions input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak'
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After)as(Stz & W).
exact(conj Stz(regions_compose h en z _ _ _ _ _ Pre W)). }
destruct Kind as[->|[->| ->]].
- exact(account_tail_rows input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- exact(account_tail_rows input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- refine(account_tail_rows input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(size_read_rows input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End Qz2368.

Module Qz2369.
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
Import Qz1c5b Qz1280 Qze6b Qz1cfc Qz1cff Qz1d06 Qz1d02 Qz1cfd Qz21e9 Qz20ba Qz1d03 Qz8b7 Qze68 Qz3 Qz1 Qz1c1f Qze05 Qz2ee Qz3c9 Qz1d05 Qz44f Qz1a9 Qz4a Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz1aff Qz477 Qz1b51 Qzf21 Qzf26 Qz18 Qz186f Qzdf7 Qz1374 Qz2c Qze6a Qz12fe Qz2ac Qz5d5 Qz10 Qz81 Qz8b8 Qz129a Qzf19 Qz54 Qz55 Qz165f Qze3 Qz5 Qz1cf9 Qz1c5c Qz1e Qzc Qz8f2 Qze63 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.




Theorem saved_lookup_tail_cell (ext:bool) input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b x val0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->storage_key_order bs tx) ->
reached Qz1e.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
saved_slot ev rec x ->operand_untouched ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_cells _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & _) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (K1 & _) & _ & _ & R1 & F1)].
{ exact(operand_cell_step h t ev rec x val0 Fr Unt Mh (proj1(proj1(proj1(proj2 Done)))) K). }
apply(cellP_data l1 t ev rec x val0 (f_equal (@memory_globals _) F1)).
pose proof(operand_cell_step h u1 ev rec x val0 Fr Unt Mh (proj1(proj1(proj1(proj2 B1)))) K1)as G1.
destruct(bal_mask_step_cells _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & _) & _ & A2 & _ & R2 & F2).
apply(cellP_data l2 l1 ev rec x val0 (f_equal (@memory_globals _) F2)).
pose proof(operand_cell_step u1 u2 ev rec x val0 Fr Unt G1 (proj1(proj1(proj1(proj2 B2)))) K2)as G2.
destruct(bal_access_step_cells _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & _) & _)|(u3 & l3 & c & S3 & M3 & B3 & (K3 & _) & _ & Loc3 & R3 & F3)].
{ exact(operand_cell_step u2 l2 ev rec x val0 Fr Unt G2 (proj1(proj1(proj1(proj2 Done)))) K). }
apply(cellP_data l3 l2 ev rec x val0 (f_equal (@memory_globals _) F3)).
pose proof(operand_cell_step u2 u3 ev rec x val0 Fr Unt G2 (proj1(proj1(proj1(proj2 B3)))) K3)as G3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(saved_slot_phrase chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(saved_slot_phrase chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(bal_warm_above u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(high_cell_step u4 u5 ev rec x val0 Fr Gap Rx G4 (proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n heap_limit)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(bal_warm_cache u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(block_key_address bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0 (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(saved_slot_phrase T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
- destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0 (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(get_account_high_k input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(saved_slot_phrase T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
Qed.
Theorem saved_account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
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
saved_slot ev rec addr ->handler_outside ev rec addr ->operand_untouched ev addr ->w2n rec<=w2n addr ->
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
exact(saved_lookup_tail_cell false input ctxt s0 k _ bal_charge bal_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape (proj1 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct account_charge_checked as(Cc & Ka & Kc).
exact(saved_lookup_tail_cell false input ctxt s0 k _ bal_charge Qz1cfc.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape (proj2 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct (proj2 size_checks) as(Cc & Ka & Kc).
exact(saved_lookup_tail_cell true input ctxt s0 k _ size_charge size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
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
End Qz2369.

Module Qz236a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz22cf Qz2366 Qz21bc Qz2368 Qz1cfd Qz205f Qz22be Qz182f Qz2369 Qz22e0 Qz21e9 Qz22e5 Qz1f39 Qz8b7 Qzf0c Qzd4 Qz3 Qz3c9 Qz188a Qz44f Qzd7b Qz1a9 Qz4a Qzde Qz8b1 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz2c Qz5d5 Qz81 Qz1659 Qze3 Qz5 Qz1e Qz1895 Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Lemma regions_to_reserved (s t:S) bs tx msg fence first:
preserves_regions s t bs tx msg fence first ->preserves_reservations s t bs tx msg fence first.
Proof.
intros Keep owns R;destruct(Keep owns R)as(more & T & Add).
exact(runtime_table_restriction t bs tx msg fence first more owns Add T).
Qed.

(* The live child and suspended callers share the two warm handles. *)
Lemma saved_handles (s t:S) ev msg:
child_message_links s ev msg ->child_message_links t ev msg ->
(forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i) ->
forall i,i=152 \/i=160 ->gas_cell t msg i=gas_cell s msg i.
Proof.
intros(A & B)(C & D)Keep i E.
rewrite !load_cell_word;destruct E as[->| ->];
[rewrite <-C,<-A;rewrite <- !load_cell_word;exact(Keep 168 (or_introl eq_refl))|
rewrite <-D,<-B;rewrite <- !load_cell_word;exact(Keep 176 (or_intror eq_refl))].
Qed.

Lemma saved_handle_site (s:S) ev rec i:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
(i=168 \/i=176) ->let a:=(ev+n2w i)%w in
kept_class ev rec a /\handler_outside ev rec a /\operand_untouched ev a /\
w2n rec<=w2n a /\cellP s ev rec a(memory s a).
Proof.
intros(_ & Roof & _) Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia.
Qed.

Theorem saved_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(op=49 \/op=63 \/op=59) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & _ & _ & _ & _ & _ & _ & Rows) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _ & et & rt & atab & ktab & _ & _ & _ & Stt & _ & _ & Links).
pose proof(proj1(proj1 Xt))as(Et & _);pose proof(proj1 Stt)as Epost.
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt)) Obs _ _ _ Saved).
- apply regions_to_reserved.
exact(account_dispatch_regions input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo items
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
- intros i I;destruct I as[<-|I].
+ exact(proj1(proj2(account_dispatch_records input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call))).
+ refine(saved_handles s t ev msg (proj2(proj2 L)) Links _ i ltac:(cbn in I;lia)).
intros j Choice;destruct(saved_handle_site s ev rec j Fr Gap Live Choice)as(Cls & Hand & Unt & Rx & Cell).
exact(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(saved_account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a
D Kind Root Site U P Time Floor Order N Lo J Ix L Slot Hand Unt ltac:(lia) (saved_slot_apart s ev rec a _ Slot(conj Live eq_refl)) Fetch Call).
Qed.
End Qz236a.

Module Qz236b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21bc Qz2359 Qz235a Qz205f Qz223f Qz235f Qz2234 Qz2238 Qz1f39 Qz21a8 Qz1f4d Qz8b7 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qz1b3 Qzde Qz8b1 Qz480 Qz23 Qz1aac Qzd52 Qz133e Qz477 Qz18 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qz54 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz63 Qz68.
Import Qz2360 Qzf45 Qz2364 Qz2363 Qz2243 Qz2350 Qz236a Qz129f Qz1f3a Qz3d1 Qz188b Qz1376.
Import Qz159 Qz2352 Qz2351 Qz222a Qz2228 Qzf64 Qz189f Qz136c Qz4a Qz31e.
Import Qz182f Qz21c2 Qz1f47 Qz378 Qz1596 Qz188f Qz3ca Qz3b9 Qzf0c Qze93.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma setup_upper (s pre:S) ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
above_active_frame s pre ev ->record_words s pre rec ->
gas_cell pre ev 112=gas_cell s ev 112 ->
upper_switch s pre ev rec.
Proof.
intros Nest X Hp Hi Ok High Keep Slot.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Packet:forall a,owned_packet_cell s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(reject_watch_seed s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_ & Hand & _).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }
pose proof(proj1(proj1(proj2 X)))as(tab & k & n' & ord & cap & size & stride & Tab & _ & _ &
(p & data & count & mx & L & _ & Low & Room & _) & _).
pose proof Fr as(Floor & Roof & _).
change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
refine(conj High(conj Keep(conj _ _))).
- intros q P i I;rewrite L in P;injection P as <-;apply Packet.
+ right;exists p;split;[exact L|exists i;split;[cbn;lia|reflexivity]].
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i [<-|[<-|I]].
+ apply Packet;[left;exists tab;split;[exact Tab|now left]|].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ exact Slot.
+ destruct(saved_handle_site s ev rec i Fr Gap (proj1 X) ltac:(cbn in I;lia))as(K & Hand & Unt & Lev & Cell).
assert(Ne:forall j,j=32 \/j=40 ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j Off Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
exact(proj2(proj2(proj2(proj1 Ok rec _ Fr Gap
(conj K(conj Unt(conj Lev(conj (Ne 32 (or_introl eq_refl))(Ne 40(or_intror eq_refl)))))) Hand Cell)))).
Qed.

Lemma upper_trans (s x t:S) ev rec:
upper_switch s x ev rec ->upper_switch x t ev rec ->upper_switch s t ev rec.
Proof.
intros (H & R & L & S0)(H' & R' & L' & S1).
refine(conj(fun a A=>eq_trans(H' a A)(H a A))(conj (record_trans s x t rec R R')
(conj _ (fun i I=>eq_trans(S1 i I)(S0 i I))))).
intros p P i I.
exact(eq_trans (L' p (eq_trans (S0 88 (or_introl eq_refl)) P) i I) (L p P i I)).
Qed.

(* This interface deliberately mentions only one push. The history of
   older suspended calls is discharged once, here. *)
Definition switch_evidence (pre t:S) bs tx msg fence first:Prop:=
exists ev rec tail child next,
current_chain pre ev rec tail /\current_chain t child next ((ev,rec)::tail) /\
upper_switch pre t ev rec /\preserves_reservations pre t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell pre msg i) /\
remaining_links t tx /\holds(suspended_output ev next)(memory t) /\
target_location t child msg bs /\
(gas_cell t next 16=panSem.Word(n2w 2) ->gas_cell t child 112=gas_cell t next 40).

Lemma setup_switch (s pre t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->child_message_links s ev msg ->full_packet s ev rec ->
reserved_log s bs tx msg fence first ev ->
startup_stack pre ev rec ->upper_switch s pre ev rec ->
preserves_regions s pre bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) ->
launcher_state bs tx msg fence first s ->
switch_evidence pre t bs tx msg fence first ->launcher_state bs tx msg fence first t.
Proof.
intros C N Full Links Packet Log (A & B & _) Up Pres Msg Old
(p & r & fs & child & next & (A' & B' & Ch) & Ct & Up' & Pres' & Msg' & Marks & Out & Target & Tag).
unfold active_child in A;rewrite A in A';injection A' as <-;rewrite B in B';injection B' as <-.
assert(Sp:spill_chain pre ev rec ((ev,rec)::tail)).
{ refine(transport_spill_links s pre ev rec _ _ (proj2(proj2 C)) (proj1(nested_link_cells _ _ _ _ _ N)) _).
intros a ([(i & Small & ->)|Hi] & _).
- apply(proj1(proj2 Up));lia.
- exact(proj1 Up a Hi). }
pose proof(chain_determined _ ev rec _ Sp _ Ch)as Eq;injection Eq as <-.
exact(switch_launcher s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Links Packet Log
(upper_trans s pre t ev rec Up Up')
(preserve_reservations_trans s pre t _ _ _ _ _ (regions_to_reserved _ _ _ _ _ _ _ Pres) Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I)) (fun _=>Marks) Out Target Tag Old).
Qed.
End Qz236b.

Module Qz236c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qzd4 Qzde Qz4a Qz6f5 Qzd7b Qz378 Qz1349 Qze0 Qz5 Qz3.
Open Scope N_scope.

Definition output_fits_call {F}(s:state 64 F) ev:Prop:=
exists off size,has_word s(strlit "out_start")off /\has_word s(strlit "out_size")size /\
(size=n2w 0 \/w2n off+w2n size<=w2n(load_table(memory s)ev 32)).

Lemma output_at_resume {F}(s site ready entry:state 64 F) ev cr sp:
frame_record ev ->w2n sp<=w2n ev ->
gas_cell site ev 216=panSem.Word(n2w 0) ->has_word site(strlit "child_mark")sp ->
same_slots [strlit "out_start";strlit "out_size"] s site ->
gas_cell site ev 32=gas_cell s ev 32 ->
same_slots [strlit "child_mark";strlit "out_start";strlit "out_size"] site ready ->
(forall m,has_word ready(strlit "child_mark")m ->gas_cell entry cr 48=panSem.Word m) ->
(forall m,has_word ready(strlit "out_start")m ->gas_cell entry cr 72=panSem.Word m) ->
(forall m,has_word ready(strlit "out_size")m ->gas_cell entry cr 80=panSem.Word m) ->
(forall a,w2n ev<=w2n a ->memory entry a=memory site a) ->
output_fits_call s ev ->holds(suspended_output ev cr)(memory entry).
Proof.
intros (_ & Roof & _) Le Zero Mark Keys Len Slots Child Off Size High (a & b & A & B & Bound).
change(w2n ev+280<=2965299200)in Roof.
assert(At:gas_cell entry cr 48=panSem.Word sp).
{ apply Child;unfold has_word;rewrite Slots by(cbn;auto);exact Mark. }
assert(O:gas_cell entry cr 72=panSem.Word a).
{ apply Off;unfold has_word;rewrite Slots,Keys by(cbn;auto);exact A. }
assert(Z:gas_cell entry cr 80=panSem.Word b).
{ apply Size;unfold has_word;rewrite Slots,Keys by(cbn;auto);exact B. }
assert(H:forall i,i<=216 ->gas_cell entry ev i=gas_cell site ev i).
{ intros i I;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(eq_trans(H 216 ltac:(lia))Zero)|].
rewrite (load_cell_word entry cr 48)in At;injection At as Eq.
rewrite (load_cell_word entry cr 72)in O;injection O as EqO.
rewrite (load_cell_word entry cr 80)in Z;injection Z as EqZ.
pose proof(eq_trans(H 32 ltac:(lia))Len)as Same.
rewrite !load_cell_word in Same;injection Same as EqL.
rewrite Eq,EqO,EqZ,EqL;auto.
Qed.
End Qz236c.

Module Qz236d.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qza1 Qzf3 Qze75 Qzd4 Qz2c5 Qz3 Qz1 Qz88c Qzde Qz8c Qz7 Qze0 Qz18 MessageFields Qz1d1 Qz3e5 Qze1 Qzf5e Qz81 Qz54 Qz55 Qze86 Qz5 Qz4d Qz1d2 Qz8f Qzf0.
Open Scope N_scope.

Lemma output_launch_exit {F} root(start s t:state 64 F)m ret :
code s=guest_table ->has_word s(strlit "cm")m ->reached root start launch_tail s ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists entry pushed value,reached root start(function_body guestFn_start_child)entry /\
evaluate(function_body guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
state_frame t=state_frame pushed /\state_frame entry=state_frame s /\has_word entry(strlit "cm")m /\has_word entry(strlit "kind")(n2w 1) /\
scalar_locals entry resume_args /\same_slots [strlit "child_mark";strlit "out_start";strlit "out_size"] s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t)) in E.
destruct(call_then_return _ _ _ _ _ _ E) as(vs & p & ls & rt & rv & z & A & L & Body & Exit).
rewrite evaluate_eqn in Exit;cbn [evaluate_body eval]in Exit;injection Exit as _ <-.
assert(Tick:clock s<>0).
{ destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (discard "start_child" launch_args) eq_refl) E) as(mid & Call & _).
intro Z;rewrite evaluate_eqn in Call;cbn [discard evaluate_body] in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:Qz81.entry_call s (strlit "start_child")launch_args p ls rt) by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(start_scalar_inputs s vs p ls rt C L) as Keys.
cbn [launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval] in A.
change(eval s (Var Local(strlit "cm"))) with (FLOOKUP(locals s)(strlit "cm")) in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k) eqn:? in A;[|discriminate A] end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(start_program,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
injection A as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key [<-|[<-|[<-|[]]]];symmetry;assumption.
Qed.

Local Opaque evaluate.
Theorem output_open_caller {F} root(start s t:state 64 F) msg ret:
reached root start(function_body guestFn_start_child)s ->has_word s(strlit "cm")msg ->
has_word s(strlit "kind")(n2w 1) ->scalar_locals s resume_args ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start open_target u /\evaluate(open_target,u)=(Some(panSem.Return ret),last) /\
memory_globals u=memory_globals s /\memory_globals t=memory_globals last /\
has_word u(strlit "cm")msg /\has_word u(strlit "kind")(n2w 1) /\scalar_locals u(strlit "csnap"::resume_args) /\same_slots [strlit "child_mark";strlit "out_start";strlit "out_size"] s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & [= <-] & Body & ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.
assert(Mu:has_word u(strlit "cm")msg /\has_word u(strlit "kind")(n2w 1))
by(unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(child_prelude,u)=(None,u)).
{ rewrite evaluate_eqn;cbn [child_prelude function_body guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(seq_return_after child_prelude _ u last ret (fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) Body)
as(z & First & Guard);rewrite P in First;injection First as <-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(raise_guard_passed g q _ _ _ eq_refl Guard)as Pass end.
destruct(after_raise_guard _ _ _ _ _ _ _ Guard)as(_ & Tail).
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
split.
2:{ intros key [<-|[<-|[<-|[]]]];unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
intros key [<-|In].
+ exists(n2w 0);unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(Scalars key In)as(w & Val);exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn [resume_args List.map List.In]in In;intuition discriminate|exact Val].
Qed.

Theorem output_open_resume {F} root(start s t:state 64 F) m ret:
code start=guest_table ->has_word s(strlit "cm")m ->reached root start Qz1d1.launch_tail s ->
evaluate(Qz1d1.launch_tail,s)=(Some(panSem.Return ret),t) ->
exists en opened frame ready endcall rv,reached root start(function_body guestFn_frame_open)en /\has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 1) /\memory_globals en=memory_globals s /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start after_open ready /\state_frame ready=state_frame opened /\scalar_locals ready(strlit "csnap"::resume_args) /\
evaluate(after_open,ready)=(Some(panSem.Return rv),endcall) /\memory_globals t=memory_globals endcall /\same_slots [strlit "child_mark";strlit "out_start";strlit "out_size"] s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(path_code _ _ C0 _ _ Site)as C;destruct(output_launch_exit root start s t m ret C Cm0 Site Exec)as(st & pushed & rv & Reach & Child & End & EntryFrame & Mc & Kind & Keys & Slots).
destruct(output_open_caller root start st pushed m rv Reach Mc Kind Keys Child)as(caller & endcall & At & Run & Data & Exit & Cm & K & Scalars & Kept).
assert(Cc:code caller=guest_table)by(exact(path_code _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" open_arguments)after_open,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" open_arguments)after_open)caller)in At.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn [discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:Qz81.entry_call caller(strlit "frame_open")open_arguments p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn [open_arguments extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,frame_open_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(memory_globals caller=memory_globals s);exact(eq_trans Data(f_equal (@memory_globals _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans (f_equal (@memory_globals _)End) Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.

Local Opaque evaluate guest_table.

(* resume_record_frame with the saved marks at +48/+56 and the untouched link cells. *)
Theorem resume_output_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok)(s t:state 64 F) rec ret:
R after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,R(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "out_start")m ->gas_cell entry rec 72=panSem.Word m) /\
(forall m,has_word s(strlit "out_size")m ->gas_cell entry rec 80=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume resume_fields)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem resume_output_marks {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "out_start")m ->gas_cell entry rec 72=panSem.Word m) /\
(forall m,has_word s(strlit "out_size")m ->gas_cell entry rec 80=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof. exact(resume_output_marks_R(reached root start)(reached_closed root start fs_ok)s t rec ret). Qed.
End Qz236d.

Module Qz236e.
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
Import Qzdbc Qz17c Qz170f Qzd4 Qz4a Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example opening_registered:
forallb(fun k=>forallb(entry_ok k opening_calls)(functions guestAst) &&
keeps_key k opening_calls (function_body guestFn_frame_open))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma opening_keeps_registered {F}(en opened entry s:state 64 F) frame:
code en=guest_table ->
globals en=globals s |+ (strlit "scratch_ptr",ValWord frame) ->
globals entry=globals opened ->
forall v,evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return v),opened) ->
forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key.
Proof.
intros M E G v Body key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C B].
rewrite G,(run_keeps_key key _ C (function_body guestFn_frame_open,en) M B _ _ Body);cbn[snd];rewrite E.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz236e.

Module Qz236f.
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
Import Qz2358 Qz21b6 Qz2353 Qz2352 Qz236b Qzd4 Qz3 Qz2b5 Qz188a Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz8b1 Qz18a0 Qz4e7 Qzf61 Qz18 Qzdbc Qz2c4 Qze91 Qz2ac Qze5f Qz81 Qz54 Qz55 Qze87 Qz49e Qze43 Qz5 Qz86c Qzf56 Qz63.
Import Qz3d1 Qz1374 Qz3ca Qz188f Qz3b9.
Import Qz236c Qz236d Qz378 Qz1349.
Import Qz236e Qz170f.
Import Qz21b8 Qz1f3f Qz4eb Qz60f Qz17c Qzddd Qze50 Qz159.
Import Qz1b62 Qz172f Qz172e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma upper_spill (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
upper_switch s t ev rec ->spill_chain t ev rec ((ev,rec)::tail).
Proof.
intros (_ & _ & C) N (Hi & Keep & _).
refine(transport_spill_links s t ev rec _ _ C (proj1(nested_link_cells _ _ _ _ _ N)) _).
intros a ([(i & Small & ->)|Above] & _).
- apply Keep;lia.
- exact(Hi a Above).
Qed.

Definition start_mode (quiet:bool) (entry:S) (child cr msg:word 64):Prop:=
if quiet then quiet_transfer entry msg
else nested_transfer_rows entry msg /\scratch_order (w2n cr)(globals entry) /\
fresh_logs_above entry child (cr+n2w 103)%w.

Definition child_entry_mode (quiet:bool) (s t:S) ev rec tail root stack:Prop:=
exists entry final child cr msg out,
reached begin_generic s(function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final /\
active_child entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
gas_cell entry child 112=panSem.Word msg /\start_mode quiet entry child cr msg /\
transfer_arguments s entry msg /\
gas_cell entry msg 152=gas_cell s ev 168 /\gas_cell entry msg 160=gas_cell s ev 176 /\
memory entry cr=panSem.Word ev /\gas_cell entry cr 8=panSem.Word rec /\
gas_cell entry cr 16=panSem.Word(n2w 1) /\
current_chain entry child cr ((ev,rec)::tail) /\
nested_frames root (cr::stack)((child,cr)::(ev,rec)::tail) /\
upper_switch s entry ev rec /\
(output_fits_call s ev ->holds(suspended_output ev cr)(memory entry)) /\
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a).

Theorem child_entry_mode_at (quiet:bool) (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode quiet s t ev rec ->
(if quiet then True else launch_rows s) ->
child_entry_mode quiet s t ev rec tail root stack.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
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
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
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
assert(Q:start_mode quiet entry child cr msg).
{ destruct quiet.
- exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell Qt).
- split.
+ apply NNPP;intro Miss.
refine(missing_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss Rows).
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
assert(Offs:forall j,j=0 \/j=8 \/j=16 ->gas_cell entry cr j=gas_cell opened cr j).
{ intros j J;rewrite(Marks j J);unfold gas_cell;now rewrite(f_equal memory AF:memory ready=memory opened). }
assert(Par:memory entry cr=panSem.Word ev).
{ pose proof(Offs 0 (or_introl eq_refl))as Z;unfold gas_cell in Z;rewrite !(proj1 WORD_ADD_0) in Z;exact(eq_trans Z Parent). }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- rewrite (Fields 152 ltac:(lia)),(Fields 160 ltac:(lia)),(Offs 8 ltac:(auto)),(Offs 16 ltac:(auto)).
assert(Guard:upper_switch s entry ev rec).
{ refine(upper_trans s site entry ev rec Up _).
apply(message_upper site entry ev rec rec Fr0 Gap0 (N.le_refl _) (log_between_switch _ _ _ _ Up Between)).
intros a H _;apply HighCell;lia. }
refine(conj Addr(conj Stor(conj Par(conj OldRec(conj Tag _))))).
split.
+ refine(conj Ev'(conj Cur' _)).
refine(spill_child _ _ _ ev rec (n2w 1) _ _ _ _ (upper_spill s entry ev rec tail root stack Chain Nest Guard)).
* discriminate.
* refine(conj Par(conj _ (conj _ (load_cell_word entry cr 40)))).
-- rewrite Offs by auto;exact OldRec.
-- rewrite Offs by auto;exact Tag.
+ split;[apply allocated_child;assumption ||lia|].
split;[exact Guard|].
split.
* refine(output_at_resume s site ready entry ev cr sp Fr0 ltac:(lia) Zero Mark Keys Len Slots Saved OffArg Sz _).
intros a H;apply HighCell;lia.
* exact(conj Registered OlderEntry).
Qed.

Definition child_entry:=child_entry_mode true.
Theorem child_entry_at (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site s t ev rec ->
child_entry s t ev rec tail root stack.
Proof.
intros C N M A F G S0 L Site.
exact(child_entry_mode_at true s t ev rec tail root stack C N M A F G S0 L Site Logic.I).
Qed.
End Qz236f.

Module Qz2370.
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
Import Qz236f Qz21b6 Qz2353 Qz236c Qz21b2 Qz2352 Qz236b Qzd4 Qz3 Qz2ec Qz188b Qz188f Qz4a Qzde Qz3d1 Qz8b1 Qz23 Qz378 Qz3de Qz1beb Qz18 Qz2ac Qze5f Qz81 Qz54 Qze3 Qz5 Qz1e Qz1c71 Qz18ac Qz3ca Qz86c Qz1349 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Even if a precompile has run and marked the new frame done, the
   suspended frames and the links of the active record are observable. *)
Lemma quiet_start_links input ctxt s0 k (s t:S) child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0)(function_body guestFn_frame_start)s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell s child 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,observed_link child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell s cr i) /\
gas_cell t child 112=gas_cell s child 112.
Proof.
intros D R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D R (or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall a,observed_link child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
refine(startup_protected_cell s t child cr a out M Em Ev Cur Fr Gap _
(quiet_protect input ctxt s0 k D s child cr msg R Ev Cur Fr Lo Gap Ptr Q a (or_intror A)) Run).
split;[|exact(proj2 A)];intros i I.
apply separated_live_slot;[exact(observation_outside child cr a Gap (proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(startup_active_child s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(startup_protected_cell s t child cr (cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply(f_equal (@w2n 64))in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ intros en z r Rp Frame Body Flow.
refine(initialized_quiet_prologue_observed_lh input ctxt s0 k en child msg _ r z D
(reached_trans _ _ _ _ _ _ R Rp) _ Fr _ _ _ _ Body Flow).
* change(active_child(state_frame en)child);now rewrite Frame.
* rewrite frame_slot_offset by lia;lia.
* left;left;left;rewrite frame_slot_offset by lia;lia.
* change(gas_cell(state_frame en)child 112=panSem.Word msg);now rewrite Frame.
* change(quiet_transfer(state_frame en)msg);now rewrite Frame.
- refine(proj2(startup_protected_cell s t child cr (child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ intros en z r Rp Frame Body Flow.
refine(initialized_quiet_prologue_observed_lh input ctxt s0 k en child msg _ r z D
(reached_trans _ _ _ _ _ _ R Rp) _ Fr _ _ _ _ Body Flow).
* change(active_child(state_frame en)child);now rewrite Frame.
* rewrite frame_slot_offset by lia;lia.
* right;exists 112;auto.
* change(gas_cell(state_frame en)child 112=panSem.Word msg);now rewrite Frame.
* change(quiet_transfer(state_frame en)msg);now rewrite Frame. }
refine(proj1(Watch (cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.

Definition active_switch (s t:S) ev rec tail:Prop:=
exists child cr msg,
current_chain t child cr ((ev,rec)::tail) /\
gas_cell t cr 16=panSem.Word(n2w 1) /\
upper_switch s t ev rec /\
gas_cell t child 112=panSem.Word msg /\
transfer_arguments s t msg /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
(output_fits_call s ev ->holds(suspended_output ev cr)(memory t)).

Theorem child_started input ctxt s0 k (s t:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) begin_generic s ->
frame_record ev ->w2n rec+104<=w2n ev ->log_between s ev rec ->
child_entry s t ev rec tail root stack ->active_switch s t ev rec tail.
Proof.
intros D R Fr0 Sep Log (entry & final & child & cr & msg & out & At & Run & End & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & Args & _ & _ & _ & _ & Tag & Chain & Nest & Up & Output & _).
destruct(quiet_start_links input ctxt s0 k entry final child cr msg out D
(reached_trans _ _ _ _ _ _ R At) Ev Cur Fr Lo Gap Ptr Q Run)as(E & C & Keep & Extra & Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,observed_link child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite frame_slot_offset in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(transport_spill_links entry t child cr _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) Same).
- split.
+ refine(eq_trans (Same (cr+n2w 16)%w _) Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt child);lia);lia.
+ split.
* refine(upper_trans s entry t ev rec Up _).
apply(message_upper entry t ev rec rec Fr0 Sep (N.le_refl _) (log_between_switch _ _ _ _ Up Log)).
intros a H _;apply High;lia.
* split;[unfold gas_cell;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _ (Output Fits)).
intros a [(i & I & ->)|(i & I & ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+ apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt child);lia);lia.
+ rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold gas_cell;rewrite !High by(rewrite frame_slot_offset by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End Qz2370.

Module Qz2371.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz101e Qzd4 Qz1 Qzf6a Qz872 Qz1cc Qz5.
Open Scope N_scope.

Definition quiet_recipient {F}(en:state 64 F) ev pm:Prop:=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/gas_cell en pm 32=panSem.Word recipient).

Lemma quiet_actuals {F}(s:state 64 F) op ev pm vs p ls rt:
(op=244 \/op=250) ->has_word s(strlit "msg")pm ->
(op=250 ->has_word s(strlit "to")(ev+n2w 240)%w) ->
extra.OPT_MMAP(eval s)(fst(started_parts(operand_suffix op)))=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(p,(ls,rt)) ->
quiet_recipient (set_locals ls(dec_clock s)) ev pm.
Proof.
intros Op PM To Eval L.
assert(Fourth:List.nth_error (fst(started_parts(operand_suffix op))) 4=Some
(if op=?244 then panLang.Load One (increment(strlit "msg")(n2w 32)) else Var Local(strlit "to")))
by(destruct Op as[->| ->];reflexivity).
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(Qz101e.mmap_nth _ _ _ _ _ Eval Fourth)as(rv & [= <-] & Value).
destruct Op as[->| ->].
- right;change(eval s(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord recipient))in Value.
cbn [eval] in Value;rewrite(increment_eval _ _ _ _ PM)in Value.
cbn[ValWord mem_load mem_load_f]in Value.
destruct(classical_dec _)in Value;destruct(is_wf_shape _ _)in Value;try discriminate Value.
injection Value as H;exact H.
- left;specialize(To eq_refl);change(has_word s(strlit "to")recipient)in Value.
unfold has_word in *;rewrite To in Value;now injection Value.
Qed.
End Qz2371.

Module Qz2372.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2371 Qz21b6 Qzd4 Qzde Qz4a Qz1ebf Qz4f.
Open Scope N_scope.

(* DELEGATECALL inherits the address of the previous message.
   STATICCALL uses the masked address inside the parent's scratch frame. *)
Lemma recipient_key {F}(en t:state 64 F) ev pm addr (child cm rec:word 64) bs:
frame_record ev ->w2n rec+104<=w2n ev ->gas_cell en pm 32=panSem.Word addr ->
separated_block_account_key bs addr ->quiet_recipient en ev pm ->
transfer_arguments en t cm ->w2n child+280<=w2n cm ->w2n cm+176<=w2n rec ->
exists to,gas_cell t cm 32=panSem.Word to /\separated_block_account_key bs to /\
w2n child+280<=w2n(cm+n2w 32)%w.
Proof.
intros (Floor & Roof & _) Gap Cell Key (sender & recipient & From & To & Place) Args Above Size.
change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Floor.
exists recipient;split;[exact(proj2(Args sender recipient From To))|split].
- destruct Place as[->|Field].
+ right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with 2952790016;change scratchStart with 2952790016 in Floor.
change(dimword 64)with 18446744073709551616;lia.
+ rewrite Cell in Field;injection Field as <-;exact Key.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2372.

Module Qz2373.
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
Import Qzf64 Qz2370 Qz236f Qz2350 Qz236c Qz21c2 Qz2371 Qz2372 Qz2351 Qz182f Qz2352 Qz236b Qz1f3a Qzd4 Qzf69 Qz4a Qzde Qz3d1 Qz18 Qz2ac Qz55 Qz170f Qz1828 Qz5 Qzf68 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition switch_heap (pre t:S) bs tx msg fence first:Prop:=
preserves_reservations pre t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell pre msg i) /\
remaining_links t tx.

(* The new frame has a call tag. A creation continuation therefore
   contributes no extra link at the top of the chain. *)
Lemma quiet_switch_evidence (pre en t:S) ev rec tail pm bs tx msg fence first:
memory_globals pre=memory_globals en ->current_chain pre ev rec tail ->
frame_record ev ->w2n rec+104<=w2n ev ->target_location en ev msg bs ->
gas_cell en ev 112=panSem.Word pm ->quiet_recipient en ev pm ->
active_switch en t ev rec tail ->output_fits_call en ev ->
switch_heap pre t bs tx msg fence first ->switch_evidence pre t bs tx msg fence first.
Proof.
intros Data Chain Fr Gap (p & addr & Ptr & Field & Key & _) Pm Quiet
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits (Pres & Msg & Marks).
rewrite Pm in Ptr;injection Ptr as <-.
destruct(recipient_key en t ev pm addr child cm rec bs Fr Gap Field Key Quiet Args Low High)
as(to & Dest & Safe & Place).
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj (Out Fits)(conj _ _)))))))).
- unfold upper_switch,above_active_frame,record_words,gas_cell.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,to;exact(conj Slot(conj Dest(conj Safe(or_intror Place)))).
- rewrite Tag;discriminate.
Qed.

(* When startup continues into the child interpreter its heap is still
   exactly the heap at frame_start. A loss therefore requires a done frame. *)
Lemma quiet_child_done (pre en t:S) ev rec tail root stack bs tx msg fence first hp:
mapped en ->memory_globals pre=memory_globals en ->
memaddrs t=memaddrs pre ->be t=be pre ->
heap_ptr_at pre hp ->w2n tx+72<=w2n hp ->w2n msg+176<=w2n hp ->w2n hp<=scratchStart ->
remaining_links pre tx ->child_entry en t ev rec tail root stack ->
~switch_heap pre t bs tx msg fence first ->done_word t.
Proof.
intros M E Dom Byte Hp Tx Msg Hi Marks
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
Above & Size & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low) Bad.
destruct(quiet_start_control entry final child cm out (path_mapped _ _ _ _ M At)
Ev Ptr Q Run)as[Done|Data];[exact(done_word_frame final t End Done)|].
exfalso;apply Bad.
pose proof(eq_trans End Data)as Back.
assert(K:forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;rewrite(f_equal snd Back:globals t=globals entry),(f_equal snd E:globals pre=globals en);exact(Keys k I). }
assert(H:forall a,w2n a+8<=scratchStart ->memory t a=memory pre a).
{ intros a A;rewrite(f_equal fst Back:memory t=memory entry),(f_equal fst E:memory pre=memory en);apply Low;lia. }
split;[intros owns Rt;exact(runtime_tables_heap_frame pre t _ _ _ _ _ _ Rt Dom Byte K H)|split].
- intros i I;apply H;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals pre)(strlit "heap_ptr"))by(apply K;now left).
exact(launcher_low_marks pre t tx hp (eq_trans Key Hp) Tx Hi Key Dom Byte H Marks).
Qed.
End Qz2373.

Module Qz2374.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2227 Qz1cfe Qz2351 Qz21e6 Qz2241 Qz2240 Qz21c1 Qz2226 Qz1b56 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz173 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).

Theorem checked_record_boundary (e y:state 64 F) stmt bnd extra special r:
checked_extra_effects special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
Inv e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(checked_extra_effects_sound _ e Inv T0 _(checked_function_invocation _ _ Inv T0 bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix & W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:stack_effect f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(saved_writer_cell _ e ev rec (rec+n2w i)%w _ M Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At (conj Sx(W i I)) Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
* exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M (or_introl Chg) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T0 x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
* exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M (or_intror Pop) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite <- (W i I);unfold gas_cell.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;pose proof(record_low ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(setup_mask o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).
+ exact(Writers site f args Boundary (or_introl Wr) Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(launch_store q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix & W0);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem checked_record_special (e y:state 64 F) stmt bnd extra special r:
checked_extra_effects special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
Inv e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Check Class M Writers.
exact(checked_record_boundary e y stmt bnd extra special r Check Class M
(fun site f args _=>Writers site f args)).
Qed.

Theorem paid_record_watch (e y:state 64 F) f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
preserves_invocation(before_mark funds_mark(function_body f0))e Inv site f args) ->
Inv e ->evaluate(before_mark funds_mark(function_body f0),e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(checked_record_special e y _ no_getter extra sender_special r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold no_getter in B;apply andb_true_iff in B as[B Ne].
unfold call_bnd,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext] Here.
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At (Ix & W) En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1c19.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite <-(W i I);unfold gas_cell;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qz2374.

Module Qz2375.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2227 Qz1cfe Qz2351 Qz21e6 Qz2241 Qz2240 Qz21c1 Qz2226 Qz1b56 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz173 Qz63.
Import Qz2374 Qz1c1d Qz1c1e Qz1c22.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).


Definition create_extras (second:bool) f :=
if second then create2_wr f else create_wr f ||bool_decide(f=strlit "get_account").
Definition creation_writers (second:bool) f :=bool_decide(f=strlit "extend_memory") ||create_extras second f.
Definition creation_prefix (second:bool):=
before_mark create_mark(function_body(if second then guestFn_op_create2 else guestFn_op_create)).
Definition creation_boundary second f :=
(launch_bnd f &&negb(member_name setup_writers f)) ||create_rd f ||creation_writers second f.






End Prefix.
End Qz2375.

Module Qz2376.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21bf Qz21c0 Qz222a Qz2230 Qz2e9 Qz1b56 Qzd7f Qz3 Qz1 Qz1a9 Qzfc Qz480 Qz1c1b Qz1bec Qz1c1a Qz1bed Qze0 Qz18 Qz2c Qz10 Qz81 Qz54 Qz55 Qz165f Qz5 Qzc Qz1b4c.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import Qz1c1d Qz1c22 Qz1c20 Qz1c1f Qz1b4b Qz2ac Qz173 Qze50 Qz2375.
Definition creation_args second := if second:bool then create2_args else create_args.
Definition creation_binding second :=
DecCall(strlit "started")One(strlit "generic_create")(creation_args second)Qz1b4b.after_started.
Definition creation_body second :=
function_body(if second:bool then guestFn_op_create2 else guestFn_op_create).

Definition creation_outcome (u en mid t:S) r :=
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\
evaluate(gc_body,en)=(r,mid) /\state_frame t=state_frame mid) \/
(exists v w,evaluate(gc_body,en)=(Some(panSem.Return v),mid) /\
evaluate(Qz1b4b.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,w) /\
state_frame t=state_frame w).

Definition creation_trace (h t:S) second (r:option(result 64)):Prop:=
(exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\memory_globals pre=memory_globals u /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body(set_locals ls(dec_clock u)) /\
creation_outcome u(set_locals ls(dec_clock u))mid t r.

Lemma creation_run (h t:S) second r:
mapped h ->
(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(creation_body second,h)=(r,t) ->creation_trace h t second r.
Proof.
intros M Shape Run;unfold creation_trace.
set(target:=creation_binding second).
assert(Cut:prefix_target create_mark [] (creation_body second)=Some target)
by(destruct second;[exact create2_cut|exact create_cut]).
enough((exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/
exists u last,caller_path create_mark target u(creation_body second)h /\
reached(creation_body second)h target u /\evaluate(target,u)=(r,last))
as[Early|(u & last & Path & Site & Bind)];[now left| |].
- right;destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
unfold target,creation_binding in Bind,Site.
assert(Body:forall b ls rt,Qz81.entry_call u(strlit "generic_create")(creation_args second)b ls rt ->b=gc_body).
{ intros b ls rt(vs & _ & Look & _);exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) create_lookup Look). }
destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(Qz1c20.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & mid & val & w & E & G & _ & _ & Tail & SF).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
* exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
* right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
+ destruct(Qz1c20.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & mid & E & Cases).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
* exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
* destruct Cases as[(G & SF)|(val & w & G & _ & _ & Tail & SF)].
-- left;exists ex;exact(conj eq_refl(conj G(eq_trans Exit SF))).
-- right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
- destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
+ destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End Qz2376.

Module Qz2377.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2237 Qz1b56 Qz2073 Qz3 Qzf6f Qzf94 Qz318 Qzde Qzfc Qz480 Qz18 Qz872 Qzf8a Qzf8b Qz2071 Qz2ac ReachKey Qz31e Qz81 Qz5 Qzf73 Qz2070.
Import Qz2c8 Qz1 Qz4f Qz223b Qz4a.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Definition alive_call(q:prog 64):bool:=match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "is_account_alive")
|_=>false end.
Definition alive_bad:=Eval vm_compute in grow_bad alive_call [] 20.
Definition alive_clear f:=negb(member_name alive_bad f).
Definition unexpected_alive op q:=alive_call q && match q with
|panLang.DecCall _ _ _ [Var Local name] _=>negb(bool_decide(name=masked_operand_name op))
|_=>true end.

Example alive_closed:forallb(excluded_entry alive_call alive_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example funds_alive_scan op:(op=241 \/op=242) ->
donly alive_call alive_clear 8(funds_setup op)=true /\
rrk_check alive_call alive_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)=true /\
forallb(excluded_entry(unexpected_alive op)alive_clear)(functions guestAst)=true /\
excludes_site(unexpected_alive op)alive_clear(funds_setup op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma funds_alive_operand {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(funds_scan op Op)as(Cut & _ & Scan & _).
destruct(funds_alive_scan op Op)as(Only & Check & Closed & No).
assert(Mk:alive_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(chain_reach alive_call alive_clear(masked_operand_name op)alive_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(rrk_sound alive_call alive_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)alive_closed(funds_rest op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)No At)as E.
unfold unexpected_alive in E;rewrite Mk in E.
assert(Args:args=[Var Local(masked_operand_name op)]).
{ destruct site;try discriminate E;destruct Here as(_ & <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs & Av & Look & _).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Qz2377.

Module Qz2378.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz4f5 Qz21bc Qz21bf Qz2243 Qz2362 Qz2351 Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz4a Qzde Qz1c59 Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz55 Qze3 Qz5 Qz1cf9 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem getter_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
destruct(account_region_frame input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T (proj1 Cell) RM Sponge target Kp Kb Addr)as(R & High).
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem optional_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(optional_high_ga input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem alive_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(optional_record input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as(Mid & Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ transitivity(gas_cell y ev 32);[exact(f_equal (fun m=>m (ev+n2w 32)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold gas_cell.
transitivity(memory y (rec+n2w i)%w);[exact(f_equal (fun m=>m (rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
End Qz2378.

Module Qz2379.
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
Import Qz8c3 Qz1c6 Qz2224 Qz8d7 Qz8b7 Qz1297 Qz1281 Qze1c Qzcdb Qz54.
Import Qz1c5b Qz217f Qz2223 Qz1f3a Qz129f Qz3 Qz1 Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qze3 Qze99 Qze97 Qz12ad Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Import Qz2225.
Theorem optional_paid_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
paid_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(paid_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account_optional) s Ms _
s t key ret (reached_root _ _) RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.
End Qz2379.

Module Qz237a.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz44f Qz23 Qze2e Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz1c50.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_paid_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz23.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qze3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz1c50.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz237a.

Module Qz237b.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qz76 Qz3 Qz2b5 Qz318 Qz12c7 Qz334 Qz319 Qz2db Qz18 Qz5be Qz7c1 Qz36e Qz3ab Qzc54 Qz12c5 Qz5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* get_account keeps ev, cur_cont, evm_empty and frame_mem_ptr. *)
Example paid_opt_frame_globals:
call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_account_optional)=true /\
call_global_check(strlit "cur_cont")(enabled(checked_keys(strlit "cur_cont")))(function_body guestFn_get_account_optional)=true /\
call_global_check(strlit "evm_empty")(enabled(checked_keys(strlit "evm_empty")))(function_body guestFn_get_account_optional)=true /\
call_global_check(strlit "frame_mem_ptr")(enabled(checked_keys(strlit "frame_mem_ptr")))(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example paid_opt_scratch_check:arena_check ext_scratch_calls(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Example paid_opt_heap_checks:
check_marks [] (function_body guestFn_get_account_optional)=true /\writes_other_heap(function_body guestFn_get_account_optional)=true /\
excludes_site mem_init_mark after_memory_init(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem paid_opt_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) ext_scratch_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ paid_opt_scratch_check s t _ M Sp Run Logic.I).
Qed.

Theorem paid_opt_frame_keys {F}(s t:state 64 F) r:
code s=guest_table ->evaluate(function_body guestFn_get_account_optional,s)=(r,t) ->
forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct paid_opt_frame_globals as(G1 & G2 & G3 & G4).
destruct K as[->|[->|[->| ->]]].
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G1 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G2 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G3 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G4 s t r C Run).
Qed.

Theorem paid_opt_heap_grows {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Init Run;destruct paid_opt_heap_checks as(A & B & Cc).
exact(returning_marked_heap_floor _ s t low ret C A B Cc Init Run).
Qed.
End Qz237b.

Module Qz237c.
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
Import Qzd65 Qz182f Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz81 Qz1659 Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz1e Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Theorem optional_reservations input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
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
exact Own.
Qed.
End Qz237c.

Module Qz237d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1efd Qz21bc Qz1f0b Qz21bf Qz2180 Qz21ab Qz2225 Qz21c2 Qz2243 Qz2235 Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz4a Qzde Qz1c5a Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz1cf9 Qz1e Qz12c1 Qz159.
Import Qzd5d Qzd65 Qzef0 Qzd60 Qzed2 Qz1293 Qzc08 Qz8c5 Qz6aa Qz6a5 Qz184 Qzc0c Qzebc.
Import Qz2379 Qz237a Qz237b Qz237c Qz2126 Qz1c59.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem paid_optional_getter input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
destruct(optional_read_post input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia) Run)as(Iz & Lz).
assert(R:preserves_regions en z bs tx msg fence first).
{ intros owns Own;exists owns;split;[|auto].
exact(optional_reservations input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM owns Own). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(optional_high_ga input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
destruct(proj2(optional_paid_effect input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
pose proof(paid_opt_frame_keys en z _ (proj1 M)Run)as Keys.
pose proof(paid_opt_returns_scratch en z sp ret M Sp Run)as Sz.
split.
- split.
+ split;[exact(regions_compose o en z _ _ _ _ _ Reg R)|].
refine(read_cell_high en z ev rec a _ Fr Fit (proj1(proj2(proj2 Clear))) Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(target_trans o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
* intros L I;exact(optional_rows input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(optional_paid_cache input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(buffer_fields_transfer en z ev (Keys _ (or_intror(or_intror(or_intror eq_refl)))) _ Bf).
intros i Off;unfold gas_cell;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in Off.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(paid_opt_heap_grows en z (w2n hp) ret (proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold heap_ptr_at in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qz237d.

Module Qz237e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1efd Qz21bc Qz1f0b Qz21bf Qz2180 Qz21ab Qz2225 Qz21c2 Qz2243 Qz2235 Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz4a Qzde Qz1c5a Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz1cf9 Qz1e Qz12c1 Qz159.
Import Qzd5d Qzd65 Qzef0 Qzd60 Qzed2 Qz1293 Qzc08 Qz8c5 Qz6aa Qz6a5 Qz184 Qzc0c Qzebc.
Import Qz2379 Qz237a Qz237b Qz237c Qz2126 Qz1c59.
Import Qz4f Qz237d Qz4f5 Qz55 Qz2362 Qz31e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem paid_alive input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(paid_optional_getter input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(Move y);assumption.
Qed.
End Qz237e.

Module Qz237f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1a8 Qz1b56 Qzd4 Qz3 Qz1 Qzde Qz8b1 Qze0 Qz18 Qz701 Qz3d2 Qz185 Qz5 Qz190 Qz149 Qzd3 Qzf73 Qz173 Qz30f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1f3b.
Fixpoint chain_clear (mark:prog 64->bool) (n:nat)(p:prog 64):bool:=
match n,p with
|O,_=>true
|S k,DecCall _ _ _ _ q=>negb(mark p)&&chain_clear mark k q
|_,_=>false end.

Lemma marked_chain_frame {F} mark ev name tgt (u:state 64 F) n:
forall p tail s bound,paid_chain n p=Some tail ->chain_clear mark n p=true ->caller_path mark tgt u p s ->
mapped s ->frame_record ev ->active_child s ev ->
(bound=true ->has_word s name(ev+n2w 240)%w) ->
exists z,caller_path mark tgt u tail z /\mapped z /\active_child z ev /\
(forall a,operand_safe ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->has_word z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Clean Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj (fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
cbn[chain_clear]in Clean;apply andb_true_iff in Clean as[Off Clean];apply negb_true_iff in Off.
lazymatch type of Path with caller_path _ _ _ (DecCall ?key ?sh ?f ?args ?q) _=>
destruct(operand_binding_price f)as[cost|]eqn:Price;[|discriminate Cut];
destruct(path_binding_result _ _ _ _ _ _ _ _ _ Off Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:binding_reaches s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(paid_binding_frame s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(binding_tracks_to name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y (tracks_to name bound key f) Cut Clean Next (mapped_preserved _ _ _ _ Run M) Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.
End Qz237f.
