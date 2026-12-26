From Candidate Require Import ProofBatch0089 ProofBatch0104 ProofBatch0102 ProofBatch0075 ProofBatch0002 ProofBatch0078 ProofBatch0064 ProofBatch0056 ProofBatch0069 ProofBatch0000 ProofBatch0039 ProofBatch0046 ProofBatch0071 ProofBatch0011 ProofBatch0067 ProofBatch0051 ProofBatch0084 ProofBatch0088 ProofBatch0128 ProofBatch0053 ProofBatch0057 ProofBatch0092 ProofBatch0023 ProofBatch0021 ProofBatch0029 ProofBatch0018 ProofBatch0006 ProofBatch0062 ProofBatch0033 ProofBatch0068 ProofBatch0012 ProofBatch0003 ProofBatch0052 ProofBatch0004 ProofBatch0013 ProofBatch0028 ProofBatch0020 ProofBatch0054 ProofBatch0038 ProofBatch0058 ProofBatch0073 ProofBatch0060 ProofBatch0074 ProofBatch0024 ProofBatch0035 ProofBatch0036 ProofBatch0034 ProofBatch0040 ProofBatch0066 ProofBatch0044 ProofBatch0127 ProofBatch0124 ProofBatch0076 ProofBatch0129 ProofBatch0072 ProofBatch0070 ProofBatch0094 ProofBatch0098 ProofBatch0103 ProofBatch0063 ProofBatch0007 ProofBatch0001 ProofBatch0045 ProofBatch0081 ProofBatch0082 ProofBatch0125 ProofBatch0083 ProofBatch0085 ProofBatch0077 ProofBatch0117 ProofBatch0047 ProofBatch0118 ProofBatch0087 ProofBatch0119 ProofBatch0080 ProofBatch0079 ProofBatch0022 ProofBatch0061 ProofBatch0009 ProofBatch0042 ProofBatch0025 ProofBatch0026 ProofBatch0055 ProofBatch0014 ProofBatch0115 ProofBatch0116 ProofBatch0037 ProofBatch0005 ProofBatch0010 ProofBatch0091 ProofBatch0086 ProofBatch0059 ProofBatch0090 ProofBatch0043 ProofBatch0123 ProofBatch0122 ProofBatch0126 ProofBatch0099 ProofBatch0121 ProofBatch0032 ProofBatch0120 ProofBatch0097 ProofBatch0096 ProofBatch0095 ProofBatch0093 ProofBatch0100 ProofBatch0110 ProofBatch0108 ProofBatch0101 ProofBatch0107 ProofBatch0105 ProofBatch0113 ProofBatch0112 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Stdlib.Sorting Require Permutation.

Module Qz3380.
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

(* The witness cache can already have grown in an earlier transaction.
   Its arrays need only clear the original output allocations. *)
Definition cache_array_gap (bs arr:word 64) (item:table_instance) :=
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ w2n arr+128<=w2n b.

Lemma runtime_entry_cache (start s:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item owns:
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->owns b len) ->
entry_cache start s bs arr.
Proof.
intros Work Placed (h & Ptr & _ & _ & _ & Cache) Gap
(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Group & _) Own.
exists h,world,item;refine(conj Ptr(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Gap b len Seg)as[Low|Late];[now left|right;split;[exact Late|]].
intros top xs Bind Ready r I c k Sg.
assert(Old:forall q,List.In q old ->List.In q((old++fresh)++warm)).
{ intros q J;apply in_or_app;left;apply in_or_app;now left. }
assert(E:xs=old).
{ refine(reusable_bound_rows_agree s top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(fresh_instance_is_reusable s top q (Ready q Iq)).
- intros q Iq;exact(proj1(proj1 Group q(Old q Iq))). }
subst xs;exact(proj2(proj1 Group r(Old r I))b len c k(Own b len Seg Late)Sg).
Qed.


Import Qz20dc Qz2f5 Qz2a5 Qz1 Qz3a4 ProtectedGlobal Qz155a Qz17 Qzdb Qz11fa Qz436.
Import pan_commonProps.

Lemma results_cache_keys key:
(key=strlit "ws" \/ key=strlit "heap_ptr") ->
call_global_check key (preserves_key key 5) frame_results=true.
Proof. intros [-> | ->];vm_compute;reflexivity. Qed.

(* Result stores touch the packet. A grown array may be above the
   packet, so protection of just the older words would be insufficient. *)
Theorem wrapper_results_cache (start s t:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item (owns:word 64->N->Prop) packet rv:
mapped s ->has_word s(strlit "out")packet ->
w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) ->
runtime_tables_owning t bs tx msg fence first owns ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
entry_cache start t bs arr.
Proof.
intros M Out Before End Work Place (hp & Ptr & A & Cap & Low & Cache) Gap Apart Tables Run.
assert(Keys:forall k,k=strlit "ws" \/ k=strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (results_cache_keys k K) s t _ (proj1 M) Run). }
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ intros a Bound;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
refine(runtime_entry_cache start t bs arr tx msg fence first world item owns Work _ _ Gap Tables
(fun b len Seg Late=>proj2(Apart b len Seg Late))).
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists hp;split;[unfold heap_ptr_at;rewrite Keys by auto;exact Ptr|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t hp hp world item Cache (N.le_refl _) (Keys _ (or_introl eq_refl)) Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold segment_apart in Sep;lia.
Qed.
End Qz3380.

Module Qz3381.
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

Theorem process_results_cache (start s t:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item (owns:word 64->N->Prop) packet bytes rv:
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
entry_cache start t bs arr.
Proof.
intros M Out Room Owned End Work Place Live Gap Apart Tables Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
pose proof(w2n_lt hp)as Limit.
refine(wrapper_results_cache start s t bs arr tx msg fence first world item owns packet rv
M Out ltac:(lia) ltac:(lia) Work Place Live Gap Apart _ Run).
refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align
(conj(N.le_refl _)High) Room Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by lia;lia.
Qed.
End Qz3381.

Module Qz3382.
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

Lemma sparse_entry_cache (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->w2n bs<=w2n arr ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
block_words_frame s t hp bs ->entry_cache start s bs arr ->entry_cache start t bs arr.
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
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_ & _ & (h & log & buf & items & r & H0 & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(sparse_frame_block_rows s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.

Theorem ancestor_entry_cache (start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M Run C Before Sep.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold heap_ptr_at in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:has_word en(strlit "offset")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(ancestor_return_word_frame en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
refine(sparse_entry_cache start s (set_locals(locals s)last)bs pl rows n bo arr cell hp hp C Before H _ (N.le_refl _) Dom Byte _ _ Sep).
- unfold heap_ptr_at;cbn[set_locals globals];rewrite(proj1(Effects bs ltac:(lia)));exact H.
- cbn[set_locals globals];now rewrite(proj1(Effects bs ltac:(lia))).
- intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem fresh_entry_cache (start s t:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->
entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M B U P Time At Run C Before Cache.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(h & H & Tx & _ & Dom & Byte & Older).
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & _ & _ & T & Ptr & _ & Cap & _).
rewrite Tx in T;injection T as <-.
refine(sparse_entry_cache start s t bs pl rows n bo arr cell h stop C Before H Ptr ltac:(lia) Dom Byte _ _ Cache).
- exact(run_keeps_key _ _ (proj1 fresh_world_check)(Qz996.fresh_tx_call,s)
(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_world_check) _ t Run).
- intros a L E _;exact(Older a L E).
Qed.
End Qz3382.

Module Qz3383.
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
Lemma entry_cache_same_data (start s t:state 64 HostMemory.HostMemory) bs arr:
(forall a,memory t a=memory s a) ->
(forall k,List.In k [strlit "heap_ptr";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Mem Keys Dom Byte (hp & world & item & H & Work & Cache & Place & Gap).
exists hp,world,item;refine(conj _(conj Work(conj _(conj _ _)))).
- unfold heap_ptr_at;rewrite Keys by(now left);exact H.
- eapply cache_regions_frame;[exact Cache|lia|apply Keys;now right;left|exact Dom|exact Byte|intros;apply Mem].
- destruct Place as(lo & hi & L & Forest).
pose proof Cache as(_ & (_ & Slot) & _ & Room & _).
exists lo,hi;split;[exact L|].
eapply cache_bounded_frame;[exact Forest|exact Slot|exact Room|intros;apply Mem].
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|];eapply same_memory_represented_rows;[exact Dom|exact Byte|exact Mem|exact R].
Qed.
End Qz3383.

Module Qz3384.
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

Lemma entry_cache_frame (start x y:S) bs arr:
state_frame y=state_frame x ->entry_cache start x bs arr ->entry_cache start y bs arr.
Proof.
intros E;apply(entry_cache_same_data start x y bs arr).
- intros a;exact(f_equal (fun s=>memory s a) E).
- intros k _;exact(f_equal (fun s=>FLOOKUP(globals s)k) E).
- exact(f_equal (@memaddrs 64 _) E).
- exact(f_equal (@be 64 _) E).
Qed.

Section Update.
Context (root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).
(* A lookup can be followed by allocation of an empty account and a
   copy. Both operations preserve the previously allocated words. *)
Definition after_receipt_lookup (x:S):=
exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
forall y top,heap_ptr_at y top ->w2n hp<=w2n top ->
memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Live y.















End Update.
End Qz3384.

Module Qz3385.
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

Definition process_cache_exit (start s:S) bs arr tx msg fence first packet :=
exists world item (owns:word 64->N->Prop) bytes,
owns fence (w2n first-w2n fence) /\
(forall b len,instance_segments item b len ->segment_apart msg 176 b len) /\
owns packet bytes /\96<=bytes /\
witness_cache_after_workspaces start world /\cache_placed s world bs /\
live_cache s world item /\cache_array_gap bs arr item /\
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) /\
runtime_tables_owning s bs tx msg fence first owns.

Lemma process_exit_frame (start x y:S) bs arr tx msg fence first packet:
state_frame y=state_frame x ->
process_cache_exit start x bs arr tx msg fence first packet ->
process_cache_exit start y bs arr tx msg fence first packet.
Proof.
intros Frame (world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
refine(conj Own(conj End(conj Work(conj _(conj _(conj Gap(conj Apart _))))))).
- change(cache_placed(state_frame y)world bs);rewrite Frame;exact Place.
- exact(live_cache_same x y world item Live (f_equal (fun s=>(memory s,globals s)) Frame)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame)).
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
assert(G:reusable_instance_group y h owns ((os++fs)++ws)).
{ refine(runtime_group_data_frame x y h h _ _ Group0 (N.le_refl _)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame) _).
intros;exact(f_equal(fun z=>memory z _) Frame). }
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:match goal with |- ?Z => let app := eval pattern y in Z in lazymatch app with ?P _ => change(P(state_frame y));rewrite Frame;assumption end end.
Qed.

Theorem process_exit_to_wrapper (start mid post last ret:S) bs arr tx msg fence first packet:
mapped post ->state_frame post=state_frame mid ->has_word post(strlit "out")packet ->
evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),last) ->
state_frame ret=state_frame last ->w2n msg+176<=w2n packet ->
process_cache_exit start mid bs arr tx msg fence first packet ->
entry_cache start ret bs arr.
Proof.
intros M Frame Out Run Final Room Exit.
destruct(process_exit_frame start mid post bs arr tx msg fence first packet Frame Exit)
as(world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
apply(entry_cache_frame start last ret bs arr Final).
exact(process_results_cache start post last bs arr tx msg fence first world item owns packet bytes _
M Out Room Own End Work Place Live Gap Apart Tables Run).
Qed.
End Qz3385.

Module Qz3386.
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

Section Interval.
Variables (s t:S) (bs tx msg fence first hp top:word 64).
Hypotheses (H:heap_ptr_at s hp) (End:heap_ptr_at t top) (Al:aligned 3 top)
(Grow:w2n hp<=w2n top<=w2n heap_limit)
(Dom:memaddrs t=memaddrs s) (Byte:be t=be s).
Lemma cache_in_interval world item:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
live_cache s world item ->cache_placed s world bs ->w2n bs<=w2n hp ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros W Keep (h & Ptr & A & Cap & Low & Ready) (lo & hi & Min & Forest) Bound.
pose proof(heap_fold s hp h H Ptr)as ->.
split.
- exists top;exact(conj End(conj Al(conj(proj2 Grow)(conj Low
(witness_cache_word_frame s t hp top world item Ready (proj1 Grow) Dom Byte W Keep))))).
- pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Ready as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.

Variables (pl rows n bo arr log buf:word 64).
Hypotheses (BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
(Mem:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).

Lemma owning_interval (owns:word 64->N->Prop) world item:
runtime_tables_owning s bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & Layout)(q & os & fs & ws & Target).
pose proof(heap_fold s hp h H(proj1 Layout))as ->.
pose proof(heap_fold s hp q H(proj1 Target))as ->.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & W & G & _).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B' & T' & W' & G' & _).
assert(E:old=os /\fresh=fs /\warm=ws).
{ split;[|split].
- refine(bound_reusable_rows_unique s hp hp bs _ _ _ B B' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now left.
- refine(bound_reusable_rows_unique s hp hp tx _ _ _ T T' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now right.
- refine(bound_reusable_rows_unique s hp hp msg _ _ _ W W' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;now right. }
destruct E as(<- & <- & <-).
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ destruct Layout as(P & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(or_introl O)P0)]. }
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a (lookup_layout_above_block s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
exact(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Target t top End Al Grow BG TG Dom Byte Keep).
Qed.
End Interval.

Import Qz21b1 Qz12f9.

Theorem packet_interval (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop) world:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning s bs tx msg fence first other ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
runtime_tables_owning t bs tx msg fence first other /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Name Mem More
(w & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s w item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & _ & Slot & (_ & Eq) & _ & Room & _).
rewrite Name in Slot;injection Slot as <-.
pose proof Group as(h0 & _ & _ & _ & Ptr0 & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(heap_fold s hp h0 H Ptr0)as ->.
assert(Low:w2n world<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
destruct(cache_in_interval s t bs hp top H Top Al Grow Dom Byte world item W Mem Live Place ltac:(lia))as(New & P).
pose proof(owning_interval s t bs tx msg fence first hp top H Top Al Grow Dom Byte pl rows n bo arr log buf BG TG
ltac:(intros;apply Mem;lia))as Frame.
split;[exact(Frame other world item Group More)|split].
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ world item Group Group))))).
- exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart
(Frame _ world item Group Tables)))))))).
Qed.
End Qz3386.

Module Qz3387.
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
Import Qz239f Qz21e5 Qz21e7 Qz260e Qz23e3 Qz23e2 Qz23e5 Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qz46 Qze5 Qz13af Qzd8a Qz22 Qzd57 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz461 Qz51 Qz3115 Qz313b Qz3154 Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz1d6f Qz3362 Qz9ff Qz12c7 Qzdff.
Section Effects.
Variable Reg:S->Prop.
Definition cache_prologue_writer (p:S) lower f:=
forall site x args b ls rt v y,
reached prologue p site x ->calls_here site f args ->
Qz7e.entry_call x f args b ls rt ->
reached prologue p b (set_locals ls(dec_clock x)) ->
evaluate(b,set_locals ls(dec_clock x))=(v,y) ->finish_or_error v ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->Reg y.
Definition cache_prologue_sites (p:S) lower:=
cache_prologue_writer p lower (strlit "move_ether") /\
cache_prologue_writer p lower (strlit "run_precompile") /\
cache_prologue_writer p lower (strlit "emit_transfer_log").

Theorem cache_prologue_from_writers (p z:S) r lower:
(forall x y,mapped x ->operand_heap x y ->Reg x ->Reg y) ->
mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
cache_prologue_sites p lower ->Reg z.
Proof.
intros Frame Mp Init Run Flow Time (Move & Dispatch & Emit).
assert(Check:checked_effects prologue_mutates prologue=true)by(vm_compute;reflexivity).
set(Tracked:=delayed_registration Reg).
assert(Data:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(delay_move Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(delay_force Reg Frame)as Force.
refine(Force z (checked_effects_sound prologue p Tracked Data prologue_mutates _ Mp _ Check p r z (reached_root _ _)(delay_here Reg p Mp Init) Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(delay_here Reg y (mapped_preserved _ _ _ _ Body Mx) _).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Writer:cache_prologue_writer p lower f)by(destruct(mutates_names f Name)as[->|[->| ->]];assumption).
exact(Writer site x args b ls rt v y At Here Enter Visit Body Good ltac:(lia)
(Force _ (Data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev))).
Qed.
End Effects.
End Qz3387.

Module Qz3388.
Import Qz3360 Qz333d Qz1cb6 Qz13e5 Qz13e7 Qz18a4 Qzd6b.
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
Import Qz239f Qz23e8 Qz260e Qz23e2 Qz25ff Qzd62 Qz319 Qz2f5 Qz1247 Qz437 Qz12c7 Qz436 Qze5 Qzd8a Qz22 Qz31a Qzd57 Qz43d Qz17 Qz4b3 Qz1b65 Qz2ee Qz19d Qz31f Qz7e Qz461 Qz3115 Qz3154 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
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
Import Qz239f Qz21e5 Qz21e7 Qz260e Qz23e3 Qz23e2 Qz23e5 Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qz46 Qze5 Qz13af Qzd8a Qz22 Qzd57 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz461 Qz51 Qz3115 Qz313b Qz3154 Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz3386 Qz162 Qzdb Qz4b Qz18cb Qz1915 Qz1eef Qzd62 Qz13e7 Qz3387 Qz3385 Qz329b Qz12f9 Qz1cba Qz1757 Qzf0b Qz18a4 Qzd6c.
Section Dispatch.
Variables (bo arr pl rows n bs cell msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Definition live_child_cache (start:S) (s:S):=
(runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)) /\
creation_cache s bs pl rows n bo arr tx log buf msg fence first /\process_cache_exit start s bs arr tx msg fence first packet.

Theorem dispatch_cache_writer input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=live_child_cache start in
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
cache_prologue_writer Reg p lower (strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(ws & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n ws<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & End & Span).
assert(SB:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(Mem:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Below;exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim Above Below Run Flow). }
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run). }
destruct(packet_interval start en y hp top bs pl rows n bo arr tx log buf msg fence first packet owns ws
Ptr End Align Span Dom Byte (All (strlit "bs") ltac:(cbn;tauto)) (All (strlit "ts") ltac:(cbn;tauto)) (All (strlit "ws") ltac:(cbn;tauto))
W Mem Tables Cold Cache)as(Group & New).
split;[split;[exact Group|]|exact New].
destruct Cold as(w0 & q0 & _ & _ & _ & _ & Own).
refine(proj2(registered_heap_owned_interval en y bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)
msg fence first hp top (w2n ws) (cache_ownership w0 q0 bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)
(or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first))
(path_mapped _ _ _ _ M Hit) (conj Own Registered) Ptr End Align Span Le ltac:(lia) ltac:(lia) _ Dom Byte Mem)).
intros name [<-|[<-|[<-|[<-|[]]]]].
1,2:apply All;cbn;tauto.
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Dispatch.
End Qz3388.

Module Qz3389.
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
End Qz3389.

Module Qz338a.
Import Qz4b Qz39b Qzf0b.
Import alignment.
Import Qz7f Qz2bf Qz9f7.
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
Import Qz2da4 Qz20dc Qz1cba Qz1eef Qz46 Qzdb.

Lemma live_placed_message_write (s t:S) bs hp top world item msg i:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->i<=168 ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
(forall b len,instance_segments item b len ->segment_apart msg 176 b len) ->
live_cache s world item ->cache_placed s world bs ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros H Top Al Span Before Room Off W D B Keep Gap (h & Ptr & _ & _ & Low & Ready) (lo & hi & Min & Forest).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Ready as(_ & (_ & Slot) & _ & Earlier & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
split.
- exists top;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame s t hp top world item Ready (proj1 Span) W D B _).
intros b len a Reg Cell;apply Keep.
+ pose proof(cache_regions_fit s hp world item Low Ready b len Reg);unfold contained_word in Cell;lia.
+ intros E;apply(f_equal w2n)in E;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[lia|destruct(Gap b len Seg);lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Earlier).
intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia].
Qed.

Theorem packet_cache_message_write (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet i:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
i<=168 ->i<>152 ->i<>160 ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Span Off AA AK W G D B Keep (world & item & Gaps & Place & Live & Journal & Group)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr;auto);subst h.
destruct(live_placed_message_write s t bs hp top world item msg i H Top Al Span ltac:(lia) ltac:(lia) Off W D B Keep
(fun b len Seg=>proj2(proj2(Gaps b len Seg))) Live Place)as(New & P).
destruct(live_placed_message_write s t bs hp top w q msg i H Top Al Span ltac:(lia) ltac:(lia) Off W D B Keep MsgGap L Placed)as(NewQ & PQ).
split.
- exists world,item;refine(conj Gaps(conj P(conj New(conj Journal _)))).
exact(runtime_message_field_frame s t bs tx msg fence first _ hp top i Off AA AK Group
(or_introl(or_intror(conj eq_refl eq_refl))) H Top Al Span G D B Keep).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(runtime_message_field_frame s t bs tx msg fence first owns hp top i Off AA AK Tables Region H Top Al Span G D B Keep)))))))).
Qed.
End Qz338a.

Module Qz338b.
Import Qz30d3.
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
Import Qzd6b Qzd62 Qz3 Qz1 Qz18f8 Qz2d7d Qzd68 Qz436 Qz22 Qz17 Qz2ff Qz60f Qz67e Qzd63 Qz7e Qz30d5 Qz30d6 Qz1a74 Qz3348 Qz18f3 Qz2d9b Qz18a4 Qz18be Qz2d9d Qz2d7e Qz1a3 Qz5 Qz1d Qz18f4 Qz1eb8 Qz1ec3 Qz1830 Qz189c.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Theorem payment_move_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz1d.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo InitialRows Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(transfer_table_bindings_at_reached en u move b (or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->creation_journal_names u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
refine(proj2(proj1(proj2(registered_transfer_with_invariant en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ (fun _=>False)
(fun s=>commit_rows s tx fence /\caller_table_links s) lower ret _ Me (conj InitialRows Links) Init
(Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun _ E=>False_rect _ E) _ Run Cut)))).
- intros x z h top _ R Frame Upper (C & W);split.
+ exact(commit_rows_heap_frame x z bs tx msg fence first owns h top (proj1 R) Protect Frame C).
+ exact(payment_runtime_frame x z bs tx msg fence first owns h top (proj1 R) Frame W).
- intros b u v value [->| ->] At Body Time Reg (Rows & Held).
+ assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_getter_address en u sender recipient (proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u v value key D U P Nib Sponge Bl Arr Floor O To Body Time Room (fun _ E=>False_rect _ E) Sub (fun _ E=>False_rect _ E) Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O To Body Time Room
(fun _ E=>False_rect _ E) Sub (ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & End & W).
refine(conj End(conj(conj Next _)W)).
exact(proj1(payment_observed_links getter (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value (fun _=>False)
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D O) To Body Time Room Sub (fun _ E=>False_rect _ E) Updates
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) u lower bs tx msg fence first owns key (path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Addr Operand) Reg Held)).
+ assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_commit_reads_its_address en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand);destruct Geo as(BL & LB & BA & AT & AF);destruct(J _ u At)as(Ju & Cap).
destruct(payment_nonce_commit u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
(path_mapped _ _ _ _ Me At) Addr Operand Sub Room BL ltac:(lia) ltac:(lia) ltac:(lia) Ju Cap Reg Rows Body Held)as(Next & End & L).
exact(conj End(conj(conj Next L)(fun _ E=>False_rect _ E))).
Qed.
End Qz338b.

Module Qz338c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qzdb Qz3 Qz1ce2 Qz12c7 Qz2df Qz2d9 Qz46 Qz2b2 Qze5 Qz7f Qzd8a Qz2f0 Qz45b Qz17 Qz2ff Qz2e4 Qz2ee Qz31f Qz7e Qz9ff Qz50 Qz51 Qz1a74 Qz1ce5 Qz18a4 Qz18a9 Qz195a Qz1a3 Qz5 Qz1958 Qzd8b Qz1b1b Qz2ed Qz162 Qzde9 Qz189c.
Import Qzed0 Qz155e Qz2da.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Transfers.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
(* The same traversal can carry a storage invariant alongside the caller's
   table links. Local changes, exception handling and the tail stores all
   supply older-word frames. *)
Definition startup_frames (Inv:state 64 F->Prop):=
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y) /\
(forall x y hp q r,mapped x ->table_heap_frame x y hp hp ->
(q=function_body guestFn_frame_exception \/globals y=globals x) ->
evaluate(q,x)=(r,y) ->Inv x ->Inv y).

Definition payment_transfer_sites (Inv:state 64 F->Prop) (s:state 64 F) lower:=forall en,
reached (function_body guestFn_frame_start) s prologue en ->state_frame en=state_frame s ->
lower<=clock(snd(evaluate(prologue,en))) ->reg en ->
forall site f args x body ls rt r z,creation_transfer_call f=true ->calls_here site f args ->
reached prologue_prefix (prologue_entry en msg) site x ->Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->reg x ->
caller_table_links x ->reg z ->Inv x ->caller_table_links z /\Inv z.

Theorem payment_start_observed(Inv:state 64 F->Prop)(s t:state 64 F) child rec ret lower (watch:word 64->Prop):
watch(msg+n2w 104)%w ->
(forall a,watch a ->w2n a+8<=w2n packet \/handler_outside child rec a) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
active_child s child ->frame_record child ->empty_word s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
gas_cell s msg 104=Word(n2w 0) ->gas_cell s child 112=Word msg ->
creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s lower ->
startup_frames Inv ->Inv s ->payment_transfer_sites Inv s lower ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->
caller_table_links s ->reg t /\caller_table_links t /\Inv t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros CodeCell Safe M Owned Room Active Fr Empty Cur Low Gap Zero Link Sites (Data & Heap) Seed Actions Run Time Init Links.
set(G:=fun x:state 64 F=>reg x /\(forall a,watch a ->memory x a=memory s a) /\caller_table_links x /\Inv x).
assert(Initial:G s)by exact(conj Init(conj (fun _ _=>eq_refl) (conj Links Seed))).
assert(Same:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W & V & IX);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a K))|split;[exact(caller_table_links_frame x y E V)|]].
exact(Data x y (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)IX). }
assert(Scratch:forall q (x y:state 64 F) r,mapped x ->scratch_frame x y ->(q=function_body guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->(forall a,handler_outside child rec a ->memory y a=memory x a) ->G x ->G y).
{ intros q x y r Mx (Keys & Words) Kind Ex High (R & W & V & IX).
destruct(evaluate_invariants _ _ _ _ Ex)as(Dom & _ & Byte & _).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Mx R Owned Room Frame _ _);apply Keys;cbn;tauto|].
split;[|exact(conj(payment_runtime_frame x y bs tx msg fence first owns hp hp (proj1 R) Frame V)(Heap x y hp q r Mx Frame Kind Ex IX))].
intros a K;refine(eq_trans _ (W a K));destruct(Safe a K)as[B|A];[apply Words;destruct(Fits _ _ Owned)as(_ & _ & Hi);lia|exact(High a A)]. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte (R & W & V & IX);pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(Data x y Eq Dom Byte IX)as IY;injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros a K;rewrite Mem;exact(W a K)|exact(conj(payment_runtime_frame x y bs tx msg fence first owns h h (proj1 R) H V)IY)]]. }
destruct(frame_start_bound_result s t ret (proj1 M) Run)as(en & z & before & last & Entry & C & At & Path & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->finish_or_error r ->G z).
{ intros r Ev Good; assert(LinkEn:gas_cell en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Entry)Link)).
assert(Aen:active_child en child)by(change(active_child(state_frame en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(scalar_frame_access en child 112 Men Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en prologue_prefix(prologue_entry en msg))by(eapply reached_child;[exact Both|constructor]).
refine(creation_prologue_result en z child msg r G Men Aen Den LinkEn Move _ _ (Same s en Entry Initial) Ev Good).
- intros x (_ & W & _);unfold gas_cell;rewrite(W _ CodeCell);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(reached_return_time _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Pre(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(reached_return_time _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial)) site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia) Rx)as((Ry & Keep) & Logs).
split;[exact Ry|split;[intros a K;exact(eq_trans(Keep a K)(proj1(proj2 Px)a K))|]].
exact(Actions en At Entry ltac:(lia) (proj1(Same s en Entry Initial)) site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia) Rx (proj1(proj2(proj2 Px))) Ry (proj2(proj2(proj2 Px)))). }
assert(Work:G before /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v & Ev & Done & E)|(err & handler & Ev & Err & E & Hcode & Catch)].
- split;[exact(Same z before E (Body _ Ev Logic.I))|].
split;[rewrite(f_equal (@globals _ _) E:globals before=globals z),(proj2(prologue_active_globals en z _ C Ev)),(f_equal (@globals _ _) Entry:globals en=globals s);exact Cur|].
change(mapped(state_frame before));rewrite E;exact(mapped_preserved _ _ _ _ Ev Men).
- destruct(caught_handler_body handler before err Hcode Err Catch)as(v & ls & u & rv & _ & Arg & Hand & Res).
set(h:=set_locals ls(dec_clock handler))in *.
assert(Eh:state_frame h=state_frame z)by exact E.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite Eh;exact(mapped_preserved _ _ _ _ Ev Men)).
pose proof(prologue_active_globals en z _ C Ev)as(A & K).
assert(Ah:active_child h child)by(unfold active_child;rewrite(f_equal (@globals _ _) Eh:globals h=globals z),A,(f_equal (@globals _ _) Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eh:globals h=globals z),K,(f_equal (@globals _ _) Entry:globals en=globals s);exact Cur).
assert(Em:empty_word h)by(change(empty_word(state_frame h));rewrite Eh;refine(global_word_after _ en z _ _ _ Ev);change(empty_word(state_frame en));now rewrite Entry).
pose proof(exception_scratch_frame h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
split;[apply(Same u before Res);exact(Scratch _ h u _ Mh Foot (or_introl eq_refl) Hand (proj2(exception_frame_keys h u child rec v rv startup_catalog_keys handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand)) (Same z h Eh(Body _ Ev eq_refl)))|].
split;[rewrite(f_equal (@globals _ _) Res:globals before=globals u);exact(proj1(proj2(handler_stops_pc h u child rec rv (proj1 Mh) Ah Kh Hand)))|].
change(mapped(state_frame before));rewrite Res;exact(mapped_preserved _ _ _ _ Hand Mh). }
destruct Work as(Gb & Kb & Mb);enough(G t)by exact(conj(proj1 H)(conj(proj1(proj2(proj2 H)))(conj(proj2(proj2(proj2 H)))(proj1(proj2 H))))).
apply(Same last t End).
destruct(startup_tail_writes before last rec ret Kb Tail)as(Gl & Stores).
apply(Scratch startup_tail before last (Some(panSem.Return ret)) Mb);[|exact(or_intror Gl)|exact Tail| |exact Gb].
2:{ intros a A;destruct Stores as[E|(_ & Keep)];[now rewrite E|exact(Keep a(proj2 A))]. }
split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_ & Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
rewrite frame_slot_offset in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Transfers.
End Qz338c.

Module Qz338d.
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

Theorem receiver_balance_workspace {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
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
Theorem transfer_workspace {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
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
{ refine(Receiver.receiver_balance_workspace s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qz338d.

Module Qz338e.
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
Lemma live_placed_at_open (s t:S) bs hp top world item:
table_heap_frame s t hp top ->w2n bs<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
live_cache s world item ->cache_placed s world bs ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros Frame Bound W (h & Ptr & A & Cap & Low & Ready) Place.
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(placed_cache_frame s t hp top hp bs world item Frame (N.le_refl _) W Ready Place Bound)as(New & Placed).
split;[|exact Placed].
destruct Frame as[Before After Align Bounds Bs Ts D B Keep].
exists top;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame s t hp top world item Ready (proj1 Bounds) W D B _).
intros b len a Reg Cell;apply Keep.
pose proof(cache_regions_fit s hp world item Low Ready b len Reg);unfold contained_word in Cell;lia.
Qed.

Theorem packet_cache_open (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet:
table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Frame W (world & item & Gaps & Place & Live & Journal & Group)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp top world item Frame ltac:(lia) W Live Place)as(New & P).
destruct(live_placed_at_open s t bs hp top w q Frame ltac:(lia) W L Placed)as(NewQ & PQ).
split.
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal
(owning_heap_frame s t bs tx msg fence first _ hp top Group Frame))))).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(owning_heap_frame s t bs tx msg fence first _ hp top Tables Frame)))))))).
Qed.
End Qz338e.

Module Qz338f.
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
End Qz338f.

Module Qz3390.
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
Import Qz338f Qz1eb8 Qz1ec3 Qz2d9d Qz18f8 Qz1e76 Qz18be Qz60f Qz67e Qz1eef Qz1915 Qzd62 Qz1d.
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
End Qz3390.

Module Qz3391.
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

Definition transfer_fields (s:S) msg tx fence frame owns:=
commit_rows s tx fence /\gas_cell s frame 112=Word msg /\
(exists src,gas_cell s msg 16=Word src /\owned_query 20 owns src) /\
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst).

Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma transfer_fields_move (p:S) child lower:
mapped p ->active_child p child ->frame_record child ->Live p ->
transfer_fields p msg tx fence child owns ->
move_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p lower.
Proof.
intros Mp Ap Fr (RegP & (world & item & _ & _ & _ & _ & Tables) & _) (Rows & LinkP & (src & From & QS) & dst & Dst & QD)
site x args ls rt v y Caller Here Enter At Run Time Init.
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
destruct(returning_transfer_fields p x site args move ls rt child msg src dst Mp Caller Here Ap Dp LinkP From Dst Enter)
as(_ & Sender & Recipient).
set(en:=set_locals ls(dec_clock x)).
split;[|exists src,dst;auto].
pose proof(proj1 RegP)as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
exact(commit_rows_heap_frame p en bs tx msg fence first _ h h Tables
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) F Rows).
Qed.

Lemma transfer_fields_launch (post launch p:S) hp child:
Live post ->table_heap_frame post launch hp hp ->state_frame p=state_frame launch ->
gas_cell p child 112=gas_cell post child 112 ->
transfer_fields post msg tx fence child owns ->transfer_fields p msg tx fence child owns.
Proof.
intros (_ & (world & item & _ & _ & _ & _ & Tables) & _) HF Eq Link
(Rows & Msg & (src & From & QS) & dst & Dst & QD).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & MF & FH & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ HF))as E;injection E as ->.
split.
- change(commit_rows(state_frame p)tx fence);rewrite Eq.
exact(commit_rows_heap_frame post launch bs tx msg fence first _ hp hp Tables
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) HF Rows).
- split;[exact(eq_trans Link Msg)|].
assert(Keep:forall off,off<=32 ->gas_cell p msg off=gas_cell post msg off).
{ intros off Bound;rewrite(f_equal(fun z=>gas_cell z msg off)Eq:gas_cell p msg off=gas_cell launch msg off).
unfold gas_cell;apply(table_older_words _ _ _ _ HF);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exists src;rewrite Keep by lia|exists dst;rewrite Keep by lia];auto.
Qed.
End Transfer.
End Qz3391.

Module Qz3392.
Import Qz889 Qzc30 Qz67b Qz9fd Qz6b0 Qz1 Qz162.
Import Qz18ad Qz18af Qzefa Qzd66 Qz1444 Qzc2d Qz9f7 Qz2d9d.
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

Import Qz2d9d Qz18ee Qz3391 Qz2da4.

Lemma commit_rows_message_write (s t:S) bs tx msg fence first owns h top i:
runtime_tables_owning s bs tx msg fence first owns ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top ->i<=168 ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Own Ptr Top Span Off D B Ts Keep (Storage & bound & Hb & Seed).
destruct R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _ & _ & _ & Tx & _ & Gr & _).
unfold heap_ptr_at in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
split.
{ refine(carried_storage_before s t tx fence Storage D Ts _);intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
exists top;split;[exact Top|refine(raise_account_row t tx h top _ Span)].
apply(creation_account_row_frame s t tx h Seed D B).
- unfold gas_cell;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite frame_slot_offset in * by(pose proof(w2n_lt h);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h h q r Rq (fresh_instance_is_reusable s h r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(instance_span s h r b len Ready Seg)as(L & H).
apply Keep;[lia|intros E;apply(f_equal w2n)in E;destruct Separation;lia].
Qed.

Theorem transfer_fields_message_write (s t:S) bs tx msg fence first owns h top i frame (reg:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first reg ->reg fence (w2n first-w2n fence) ->
heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top ->i<=168 ->i<>16 ->i<>32 ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
gas_cell t frame 112=gas_cell s frame 112 ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros R Own Ptr Top Span Off S16 S32 D B Ts Keep Link (Q & L & Src & Dst).
split;[exact(commit_rows_message_write s t bs tx msg fence first reg h top i R Own Ptr Top Span Off D B Ts Keep Q)|].
destruct R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Eq:forall j,j<=168 ->j<>i ->gas_cell t msg j=gas_cell s msg j).
{ intros j Range Diff;unfold gas_cell;apply Keep;[|intros E;apply(f_equal w2n)in E];
repeat rewrite frame_slot_offset in * by(pose proof(w2n_lt h);lia);lia. }
rewrite Link,(Eq 16 ltac:(lia) ltac:(lia)),(Eq 32 ltac:(lia) ltac:(lia));auto.
Qed.
End Qz3392.

Module Qz3393.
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

Definition depth_data (s:S):=
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation s msg) /\
(creation_cache s bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start s bs arr tx msg fence first packet) /\
transfer_fields s msg tx fence ev addresses.

Lemma depth_data_live (s:S):depth_data s ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start s /\
transfer_fields s msg tx fence ev addresses.
Proof.
intros(((Gr & hp & parts & records & zones & old & fresh & index & H & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX) & _) & Cache & Fields).
split;[split;[split;[exact Gr|]|exact Cache]|exact Fields].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma depth_data_frame (s t:S):
frame_record ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_data s ->depth_data t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep ((Gr & Ix) & (Cold & Cache) & Fields).
pose proof(proj1 Gr)as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Msg & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)
by(intros;apply Keep;[assumption|lia]).
split.
- exact(registered_scan_handler_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Ms Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)Gl) Dom Byte W).
- split.
+ refine(packet_cache_message_write start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom Byte W Cold Cache);intros;now rewrite Gl.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte _ W _ Fields);[now rewrite Gl|].
destruct Rec as(_ & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold gas_cell;apply Keep;[intros E;apply(f_equal w2n)in E;repeat rewrite frame_slot_offset in E by lia;lia|
rewrite frame_slot_offset by lia;lia].
Qed.

Theorem depth_data_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
depth_data en ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site x ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->depth_data call ->depth_data y) ->
depth_data z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:preserves_phrase depth_prepare en depth_data depth_prepare).
{ refine(depth_prepare_from_two_calls_hi en ev msg depth_data M A R C (proj1(proj2(proj2(proj2 Seed))))
(fun s t=>depth_data_frame s t R Own) _).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(entry_reached depth_prepare en site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia) _).
exact(depth_data_frame x (set_locals ls(dec_clock x)) R Own (path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl (fun _ _ _=>eq_refl) Dx). }
apply(Plan en r z (reached_root _ _) Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.
End Qz3393.

Module Qz3394.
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
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_data_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz7e.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_data_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1d.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->account_data_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t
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
destruct Prior as((Gr & Ix) & (Cold & Cache) & Fields).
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
End Qz3394.

Module Qz3395.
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
Definition mark_schedule (side:option bool):=
match side with Some true=>block_rows++[account_index_table]|Some false=>tx_rows|None=>message_access_rows end.
Definition mark_holder (side:option bool)(bs tx msg:word 64):=
match side with Some true=>bs|Some false=>tx|None=>msg end.
Theorem mark_keeps_peer {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool) row dst key value ret peer j kept prior:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
List.nth_error tx_rows j=Some peer ->(match in_block with Some false=>row<>peer|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
gas_cell s tx(record_offset peer)=Word(table_address kept) ->reusable_instance_ready s prior kept ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall b len a,instance_segments kept b len ->contained_word b len a ->memory t a=memory s a.
Proof.
destruct in_block as[b|].
{ destruct b;[exact(creation_set_keeps_peer s t bs tx msg fence first owns true row dst key value ret peer j kept prior)|exact(creation_set_keeps_peer s t bs tx msg fence first owns false row dst key value ret peer j kept prior)]. }
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Index Different Slot Field Kept M T K V Run.
destruct(row_binding_member s tx _ fresh peer Tx (List.nth_error_In _ _ Index))as(xs & q & ys & Eq & (_ & Sl) & _ & Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(reusable_address_unique s hp prior q kept (proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
destruct(row_binding_member s msg _ warm row Warm Member)as(pre & target & post & U & (_ & Cell) & _).
cbn[mark_holder]in Slot;rewrite Slot in Cell;injection Cell as E;subst dst.
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;right;rewrite U;apply in_elt).
assert(Distinct:table_address target<>table_address q).
{ rewrite U,app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address ((old++fresh)++pre))(map table_address post)(table_address target)ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt. }
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.

intros b len a Seg Cell.
destruct Rq as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L & Len & Hi).
exact(reusable_set_segment s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi
(proj1(apart_as_segments _ _)(proj2 Gr target q It Iq Distinct) _ _ Seg) Cell).
Qed.
Theorem mark_keeps_storage {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
storage_before s tx fence ->gas_cell t tx 32=gas_cell s tx 32 ->
storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run (tab & TxName & (Dom & Field) & Root & Below & End) Preserve.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(table_address q);split;[rewrite(block_set_names s t ret M Run) by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold root_known_empty,gas_cell in *.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem mark_keeps_account_at {F}(s t:state 64 F)bs tx msg fence first owns bound
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>row<>modified_account_spec|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
creation_account_row s tx bound ->gas_cell t tx 16=gas_cell s tx 16 ->
creation_account_row t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(creation_account_row_frame s t tx bound Seed D B Field);intros item Cell Ready.
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret
modified_account_spec 1%nat item bound R Member eq_refl Diff Slot Cell
(fresh_instance_is_reusable s bound item Ready) M T K V Run).
Qed.

Theorem mark_keeps_regions {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a).
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Slot M T K V Run.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\table_address target=dst).
{ destruct in_block as[[]|];cbn[mark_holder]in Slot.
- destruct(row_binding_member s bs _ old row Block Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite U;apply in_elt|auto].
- destruct(row_binding_member s tx _ fresh row Tx Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite U;apply in_elt|auto].
- destruct(row_binding_member s msg _ warm row Warm Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;right;rewrite U;apply in_elt|auto]. }
destruct Selected as(target & It & <-).
destruct(proj1 Gr target It)as(Ready & Avoid);split.
- intros b len a O C;destruct(Bounds b len O)as(L & Size & Hi).
exact(reusable_set_segment s t hp target key value ret Ready Ptr Max M T K V Run b len a L Size Hi
(proj1(apart_as_segments _ _)Avoid b len O) C).
- exact(reusable_set_high s t hp target key value ret Ready Ptr Max M T K V Run).
Qed.
End Qz3395.

Module Qz3396.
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
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).
Theorem mark_data (s t:S) side row dst key value ret:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
List.In row(mark_schedule side) ->
(match side with Some false=>record_offset row<>32 /\row<>modified_account_spec|_=>True end) ->
gas_cell s (mark_holder side bs tx msg)(record_offset row)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Scan s R ->Scan t R) ->
P s ->P t.
Proof.
intros M Rec Sub Member Diff MarkSlot T K V Run Post (((Tables & Cat) & Ix) &
((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)) &
((Storage & bound & Hb & Acct) & Link & Src & Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & Bind & _ & Gr & _).

destruct(Post R (fun _ _ O=>or_introl O)(conj(conj Full Cat) Ix))as((New & Catalog) & Sep).
destruct(mark_keeps_regions s t bs tx msg fence first R side row dst key value ret Full Member MarkSlot M T K V Run)as(Keep & High).
split;[split;[exact(conj(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New) Catalog)|exact Sep]|].
split.
- destruct Live0 as(h0 & H & Al & Cap & From & Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.

pose proof New as(top & _ & _ & _ & After & Aligned & Limit & _).
destruct(returning_marked_heap_floor (function_body guestFn_htab_set) s t (w2n h) ret (proj1 M)
eq_refl eq_refl eq_refl (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(top' & Pt & Grow & _).
unfold heap_ptr_at in After;rewrite After in Pt;injection Pt as <-.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Span).
intros a Low HighA;apply(Keep (n2w 88)(w2n bs+80-88));[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in From;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Aligned(conj Limit(conj From _)))).
refine(cache_regions_frame s t h top w item Ready Grow
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_htab_set,s) (proj1 M) eq_refl _ _ Run) Dom Byte _).
intros b len a Reg C;apply(Keep b len);[right;left;now right|exact C]. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).

- assert(Tx:forall j,j+8<=72 ->gas_cell t tx j=gas_cell s tx j).
{ intros j J;unfold gas_cell;apply(Keep tx 72);[left;apply Sub;left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
assert(Msg:forall j,j+8<=176 ->gas_cell t msg j=gas_cell s msg j).
{ intros j J;unfold gas_cell;apply(Keep fence (w2n first-w2n fence));[left;apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split.
+ split.
* exact(mark_keeps_storage s t bs tx msg fence first R side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto) MarkSlot M T K V Run Storage (Tx 32 ltac:(lia))).
* pose proof New as(top & _ & _ & _ & After & _);exists top;split;[exact After|].
apply(account_row_at_heap t bs tx msg fence first R bound top New After).
exact(mark_keeps_account_at s t bs tx msg fence first R bound side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto) MarkSlot M T K V Run Acct (Tx 16 ltac:(lia))).
+ split.
* unfold gas_cell;rewrite High;[exact Link|].
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* rewrite (Msg 16 ltac:(lia)),(Msg 32 ltac:(lia));auto.
Qed.
End Storage.
End Qz3396.

Module Qz3397.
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
Import Qz1e4a Qz1e4b Qz1e4c.
Theorem registered_warm_insertion {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong Query M T K V Run.
destruct(runtime_warm_insertion s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final & Frame).
split;[|exact Frame].
set(extra:=fun (top:word 64) parts records zones=>catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg).
assert(After:packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\index_message_separation t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto))as Global.
refine(transport_packet_catalog_fields s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep (Packet & Heat).
destruct(warm_insertion_regions_ready s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=warm_insertion_regions owns msg old fresh index)in *.
assert(Q:owned_query 20 ext key).
{ destruct Query as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(warm_directory_insertion s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I))) Q M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep).
exists top,(external_regions parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[exact(conj(proj1(registered_packet_after_growth s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|].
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
End Qz3397.

Module Qz3398.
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
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import alignment.
Import Qz681 Qz6b0 Qz67d Qz183.
Import Qz9f7 Qz5bb Qz599 Qz9f8 Qz9f9 Qz5c5 Qz17c Qz161 Qz598 Qz186.
Import Qz9fa Qzd6c Qz9fd.
Lemma reusable_contents_without_free_nodes {F}(s:state 64 F)hp tab size stride arrays:
reusable_table_contents s hp tab size stride arrays ->gas_cell s tab 72=Word(n2w 0) ->
table_contents s hp tab size stride arrays.
Proof.
intros(Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Balance & Range & Bounded & Shape) Zero.
assert(Empty:slots=[]).
{ destruct slots as[|slot rest];[reflexivity|].
destruct Pool as((_ & H) & _ & Valid & _);change(gas_cell s tab 72=Word slot)in H.
rewrite Zero in H;injection H as <-;inversion Valid as[|i xs (Positive & _) Rest];subst.
change(0<w2n(n2w 0:word 64)<w2n next)in Positive;change(0<0<w2n next)in Positive;lia. }
subst slots;unfold pool_balance in Balance;cbn[length N.of_nat]in Balance;rewrite N.add_0_r in Balance.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(-> & Root & _)|(Positive & root & tag & Routed)].
- change(w2n next=1)in Balance.
assert(E:next=n2w 1)by(rewrite <-(n2w_w2n next),Balance;reflexivity).
subst next;left;exact(conj Lay(conj Head Root)).
- assert(Ne:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Ne in Balance.
right;exists pos,next;split;[|exact(conj Range Balance)].
split;[exact(conj Lay Head)|exists root,live,tag;auto].
Qed.
Theorem instance_ready_without_free_nodes {F}(s:state 64 F)hp row:
reusable_instance_ready s hp row ->gas_cell s(table_address row)72=Word(n2w 0) ->instance_ready s hp row.
Proof.
intros(L & Width & Wide & Live) Zero;exact(conj L(conj Width(conj Wide(reusable_contents_without_free_nodes _ _ _ _ _ _ Live Zero)))).
Qed.
End Qz3398.

Module Qz3399.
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
Import Qz3397 Qzd6c Qz3398 Qzea1 Qz1e20.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).




Theorem warm_body_data (call z:S) dst actual v:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped call ->
has_word call(strlit "t")dst ->has_word call(strlit "key")actual ->has_word call(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,call)=(Some(panSem.Return v),z) ->P call ->
ordinary_warm_target call msg dst ->owned_query 20 owns actual ->P z.
Proof.
intros Sub Rec M D K V Eval Seed (Bind & Free) (Fit & Query).
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z None (Build_record_table 152 20 24 4) dst actual (n2w 1) v M Rec Sub ltac:(left;reflexivity) I Bind D K V Eval _ Seed).
intros R Inc ((Old & Cat) & Sep).
assert(Strong:forall hp row,heap_ptr_at call hp ->reusable_instance_ready call hp row ->table_address row=dst ->instance_ready call hp row).
{ intros hp row Ptr Ready Name;apply(instance_ready_without_free_nodes call hp row Ready);now rewrite Name. }
assert(Q:owned_query 20 R actual).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b & len & O & C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(registered_warm_insertion call z bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first dst actual (n2w 1)v R
(conj Old Cat) Sep
ltac:(apply Inc,Sub;left;left;left;left;auto) ltac:(apply Inc,Sub;left;left;right;auto)
ltac:(apply Inc,Sub;left;right;auto) Bind Strong Q M D K V Eval)as(((New & Catalog) & Ix) & _).
exact(conj(conj New Catalog) Ix).
Qed.
End Storage.
End Qz3399.

Module Qz339a.
Import Qz1e30 Qz1e2f.
Import Qz18c4 Qz1b0c Qzd68 Qz18bb Qza4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf2e Qzdf8 Qz46 Qzd8a Qz50 Qz1a3 Qz4b Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz18bf Qz18b7 Qz175c Qz18b4 Qzf0b Qz18be Qz1599 Qz67b Qz4c6 Qz4c8 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz1853 Qz13e7 Qz390 Qz2a5 Qz162 Qzc2d Qzc30 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Import Qz464 Qz2029 Qz3 Qz1a6e Qz6c6 Qz4c9 Qz2b8 Qzd8a Qz45f Qz17 Qz18c0 Qz2ff Qz7e Qz51 Qz466 Qz5 Qz93 Qz1a2.

Import extra.
Local Opaque evaluate guest_table.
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


Import Qz3393 Qz3392 Qz338a Qz18ca Qz329b Qz3385 Qz9ff.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Live R:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Definition dispatch_phase (en:S) (R:word 64->N->Prop) site f x :=
(R=owns /\dispatch_outer_site site f=true) \/
(exists key top mid,R=add_interval owns key top /\dispatch_buffer_site site f=true /\
reached dispatch_body en dispatch_copy_rest mid /\reached dispatch_copy_rest mid site x /\
has_word mid(strlit "daddr")key /\aligned 3 key /\w2n key+24<=w2n top /\copied_warm_header mid ev msg).
Theorem phased_dispatch_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(dispatch_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall gate,reached dispatch_body en dispatch_alloc gate ->P gate ->dispatch_warm_header gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase en R site f x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->calls_here site f args ->
reached dispatch_body en site x ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2 Initial))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses s t
Rec Reg Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k (strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->Live R t).
{ intros R Reg s t Ms ((Gr & Ix) & (Cold & Cache) & Fields) hp top i Hi AA AK A B Ptr Top Al Span Keys Dom Byte Keep L.
split.
- exact(registered_scan_message_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span (fun k I=>Keys k(or_intror I)) Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK (Keys _ (or_introl eq_refl)) _ Dom Byte Keep Cold Cache).
intros k [-> | ->];apply Keys;cbn;tauto.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp top i ev R (proj1 Gr) Reg
Ptr Top (proj1 Span) Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall (R:word 64->N->Prop) initial root extra mark,
R fence(w2n first-w2n fence) ->
reached dispatch_body en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase en R site f x) ->
(forall q,extra q=true ->preserves_phrase root initial (Live R) q) ->
site_invariant_check (fun q=>extra q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&mark q f)root=true ->
preserves_phrase root initial (Live R) root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(mapped_site_invariant_check root initial (Live R) _ _ root (path_mapped _ _ _ _ M Origin) Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound q Pure s t o (proj1 Ms)Run) Dom Byte Prior).
+ pose proof(proj1(proj1(proj1 Prior)))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:active_child s ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 M) Active Slot Link At Msg)as Named.
destruct(Qz18c2.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al (conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a _;exact(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))a).
-- unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1 Prior)))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite frame_slot_offset in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_frame_offset _ _ Frame)as(i & Inside & ->).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr _ Al (conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(store_above s t _ _ (ev+n2w i)%w scratchStart Ms (gas_address_eval s _ ev i SiteEv)
ltac:(rewrite frame_slot_offset by(destruct Cells;lia);pose proof(proj1 Rec);lia) Run a ltac:(lia)).
-- destruct(Qz18c2.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Frame v V)as(w & ->).
unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite frame_slot_offset in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Prior)))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx (arithmetic_reader_sound 8 f Reader vs body ls rt Lookup (set_locals ls(dec_clock x)) y o (proj1 Mx) Run) Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(quiet_call_finishes_as_return x y _ args body ls rt o (proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(alloc_call_frame x y args body ls rt ret (proj1 Mx) Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h (heap_next h nb) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Top (aligned_heap_next h nb)
ltac:(pose proof(Fit Max);lia) _ D B (fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m (ev+n2w 112)%w)Mem)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(dispatch_writer_classes f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx) Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top Al(conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Eq) Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(run_memory_cell body(set_locals ls(dec_clock x))a (proj1 Mx)
(below_frame_fee_footprint x _ _ _ _ _ ev a (proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
* exact(run_memory_cell body(set_locals ls(dec_clock x))(ev+n2w 112)%w (proj1 Mx)
(separated_fee_writes x _ _ _ _ _ ev _ (proj1 Mx)Cur (message_outside_fee_words ev Rec) Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
+ pose proof(entry_reached dispatch_body en site x f args body ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y (Phase site f x Visit0 Mark) Data NoCopy Here At Enter Run Good ltac:(lia) Cur
(Same x (set_locals ls(dec_clock x)) Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:preserves_phrase dispatch_body en P dispatch_alloc).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1 Prior)))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(dispatch_allocated_copy s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h (heap_next h(n2w 24)) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top (aligned_heap_next _ _) ltac:(lia) _ Dom Byte (fun a Bound _=>Words a (or_introl Bound)) _).
2:{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(mapped_preserved _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml (f_equal (@memory_globals _) End) (f_equal (@memaddrs _ _) End) (f_equal (@be _ _) End)).
set(top:=heap_next h(n2w 24))in *.
set(R:=add_interval owns h top).
assert(Expanded:runtime_tables_owning mid bs tx msg fence first R).
{ refine(reserved_tables_across_fresh_region s mid bs tx msg fence first h top owns _ _ (proj1(proj1(proj1 Prior))) Ptr Top (aligned_heap_next _ _) ltac:(lia)
(G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) Dom Byte (fun a Bound=>Words a(or_introl Bound))).
intros b len [Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as(((_ & Cat) & Sep) & Rest);exact(conj(conj(conj Expanded Cat) Sep)Rest). }
assert(Copied:copied_warm_header mid ev msg).
{ exact(allocated_warm_header s mid ev msg bs tx fence first h owns (proj1(proj1(proj1 Prior)))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached dispatch_copy_rest mid site x ->dispatch_buffer_site site f=true ->dispatch_phase en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid dispatch_copy_rest (fun _=>false) dispatch_buffer_site (or_introl Region) To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans) mid o last (reached_root _ _) Stage Tail Good)
as(((Rt & Cat) & Sep) & Rest).
exact(conj(conj(conj(runtime_table_restriction last bs tx msg fence first R owns (fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest). }
assert(Plan:preserves_phrase dispatch_body en P dispatch_body).
{ refine(Check owns en dispatch_body copy_leaf dispatch_outer_site Region (reached_root _ _) _ _ (proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z (reached_root _ _) Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.
End Qz339a.

Module Qz339b.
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



Theorem code_mark_data x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached Qz1d.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->P call ->P z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & _).
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some false) (Build_record_table 40 52 56 8) dst actual (n2w 1) v Mx Rec Sub
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(split;discriminate) Slot Dst Key Val Eval _ Seed).
intros R Inc Scan.
exact(proj1(owned_dispatch_code_set start x z _ ls rt _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len (Sub b len Own)) M At KeyAt En Eval Flow Scan)).
Qed.

Theorem address_mark_data x z field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped x ->
(field=Qz972.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->P call ->P z.
Proof.
intros Sub Rec M Cases (key & Name & Fit & Query) En call Eval Flow Seed.
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg in
scan call ->scan z).
{ intros R Inc scan ((Old & Cat) & Sep).
assert(Q:owned_query 20 R key).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b & len & O & C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(owned_dispatch_address_set x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len(Sub b len Own)) M Cases (ex_intro _ key(conj Name Q)) En Eval Flow
(conj(conj Old Cat)Sep))as(((New & Catalog) & Ix) & _).
exact(conj(conj New Catalog) Ix). }
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some false) (Build_record_table 8 20 24 32) dst actual (n2w 1) v M Rec Sub
ltac:(left;reflexivity) ltac:(split;discriminate) Slot D K V Eval Post Seed).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some true) account_index_table dst actual (n2w 1) v M Rec Sub
ltac:(apply in_or_app;right;now left) I Slot D K V Eval Post Seed).
Qed.

Theorem read_phase_query (en u a:S) q f args p ls rt tab:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=Word msg ->
ordinary_recipient_cells en msg bs ->dispatch_phase msg addresses ev en owns q f u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer f=true ->f<>strlit "compute_jumpdests" ->calls_here q f args ->
reached dispatch_body en q u ->Qz7e.entry_call u f args p ls rt ->
reached p(set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=Qz972.transaction_reads \/tab=block_reads) ->
exists key,has_word a(strlit "addr")key /\owned_query 20 owns key.
Proof.
intros M A Rec Link Cells [(_ & Outer)|(key & top & mid & Ext & Mark & Path & At & Word & Al & Size & _)] Sub Writer Other Here V Enter Inside Read.
- assert(Dom:memaddrs en(ev+n2w 112)%w)by(apply(scalar_frame_access en ev _ M Rec);[lia|reflexivity]).
pose proof(ordinary_creation_read_excluded en u ev msg bs q f args (proj1 M) A Dom Link Cells V Here)as Cold.
change(plain_dispatch_read q=false)in Cold;unfold dispatch_outer_site in Outer;rewrite Writer,Cold in Outer.
destruct(bool_decide(f=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
assert(Primary:recipient_call_mark q=true)by(destruct(recipient_call_mark q);auto;discriminate).
destruct(primary_dispatch_read_key en u a ev msg bs q f args p ls rt tab (proj1 M) A Dom Link Cells V Here Primary Enter Inside Read)
as(key & Named & Lo & Hi).
exists key;split;[exact Named|refine(low_address_query bs key owns _ Lo Hi)].
apply Sub;left;apply message_prefix_region.
- rewrite Ext;exists key;exact(copied_account_set_query mid u a q f args p ls rt key top addresses tab
(proj1(path_mapped _ _ _ _ M Path)) Al Size Word At Writer Mark Here Enter Inside Read).
Qed.

Theorem warm_phase_data (en u z:S) q args p ls rt o lower:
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
exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms
(f_equal (@globals _ _) Same) (f_equal (@memaddrs _ _)Same) (f_equal (@be _ _)Same)
(fun a _ _=>f_equal (fun m=>m a)(f_equal (@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec (path_mapped p call _ _ (path_mapped _ _ _ _ M V) Hit) T K Val Exec Old _ _).
+ assert(EvMid:active_child mid ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev Path));exact Active. }
exact(copied_warm_target_before_set mid u s q ev msg dst (proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot).
+ rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top addresses Al Size)].
Qed.
End Storage.
End Qz339b.

Module Qz339c.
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
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_data input ctxt s0 k lower after depth en (s t:S) r:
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
((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)).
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
End Qz339c.

Module Qz339d.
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
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem storage_data (s t:S):
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros M Rec Sub Early Tx G D B W (((Tables & Cat) & Ix) &
((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)) &
((Storage & bound & Hb & Acct) & Link & Src & Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & Bind & _ & Gr & _).
set(key:=block_key_address bs)in *;assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
assert(O:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Ord:storage_key_order bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
assert(Frame:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R).
{ exact(registered_scan_scratch_frame s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R key 52 M (conj Full Cat)
(or_intror(conj eq_refl(conj eq_refl Size))) Low ltac:(lia) (or_introl O) G D B W). }
destruct Frame as(New & NewCat).
split.
- split.
+ exact(conj(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New) NewCat).
+ refine(storage_key_index_separation s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix
Ord Size G D B W).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub Tables) Cat).
- split.
+ destruct Live0 as(h0 & H & Al & Cap & From & Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Span);intros;apply W;left;lia. }
assert(Cache:live_cache t w item).
{ exists h;split;[unfold heap_ptr_at;now rewrite G|].
refine(conj Al(conj Cap(conj From _))).
refine(cache_regions_frame s t h h w item Ready (N.le_refl _) ltac:(now rewrite G) D B _).
intros b len a Reg C;apply W;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg);[left|right];lia]. }
split.
* exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
* exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
+ split.
* split.
-- refine(carried_storage_before s t tx fence Storage D ltac:(now rewrite G) _);intros;apply W;right;lia.
-- exists bound;split;[unfold heap_ptr_at;now rewrite G|].
apply(creation_account_row_frame s t tx bound Acct D B).
++ unfold gas_cell;apply W;right;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
++ intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Bind Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++wm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Avoid).
assert(Same:q=r).
{ apply(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;apply W;destruct(Avoid _ _ _ _ O Seg);[right|left];lia.
* assert(Eq:forall a j,w2n tx<=w2n a ->w2n a+j<dimword 64 ->gas_cell t a j=gas_cell s a j).
{ intros;unfold gas_cell;apply W;right;rewrite frame_slot_offset by lia;lia. }
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite (Eq ev 112 ltac:(lia) ltac:(lia)),(Eq msg 16 ltac:(lia) ltac:(lia)),(Eq msg 32 ltac:(lia) ltac:(lia));auto.
Qed.

Definition read_set_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz7e.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem storage_data_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
read_set_sites lower body call ->
account_data_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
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
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
exact(storage_data en z M Rec Sub Early Tx G Dom B W Seed).
Qed.
End Storage.
End Qz339d.

Module Qz339e.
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


Import Qz3393 Qz3392 Qz338a Qz6de Qz4c6 Qz1a3 Qz31f Qz7f Qze5 Qzdb Qzde9 Qzdf8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
Qz7e.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow ((Gr & Ix) & (Cold & Cache) & Fields).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 Mx) Eval). }
destruct(bitmap_call_length x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 Mx) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
- refine(registered_scan_handler_field call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) _ D B W).
intros k [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k [-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(transfer_fields_message_write call z bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold gas_cell;apply Keep;right;lia.
Qed.
End Dispatch.
End Qz339e.

Module Qz339f.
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

Theorem transfer_fields_first (s en after:S) bs pl rows n bo arr tx log buf msg fence first packet stop h
frame sender target (owns:word 64->N->Prop):
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
cold_message_rows s bs tx fence ->storage_before s tx fence ->
gas_cell s msg 16=Word sender ->aligned 3 sender ->owns sender 24 ->
gas_cell s msg 32=Word target ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
table_heap_frame s en packet stop ->runtime_tables_owning en bs tx msg fence first owns ->
table_heap_frame en after h h ->gas_cell after frame 112=Word msg ->
transfer_fields after msg tx fence frame owns.
Proof.
intros (world & item & _ & _ & _ & _ & G) Cold Storage Sender Al Owned Dest Low High Sub Heap Tables HF Link.
pose proof(table_heap_before _ _ _ _ Heap)as Ptr.
assert(Rows:commit_rows s tx fence).
{ split;[exact Storage|exists packet;split;[exact Ptr|]].
exact(account_row_at_heap s bs tx msg fence first _ fence packet G Ptr
(warmed_creation_account_row s bs tx fence Cold)). }
pose proof(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)as Prefix.
pose proof(commit_rows_heap_frame s en bs tx msg fence first _ packet stop G (or_introl Prefix) Heap Rows)as Next.
split;[exact(commit_rows_heap_frame en after bs tx msg fence first owns h h Tables (Sub _ _ Prefix) HF Next)|].
pose proof G as(h0 & _ & _ & _ & P & _ & _ & _ & _ & _ & MG & FH & _).
pose proof(eq_trans(eq_sym P)Ptr)as E;injection E as ->.
pose proof Tables as(h1 & _ & _ & _ & P1 & _ & _ & BT & _ & _ & MF & F1 & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(eq_trans(eq_sym P1)(table_heap_before _ _ _ _ HF))as E1;injection E1 as ->.
assert(Keep:forall off,off<=32 ->gas_cell after msg off=gas_cell s msg off).
{ intros off Bound;unfold gas_cell;rewrite(table_older_words _ _ _ _ HF);[apply(table_older_words _ _ _ _ Heap)|];
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[exact Link|split].
- exists sender;rewrite Keep by lia;split;[exact Sender|].
pose proof(Fit sender 24 Owned);pose proof(w2n_lt h).
split;[lia|intros a(j & J & ->);exists sender,24;split;[exact Owned|]].
unfold contained_word;rewrite(query_cell_address sender 20 j)by lia.
apply aligned_w2n in Al;change(N.pow 2 3)with 8 in Al.
pose proof(N.div_mod(w2n sender)8 ltac:(lia))as Dh;rewrite Al in Dh.
pose proof(N.div_mod(w2n sender+j)8 ltac:(lia));pose proof(N.mod_lt(w2n sender+j)8 ltac:(lia));lia.
- exists target;rewrite Keep by lia;split;[exact Dest|].
pose proof(w2n_lt tx);split;[lia|intros a A].
destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf) tx target 20
ltac:(unfold sourceBase in Low;lia) High ltac:(lia) a A)as(b & len & R & C).
exists b,len;exact(conj(Sub b len(or_introl R))C).
Qed.

Lemma transfer_fields_same (s t:S) bs tx msg fence first frame owns (extra:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first extra ->extra(n2w 88)(w2n bs+80-88) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros Group Prefix Same Dom Byte (Rows & Link & Src & Dst).
pose proof(f_equal fst Same:memory t=memory s)as Mem.
pose proof(f_equal snd Same:globals t=globals s)as Gl.
pose proof Group as(h & _ & _ & _ & Ptr & A & Cap & _).
split.
- refine(commit_rows_heap_frame s t bs tx msg fence first extra h h Group Prefix _ Rows).
constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem].
- unfold gas_cell in *;rewrite Mem;auto.
Qed.
End Qz339f.

Module Qz33a0.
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
Import Qz239f Qz21be Qz21bc Qzd59 Qzdb Qz3 Qz2f5 Qz1176 Qz99a Qz1ebf Qz17 Qz7e Qz51 Qz1957 Qz1a51 Qz5 Qz1181 Qz96d Qz162 Qz889.
Import Qz2ff Qz22 Qzd62 Qz23e0 Qz23e1 Qz1a59 Qze5 Qz45b Qz60f Qz2ee Qz50 Qz31f Qz1a3 Qz1d Qzdf8 Qzd8a.
Import Qz23e2 Qz21e5 Qz21e7 Qz13ae Qz2a5 Qz1aab Qz1adc Qzde9 Qz46.
Import Qz23e3 Qzdff Qz467 Qz1b8e Qz1b33 Qz1c44 Qzd8b Qz13af Qz19d Qz12c7 Qz945 Qz944 Qz1247 Qz461.
Import Qz2de4 Qzf23 Qz2de1 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem linked_emitter_site input ctxt s0 k p z r child rec floor lower bs pl rows n bo arr tx log builder msg fence first (a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->frame_record child ->
scratchStart<=w2n floor ->fresh_logs_above p child floor ->
evaluate(prologue,p)=(r,z) ->lower<=clock z ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
linked_prologue_writer p lower child rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "emit_transfer_log").
Proof.
intros D start Root Fr Lo Fresh Run Time Protect site args x body ls rt v y Here At Enter Body Good Low Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u arg bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u arg bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root At))as C.
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args body ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(Fn:body=function_body guestFn_emit_transfer_log)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst body.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(linked_start_emitter input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b D M
(reached_trans _ _ _ _ _ _ Root Visit) Fr Lo F
(linked_frame_transfer x (set_locals ls(dec_clock x)) child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Prev) Body).
Qed.
End Qz33a0.

Module Qz33a1.
Import Qz3360 Qz333d Qz1cb6 Qz13e5 Qz13e7 Qz18a4 Qzd6b.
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
Import Qz239f Qz23e8 Qz260e Qz23e2 Qz25ff Qzd62 Qz319 Qz2f5 Qz1247 Qz437 Qz12c7 Qz436 Qze5 Qzd8a Qz22 Qz31a Qzd57 Qz43d Qz17 Qz4b3 Qz1b65 Qz2ee Qz19d Qz31f Qz7e Qz461 Qz3115 Qz3154 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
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
Import Qz239f Qz21e5 Qz21e7 Qz260e Qz23e3 Qz23e2 Qz23e5 Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qz46 Qze5 Qz13af Qzd8a Qz22 Qzd57 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz461 Qz51 Qz3115 Qz313b Qz3154 Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import Qzde9 Qz162 Qz4b.
Theorem cache_emit_frame input ctxt s0 k (x y:S) child floor rv hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
heap_ptr_at x hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
exists top,table_heap_frame x y hp top /\
(forall key,List.In key [strlit "ws";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals y)key=FLOOKUP(globals x)key).
Proof.
intros D start M Reach Fr Ev Lo Fresh Ptr Al Lim Run.
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Below.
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
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (function_body guestFn_emit_transfer_log,x) (proj1 Mx) Em _ _ Run)).
exists top;split.
- constructor;try assumption;apply All;cbn;tauto.
- intros name [<-|[<-|[<-|[]]]].
+ apply All;cbn;tauto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_emit_transfer_log,x) (proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_emit_transfer_log,x) (proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
Qed.
End Qz33a1.

Module Qz33a2.
Import Qz1f5b Qzd8b.
Import Qz1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1c4a Qz2b9 Qzeed Qz4c Qz46 Qz45b Qz2b2 Qzd8a Qz100d Qz946 Qz1a3 Qz968 Qz940 Qz150.
Import Qz1c4b Qz1b80 Qz16ba Qz4b3 Qz2f5 Qz352 Qz2b7 Qz1247.
Import Qz1b24 Qz46a Qz1a2 Qz1c49 Qz1ec8.
Import Qz2da.
Import Qzf53.
Import Qzdb Qz3 Qz2cb Qze5 Qz7f Qz1b89 Qz60f Qz2ee Qz1c48 Qz1ecd Qz19d Qz7e Qz50 Qz322 Qz350 Qz5 Qz1d Qz13b2 Qz949 Qz468 Qz1ece.
Import Qz1b29 Qz1b28 Qz463 Qz4b5 Qz38f Qz4ab Qz13ae Qz13af Qz6de Qz1b2a Qz3113 Qze59 Qz4c6 Qz17 Qz22 Qz2ff Qz31f Qz13b7.
Import Qzd8b Qzecc Qz1c9e.
Import Qz1b33 Qz4ac.
Import Base.
Import panLang.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.
Import Qz1aa4 Qz1ec7 Qzdb Qze5 Qz2e4 Qzd8a Qz2ee Qz1ec8 Qz1b33 Qz1c1 Qz12c7 Qz4ac Qz1ec9 Qz9b7 Qz51.
Import Parameters.
Import extra.
Import Qz12b5 Qz1177 Qzdf8.
Import Qz1ecd Qz1b2a Qz3113 Qz13b7.
Import Qz1c8b Qz1ecf Qz6c9 Qz6c8 Qz6c7 Qz12c7 Qz2b7 Qz6c4 Qz6c3 Qz6c6 Qz6c2 Qz64 Qz437.

Import Qz1ed0.
Import Qz1fed Qz949 Qz948.
Import Qz945 Qz1c47 Qz1b36 Qz1b32 Qz16c4 Qz2cb Qz468 Qz16b3 Qz944 Qzfcc Qz942 Qz2f4 Qz13b2 Qz1b35 Qz60f Qz865 Qz322 Qz350 Qz4ac Qz463.
Import Qz50 Qz946.
Import Qz13ae Qz100d.
Import Qz1b6c Qz1c49 Qz1c44 Qz467 Qz13af Qz46 Qz1b33 Qzd8a Qz17.
Import Qz1b24 Qz2da Qz2b2 Qz93e Qz4c Qz9ff Qzc.
Import Qz466 Qz461 Qz51 Qz2ee Qz4e0 Qz1d Qz7e Qz19d Qz5 Qz3 Qz31f Qz1a3 Qz45b Qz45f Qz4b3 Qz1b80 Qz1b89 Qze5 Qz2f5 Qz352.
Import Qz7f Qzecc Qzdb Qz1c9d.
Import Qz1fef Qz1ff6.
Import Qz16ba.
Import list.
Import Qz1b6e Qz4b3 Qz13a5 Qz13ab Qz16ae Qz1b6f Qz1b70 Qz1b71 Qz1b72 Qz1b74 Qz1b79 Qz1b7f Qz16c4 Qz16b3 Qz1698 Qz352 Qz2f5 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz1a3 Qz1242 Qz39b Qzfcc SiteEm.
Import Qz1b80 Qz1fef Qz1ff0 Qz1ff1 Qz1ff2 Qz1ff3 Qz1ff4.
Import Qz1b89 Qz46.
Import Qz1c48 Qz1c4a Qz1ff7 Qz1ff5 Qz1b33 Qz1ed0 Qz13b2 Qz13af.
Import Qz33a0 Qz2de1 Qz2df3 Qz9fd Qzd62.
Import Qz3238 Qz33a1 Qz3387 Qz1f46 Qz3363 Qz1c44 Qzd8b Qz1247 Qz45b Qzde9 Qz162 Qz4b Qz13e7 Qz312e Qz312f.
Import HostMemory.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem launched_cache_emitter input ctxt s0 k cut x en r fin ev rec (Reg:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start cut ->saved_pair_words Qz1d.entry_call start cut ->
payment_seeds start cut ->
cut<=clock x ->reached Qz1d.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz1d.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
(forall s,Reg s ->exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall s t hp top,mapped s ->table_heap_frame s t hp top ->
(forall key,List.In key [strlit "ws";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->
cache_prologue_writer Reg en cut (strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run Flow TimeFin Hp Heap.
destruct(Seeds cut (N.le_refl _))as(Setters & Auth & Raw & _).

assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P (setter_tables_next _ _ Setters) (proj1 Auth) Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(prepared_fresh_log_outcomes_exited input ctxt s0 k x cut D U P (setter_tables_next _ _ Setters) (proj1 Auth) Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
destruct(gas_cell en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->transfer_call_frame en cell).
{ intros cell Later.
destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(prologue_domains en fin ev msg r Even Ptr Run NoErr)as(D1 & D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _ (quiet_excludes_move_ether en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Raw x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:fresh_logs_above caller ev (rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame en caller ev _ Fr FreshEn).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k en caller site w cut D Site _ _ Hit (ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(path_code _ _ Ce _ _ Hit)as C.
assert(A:active_child caller ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(quiet_call_finishes_as_return caller y (strlit "emit_transfer_log") args body ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:body=function_body guestFn_emit_transfer_log)by(rewrite(Qz1247.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp & PtrH & Al & Cap).
destruct(cache_emit_frame input ctxt s0 k _ y ev (rec+n2w 16)%w rv hp D M Reach Fr A
ltac:(lia) F PtrH Al Cap Body)as(top & Framed & Names).
exact(Heap _ _ hp top (path_mapped _ _ _ _ M Reach) Framed Names Init).
Qed.
End Qz33a2.

Module Qz33a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1 Qz46 Qze5 Qzd8a Qz17 Qz158b Qz38f Qz60f Qze01 Qz7e Qz1a73 Qz1957 Qzf0b Qz1d Qz162 Qz189c.
Open Scope N_scope.
Local Opaque evaluate.

Theorem payment_matched_handler {F}(start h t:state 64 F) lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns fence (w2n first-w2n fence) ->
runtime_tables_owning h bs tx msg fence first owns ->
caller_table_links h ->caller_table_links t.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat.
destruct(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof Heat as(hp & old & fresh & warm & Ptr & Al & High & _ & _ & Low & MsgEnd & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(payment_links_interval h t bs tx msg fence first hp hp owns fence (w2n first-w2n fence)
Heat Ptr Top (N.le_refl _) (N.le_refl _) (or_introl Region) _ _ Dom Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;apply Words.
+ change(w2n hp<=scratchStart)in High;lia.
+ intros ->;rewrite frame_slot_offset in Off by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz33a3.

Module Qz33a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzd6b Qz18a0 Qz13e7 Qzd62 Qzdb Qz1 Qzd68 Qz1757 Qz17 Qz4d6 Qz2a3 Qz3a5 Qz2ff Qz7e Qz50 Qz3299 Qz18a9 Qz18a3 Qzd77 Qzf0b Qzde9 Qz189c Qz1551 Qz18a8 Qz1559.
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
End Qz33a4.

Module Qz33a5.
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
Import Qz260e Qz13e7 Qzd95 Qzdb Qz2f5 Qz1 Qzd68 Qz1757 Qz797 Qz4be Qz191 Qz17 Qz4d6 Qz4b8 Qz4d2 Qz4d5 Qz3a5 Qzd87 Qz7e Qz50 Qzd77 Qzf0b Qz5 Qz162 Qzde9 Qz1c8 Qz1551 Qz4b Qzdcf Qz1000 Qz1558 Qz18a8.
Open Scope N_scope.
Lemma payment_alloc_keys:forall k,List.In k storage_globals ->alloc_key k.
Proof.
assert(K:List.forallb(fun k=>List.forallb(Qz2f5.entry_ok k in_alloc)(functions guestAst))storage_globals=true)
by(vm_compute;reflexivity).
rewrite List.forallb_forall in K;exact K.
Qed.
Local Opaque evaluate guest_table.

Theorem payment_registered_route {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=Word ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route last stop,
reached message_wrapper s route_site route /\evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word route(strlit "msg")msg /\gas_cell route msg 24=Word ptr /\
has_word route(strlit "out")packet /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
table_heap_frame s route packet stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\runtime_tables_owning route bs tx msg fence first(add_interval owns packet stop) /\
runtime_registered_packet route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E)).
injection Ret as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H).
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(reached_domain _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
split;[intros key H;exact(prefix_keeps_key key(payment_alloc_keys key H) s route route_site packet fp sp C Arena Ordered Steps)|].
exact(wrapper_prefix_registered s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End Qz33a5.

Module Qz33a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qzd6b Qz18a0 Qz13e7 Qzd62 Qzdb Qz1 Qzd68 Qz1757 Qz17 Qz4d6 Qz2a3 Qz3a5 Qz2ff Qz7e Qz9ff Qz50 Qz3299 Qz33a4 Qz18a9 Qz18be Qzd77 Qz19b Qz1a3 Qzf0b Qz1d Qz162 Qzde9 Qz189c Qz1551 Qz18bd.
Import Qz33a5 Qz260e.
Open Scope N_scope.

Section Wrapper.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_process_links (entry:state 64 F) msg tx log buf dir floor fence first (regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1d.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->registered mid ->caller_table_links en ->caller_table_links mid.

Definition payment_creation_links (entry:state 64 F) msg tx log buf dir floor fence first (regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1d.entry_call start route_site route ->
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
mapped start ->reached Qz1d.entry_call start invoke_message site ->
Qz7e.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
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
assert(Visit:reached Qz1d.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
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
End Qz33a6.

Module Qz33a7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a0 Qz13e7 Qzdb Qze89 Qz1 Qzd68 Qz1757 Qz22 Qz18b4 Qz17 Qz9e0 Qz18c6 Qz1e1f Qz2ff Qz60f Qz1573 Qz7e Qz33a6 Qz1a73 Qz18a4 Qz18a9 Qz1e19 Qz175c Qz18be Qz1e18 Qz4b9 Qz1a3 Qzf0b Qz1d Qz9df Qz162 Qzde9 Qz1e20 Qz189c Qz1852.
Open Scope N_scope.

Definition payment_child_context {F}(after:state 64 F) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns :=
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation after msg) /\
w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg /\(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) /\
ordinary_recipient_cells after msg bs /\bounded_warm_target after msg stop.

Definition payment_open_tail {F}(start:state 64 F) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) :=
forall after last frame packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
payment_child_context after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->
registered last ->caller_table_links after ->caller_table_links last.

Theorem payment_open_links input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall site ls msg tx log buf dir floor fence first base watch,
(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->warmed_message_tables site msg fence first ->ordinary_recipient_cells site msg bs ->

payment_open_tail start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->
payment_process_links start lower bo arr pl rows n bs ws (set_locals ls(dec_clock site)) msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch ArrTx Seed Warm Recipient Tail en mid frame packet stop owns registered
Origin Root Run Cut Name MsgEnd Span Prefix SavedKeys (Group & Catalog) Final Links.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(process_heap_after_open input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia) Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower process_child_tail after msg packet).
{ destruct Origin as(originSite & originLs & ret & R & E & V & T & Local & Heap & To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(registered_table_heap_frame en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog) PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(AfterLinks:caller_table_links after).
{ destruct Frame as[H T A S B G Dom Byte Keep].
refine(payment_links_packet en after bs tx msg fence first hp hp owns hp 0 Group H T
(N.le_refl _) ltac:(lia) (or_intror eq_refl) B G Dom Byte _ Links).
intros x Bound _;exact(Keep x Bound). }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Prefix;constructor;assumption).
assert(Names2:forall key,List.In key [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key [<-|[<-|[]]];apply Keys;cbn;tauto. }
destruct(wrapper_scan_after_open site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns
Seed Warm SiteFrame Frame (fun key I=>SavedKeys key (or_intror(or_intror I))) Names2 (proj1 After) PacketOwned)as(Scan & Pl & Bo).
pose proof(ordinary_recipient_cells_frame site en msg bs packet stop Recipient SiteFrame MsgEnd)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold heap_ptr_at in HpStop,Before;rewrite HpStop in Before;injection Before as <-.
pose proof(ordinary_recipient_cells_frame en after msg bs stop stop InEn Frame ltac:(lia))as InAfter.
pose proof(warmed_free_head site msg fence first packet Warm (table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(bounded_warm_target_frame site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(bounded_warm_target_frame en after msg stop stop EntryHead Frame)as AfterHead.
apply(caller_table_links_frame last mid Exit).
refine(Tail after last frame packet stop OriginAfter
(reached_trans _ _ _ _ _ _ Root Visit) Exec Time Cur Child Named Layout Saved Link
(Handles(runtime_access_handles en bs tx msg fence first owns Group)) MsgEnd Span After (conj Scan(conj Pl(conj Bo(conj ArrTx(conj InAfter AfterHead))))) _ AfterLinks).
exact(registered_message_frame mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Exit) Final).
Qed.
End Qz33a7.

Module Qz33a8.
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

Lemma allocation_active (s:S) bs tx msg fence first (small owns:word 64->N->Prop):
message_tables_owning s bs tx msg fence first owns ->
(forall b len,small b len ->owns b len) ->
message_tables_owning s bs tx msg fence first small.
Proof.
intros (h & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds) Cover.
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros b len R;exact(Bounds b len(Cover b len R))]].
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R & Sep);split;[exact R|].
intros b len c k Own;exact(Sep b len c k(Cover b len Own)).
Qed.

(* Keep the original array gap when the cache was relocated in a
   previous transaction. The new output packet is allocated above it. *)
Theorem packet_cache_seed (start s en:S) bs pl rows n bo arr tx log buf msg fence first packet stop owns:
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start s bs arr ->
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->
FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start en bs arr tx msg fence first packet /\
creation_cache en bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros (world & item & Gaps & Place & Live & Journal & Group)
(h & w & q & Hw & Work & W & _ & Gap) Tables Cover Heap Span Key.
destruct Live as(hp & H & A & Cap & Low & Ready).
pose proof Ready as(Name & (_ & Slot) & _ & _ & R).
destruct W as(Name0 & (_ & Slot0) & _ & _ & R0).
rewrite Name in Name0;injection Name0 as <-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(reusable_address_unique s hp h item q (fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ R0)Addr).
subst q.
pose proof(message_recover_ownership s bs pl rows n bo arr tx log _ msg fence first _
(allocation_active s bs tx msg fence first _ owns Tables Cover) Group)as Protected.
pose proof Heap as[Before After Align Bounds Bs Ts D B Keep].
unfold heap_ptr_at in Before,H;rewrite Before in H;injection H as <-.
pose proof Tables as(top & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr;rewrite Before in Ptr;injection Ptr as <-.
destruct(placed_cache_frame s en packet stop packet bs world item Heap (N.le_refl _) Key Ready Place ltac:(lia))as(_ & NewPlace).
assert(NewLive:live_cache en world item).
{ exists stop;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame s en packet stop world item Ready (proj1 Bounds) Key D B _).
intros b len a Reg Cell;apply Keep;pose proof(cache_regions_fit s packet world item Low Ready b len Reg);unfold contained_word in Cell;lia. }
set(base:=cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop base Protected Before After Align
ltac:(lia) Bs Ts D B Keep)as More.
split.
- exists world,item,(add_interval base packet stop),(w2n stop-w2n packet).
split;[exact(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))|].
split;[intros b len Seg;exact(proj2(proj2(Gaps b len Seg)))|].
refine(conj (or_intror(conj eq_refl eq_refl))(conj _ (conj Work(conj NewPlace(conj NewLive(conj _ (conj _
(seed_owned_runtime_tables en bs tx msg fence first _ More)))))))).
+ lia.
+ intros b len Seg;destruct(Gap b len Seg)as[L|[L _]];auto.
+ intros b len Seg Late;split;[|exact(or_introl(or_intror(or_intror Seg)))].
left;exact(proj2(proj2(cache_regions_fit s packet world item Low Ready b len(or_intror Seg)))).
- exists world,item;refine(conj Gaps(conj NewPlace(conj NewLive(conj Journal _)))).
apply seed_owned_runtime_tables.
exact(allocation_active en bs tx msg fence first base _ More
(fun b len Own=>or_introl Own)).
Qed.


Import Qz1aa7.
Lemma creation_cache_frame (x y:S) bs pl rows n bo arr tx log buf msg fence first:
state_frame y=state_frame x ->
creation_cache x bs pl rows n bo arr tx log buf msg fence first ->
creation_cache y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Frame (world & item & Gaps & Place & Live & Journal & Group).
exists world,item;refine(conj Gaps(conj _(conj _(conj Journal
(owning_state_frame x y bs tx msg fence first _ Frame Group))))).
- change(cache_placed(state_frame y)world bs);rewrite Frame;exact Place.
- exact(live_cache_same x y world item Live (f_equal (fun s=>(memory s,globals s)) Frame)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame)).
Qed.

Lemma allocation_heap_frame (s x y:S) packet stop:
table_heap_frame s x packet stop ->state_frame y=state_frame x ->
table_heap_frame s y packet stop.
Proof.
intros H E;destruct H;constructor;try assumption.
all:match goal with |- ?Z => let app := eval pattern y in Z in lazymatch app with ?P _ => change(P(state_frame y));rewrite E;assumption end end.
Qed.
End Qz33a8.

Module Qz33a9.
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
(forall k,List.In k (strlit "ws"::startup_catalog_keys) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma cache_start_from_prologue (s t:S) ev rec ret:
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
intros k [<-|K].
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
End Qz33a9.

Module Qz33aa.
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
Local Definition handler_cache_keys:=map strlit ["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_cache_return (start h t:S) lower child msg rv bs arr tx fence first packet:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run
(world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables).
destruct(matched_handler_footprint start h t lower child msg rv handler_cache_keys handler_cache_keys_ok
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory h a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite frame_slot_offset in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame h t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame h t hp hp world item Ready (N.le_refl _) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Reg Cell;pose proof(cache_regions_fit h hp world item Low Ready b len Reg)as Fit.
unfold contained_word in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold segment_apart in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(runtime_message_field_frame h t bs tx msg fence first owns hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia)
Tables Region Ptr Top A (conj(N.le_refl _)Cap) _ Dom Byte Keep).
intros k [-> | ->];apply Keys;cbn;tauto.
Qed.
End Qz33aa.

Module Qz33ab.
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

Lemma child_cache_same (s t:S):
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
live_child_cache s ->live_child_cache t.
Proof.
intros Owned Room Ms Eq Dom Byte ((Group & Cat) & Cold & Cache).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split.
- refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat) Owned Room Fr _ _);now rewrite Gl.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr ltac:(now rewrite Gl) Cold Cache).
Qed.

Lemma live_child_older:
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k (strlit "ws"::startup_catalog_keys) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->live_child_cache x ->live_child_cache y.
Proof.
intros Owned Room x y M Dom Byte Keys Mem ((Group & Cat) & Cold & Cache).
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame x y hp hp).
{ constructor;try assumption.
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)High).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Mem;change(w2n hp<=scratchStart)in High;lia. }
split.
- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M
(conj Group Cat) Owned Room Fr _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr
(Keys _ (or_introl eq_refl)) Cold Cache).
Qed.

Lemma fields_same (s t:S) frame:
live_child_cache s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros(_ & (world & item & _ & _ & _ & _ & Group) & _).
exact(transfer_fields_same s t bs tx msg fence first frame owns _ Group
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _))).
Qed.

Definition prepared_cache_sites (post:S) (frame:word 64):=
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Done finish).

Lemma live_child_frame (x y:S):
state_frame y=state_frame x ->live_child_cache x -> live_child_cache y.
Proof.
intros Frame (Reg & Cold & Cache).
exact(conj(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Reg)
(conj(creation_cache_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Frame Cold)
(process_exit_frame start x y _ _ _ _ _ _ _ Frame Cache))).
Qed.

Theorem prepared_post_return (Post:S->Prop) input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz1d.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->Post last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev (Reg & Cold & Cache) Fields PostFrame DriveSite.
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(rewrite Eq;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
pose proof(registered_prepared_driver input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)
D)as Step.
rewrite <-Eq in Step.
destruct(Step U' P' Root Cut Active Reg Owned Room Ev)
as(launch & en & mid & rv & head & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & Link & Geometry & Quiet).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells)) Cold Cache)as(CL & PL).
assert(Initial:live_child_cache en).
{ exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL))). }
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as AtStart.
pose proof(reached_trans _ _ _ _ _ _ Visit Head)as AtHead.
assert(Time:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ AtStart)as A;rewrite Ev,InitRun in A;cbn[snd]in A;lia. }
apply(PostFrame finish last Fend).
apply(DriveSite head finish out AtHead Drive T).
destruct(classic(quiet_system_message en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof(proj1 RegEn)as(hp & os & fs & ws0 & Ptr & Align & High & _).
destruct(quiet_start_heap_frame en mid frame rec rv hp (strlit "ws"::startup_catalog_keys)
ltac:(vm_compute;reflexivity) ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp hp bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _ (or_introl eq_refl)) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
exact(conj(proj1(Quiet Silent))(conj(creation_cache_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ Fh Cm)
(process_exit_frame start mid head _ _ _ _ _ _ _ Fh Pm))).
- apply(live_child_frame mid head Fh).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
refine(cache_start_from_prologue live_child_cache live_child_frame (live_child_older Owned Room)
en mid frame rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
intros u z r Site Same Body Finished.
pose proof(reached_return_time _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame en u Same Initial)as LiveU.
assert(ActiveU:active_child u frame).
{ unfold active_child;rewrite(f_equal (@globals 64 _) Same:globals u=globals en);exact EvEn. }
assert(Slot:gas_cell u frame 112=gas_cell post frame 112).
{ exact(eq_trans(f_equal(fun z=>gas_cell z frame 112)Same)Link). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
post launch u h frame (conj Reg(conj Cold Cache)) HF (eq_trans Same In) Slot Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u frame lower (path_mapped _ _ _ _ Me Site) ActiveU Fr LiveU Inputs)as Reads.
assert(O:wrapper_packet_origin start lower prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Earlier (reached_trans _ _ _ _ _ _ AtStart Site)))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u lower D Eq U P (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site) O
(fun z0 R=>JournalAt z0 (reached_trans _ _ _ _ _ _ AtStart (reached_trans _ _ _ _ _ _ Site R)))
Geo (path_mapped _ _ _ _ Me Site) Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u frame lower D)as StepDispatch.
rewrite <-Eq in StepDispatch.
pose proof(StepDispatch (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site)
ActiveU Fr ltac:(lia) ArrLo)as Dispatch.
refine(cache_prologue_from_writers live_child_cache u z r lower _ (path_mapped _ _ _ _ Me Site)
LiveU Body Finished ltac:(lia) (conj Move(conj Dispatch _))).
+ intros x y Mx (Gl & Dom & Byte & Words).
refine(live_child_older Owned Room x y Mx Dom Byte _ Words).
intros;now rewrite Gl.
+ assert(Tlaunch:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Visit)as A;rewrite Ev in A.
destruct(evaluate(process_launch_tail,launch))as[rr zz]eqn:E;cbn[snd]in A;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Evx:FLOOKUP(globals launch)(strlit "ev")=Some(ValWord frame))by(rewrite <-(f_equal (@globals 64 _) In:globals en=globals launch);exact EvEn).
assert(Curx:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-(f_equal (@globals 64 _) In:globals en=globals launch);exact Name).
pose proof(launched_cache_emitter input ctxt s0 k lower launch u r z frame rec live_child_cache D)as Emit.
rewrite <-Eq in Emit.
refine(Emit U P Seeds Tlaunch (reached_trans _ _ _ _ _ _ Root Visit) Evx Curx
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site) (eq_trans Same In)
Body Finished ltac:(lia) _ _).
* intros y ((Group & _) & _).
destruct Group as(hp & os & fs & ws0 & Ptr & Align & High & _);exists hp;auto.
* intros x y hp top Mx Framed Keys (Registered & ColdX & CacheX).
split.
-- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mx Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
-- exact(packet_cache_open start x y hp top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _ (or_introl eq_refl)) ColdX CacheX).
Qed.

Theorem prepared_cache_return input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz1d.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->prepared_cache_sites post frame ->Done last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields Sites.
exact(prepared_post_return (fun x=>Done x) input ctxt s0 k post last frame
D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields
(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet) Sites).
Qed.

Definition prepared_data (s:S) frame (raised:bool):=
live_child_cache s /\(raised=false ->transfer_fields s msg tx fence frame owns).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet) msg fence first owns /\index_message_separation s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,add_interval
(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len).
Definition depth_cache_sites (after:S) (frame:word 64):=
(forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz7e.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->Data frame y) /\
(forall depth en,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body en ->
active_child en frame ->Data frame en ->
ordinary_recipient_cells en msg bs /\
forall gate,reached dispatch_body en dispatch_alloc gate ->Data frame gate ->dispatch_warm_header gate frame msg).

Lemma depth_cache_return input ctxt s0 k (after depth finish:S) frame raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1d.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->active_child after frame ->mapped depth ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
evaluate(depth_prepare,depth)=(preparation_outcome raised v,finish) ->
lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->
owns fence(w2n first-w2n fence) ->Scan depth ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->
depth_cache_sites after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq Body Time L F Region Scan0 Order (Auth & Plain).
pose proof(proj1 Layout)as Rec.
assert(Ev:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 M);
apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
assert(Flow:finish_or_error(preparation_outcome raised v))by(destruct raised;reflexivity).
enough(End:Data frame finish).
{ destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns finish End)
as(G & Fields);exact(conj G(fun _=>Fields)). }
refine(depth_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
depth finish _ M Ev Rec Cells (conj Scan0(conj (proj2 L) F)) Region Body Flow Time _).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:active_child call frame).
{ unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare depth site x (proj1 M)depth_keeps_active Visit));exact Ev. }
unfold depth_helper in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te & Env & Zero).
pose proof(empty_depth_no_delegation depth x frame msg te site (proj1 M) Ev Dom (proj1(proj2 F)) Env Zero Visit)as Bad.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(entry_reached depth_prepare depth site x _ args dispatch_body ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur Data0)as(Recipient & Warm).
refine(phased_dispatch_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
call y o (path_mapped _ _ _ _ M Entry) Cur Rec Cells Data0 Region Eval Good Cut
Warm _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,add_interval (message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len)
by(intros b len O;exact(Inc b len (Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r (path_mapped _ _ _ _ M Entry) (Order call Entry) RegionR V H E Run Valid Init).
+ pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(entry_reached depth_prepare depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf) Writer NotCopy Other H E Run Valid Bound
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Sub)) Rec RegionR Init
(storage_data_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower process_child_tail after p sub Decls Begin Origin (reached_trans _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub) Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(entry_reached dispatch_body call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(reached_trans _ _ _ _ _ _ FromCall Inside) CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA (or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec (proj1(proj2(proj2(proj2 Data0)))) Recipient Phase CoverR Writer Other H V E Inside (or_intror eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qz972.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qz972.transaction_reads
Mc Cur Rec (proj1(proj2(proj2(proj2 Data0)))) Recipient Phase CoverR Writer Other H V E Inside (or_introl eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(declaration_domain guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0 (reached_trans _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ M Leaf)) Writer E Inside).
Qed.

Definition child_cache_sites (after last:S) (frame:word 64):=
depth_cache_sites after frame /\
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->prepared_cache_sites post frame) /\
(forall handler done,reached process_child_tail after prep_handler handler ->
evaluate(prep_handler,handler)=(Some(panSem.Return(ValWord frame)),done) ->
lower<=clock done ->has_word handler(strlit "msg")msg ->active_child handler frame ->
saved_reservoir after handler msg ->~snapshot_matches handler ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->live_child_cache handler ->
forall depth finish v,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
mapped depth ->active_child depth frame ->frame_record frame ->handler_frame_cells frame ->
Data frame depth ->evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
lower<=clock finish ->state_frame handler=state_frame finish ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->Done done).

Theorem child_cache_return input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall z,reached process_child_tail after (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz1d.entry_call start process_child_tail after ->opened_child_layout after frame ->gas_cell after frame 112=Word msg ->
mapped after ->has_word after(strlit "msg")msg ->active_child after frame ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan after ->Covered ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->child_cache_sites after last frame ->Done last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Region ScanInit Cover Early AB BT (DepthSite & PreparedSites & HandlerSite).
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->Done last).
{ intros post To Ev Ac Live Inputs.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_cache_return input ctxt s0 k post last frame D Init U P Seeds Geo O (fun z R=>JournalAt z (reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live Inputs (PreparedSites post To Ev Ac Live)). }
destruct(saved_child_preparation_path after last (ValWord frame)msg(proj1 Ma) Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold active_child;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(child_cache_same after post Owned Room Ma Same (reached_domain _ _ _ _ At)
(Qzdf8.reached_byte_order _ _ _ _ At) Initial).
+ exact(fields_same after post frame Initial Same (reached_domain _ _ _ _ At)
(Qzdf8.reached_byte_order _ _ _ _ At) Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qzdf8.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(reached_return_time _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w).
{ intros en Hit.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
refine(opened_slot_order_at_dispatch start after depth en lower frame _ M0 _ Up Pp
(reached_trans _ _ _ _ _ _ Root Prep) _ Layout0 To Eq Hit _).
- rewrite Init;exact(Qz437.declaration_base _ _ _ D).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_ & High & _);change(w2n frame+280<=2965299200)in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(BA:w2n bs+80<=w2n arr+128)by(unfold creation_journal_bounds in Geo;lia).
pose proof(depth_cache_return input ctxt s0 k after depth finish frame raised v D Init Root Origin Cover Early (proj1(proj2(proj2(proj2 Geo)))) U P BA (proj2(proj2(proj2(proj2 Geo)))) AB BT Layout0 Active Md Depth Eq Body ltac:(lia)
(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same after depth frame Initial Eq Dom Byte Fields) Region
(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq) Dom Byte Region ScanInit) Order DepthSite)as(Gf & Ff).
assert(Live:active_child finish frame).
{ unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
pose proof(reached_return_time _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(process_exit_frame start done last bs arr tx msg fence first packet End).
assert(N:has_word handler(strlit "msg")msg)by(unfold has_word;rewrite Msg;exact Named).
assert(L:active_child handler frame)by(unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame finish handler Same Gf)as Current.
destruct(classic(snapshot_matches handler))as[Yes|No].
* destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
refine(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M _ Up Sp (reached_trans _ _ _ _ _ _ Root Entry) _ Rec L N Yes Handler (proj2(proj2 Current))).
-- rewrite Init;exact(declaration_base _ _ _ D).
-- pose proof(evaluate_clock _ _ _ _ Handler);lia.
* assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact Active|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
refine(HandlerSite handler done Entry Handler ltac:(lia) N L SavedBank No Auth Current depth finish v
Depth Eq Md _ Rec _ _ Body ltac:(lia) Same Order).
-- unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
-- apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity].
-- exact(conj(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq) Dom Byte Region ScanInit)
(conj(proj2(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial))
(fields_same after depth frame Initial Eq Dom Byte Fields))).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold active_child;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(child_cache_same finish post Owned Room (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qzdf8.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
refine(fields_same finish post frame Gf Same _ _ (Ff eq_refl)).
-- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qzdf8.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Qz33ab.

Module Qz33ac.
Import Qz2ff.
Import Qz31f.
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
Import Qz1 Qz1bf Qz45b Qz45f Qz17 Qz90 Qz10 Qz1911 Qzef9 Qz7e Qz9ff Qz50 Qz301f Qz18a4 Qz1919 Qz5 Qzed5 Qzc Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2094 Qz12c7 Qz3020 Qz3021 Qz3001 Qz2f8b.
Import asm.
Import extra.

(* Reflect the exact call and operand expressions. Only LOG takes an argument. *)
Definition writer_callee (n:N):funname*list(exp 64):=
match n with
|49=>(strlit "op_balance",[]) |59=>(strlit "op_extcodesize",[])
|60=>(strlit "op_extcodecopy",[]) |63=>(strlit "op_extcodehash",[])
|71=>(strlit "op_selfbalance",[]) |84=>(strlit "op_sload",[])
|85=>(strlit "op_sstore",[]) |93=>(strlit "op_tstore",[])
|240=>(strlit "op_create",[]) |241=>(strlit "op_call",[])
|242=>(strlit "op_callcode",[]) |244=>(strlit "op_delegatecall",[])
|245=>(strlit "op_create2",[]) |250=>(strlit "op_staticcall",[])
|255=>(strlit "op_selfdestruct",[])
|_=>(strlit "op_log",[Op asm.Sub [Var Local (strlit "op");panLang.Const(n2w 160)]])
end.

Definition routed_writer (n:N):option(funname*list(exp 64)):=
match dispatch_route(n2w n)dispatcher with
|Some(_,Some(Seq (panLang.Call(Some(None,None)) f args)(panLang.Return _)))=>Some(f,args)
|_=>None end.
Example writer_routes:map routed_writer packet_writers=map (fun n=>Some(writer_callee n))packet_writers.
Proof. vm_compute;reflexivity. Qed.

Lemma writer_route n:List.In n packet_writers ->routed_writer n=Some(writer_callee n).
Proof.
generalize writer_routes;generalize packet_writers as xs.
induction xs as[|a xs IH];[contradiction|].
cbn[map];intros Eq [<-|In];injection Eq as Head Tail;[exact Head|exact(IH Tail In)].
Qed.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let L:=fun s:state 64 F=> (registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s) /\driver_stack_placed s.

Definition payment_handler (s:state 64 F)(byte:word 8) lower:=
let entry:=dispatch_entry s(w2w byte) in
let '(f,args):=writer_callee(w2n byte) in
forall ls rt r z,Qz7e.entry_call entry f args (ep_bodyof f) ls rt ->
let call:=set_locals ls(dec_clock entry) in
reached frame_dispatch_call s (ep_bodyof f) call ->
evaluate(ep_bodyof f,call)=(r,z) ->finish_or_error r ->lower<=clock z ->L call ->L z.

Lemma handler_leaf s byte lower:
mapped s ->List.In(w2n byte)packet_writers ->payment_handler s byte lower ->
payment_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s byte lower.
Proof.
intros M In Body;unfold payment_opcode_leaf;cbv zeta;set(entry:=dispatch_entry s(w2w byte));intros steps dest fn args ret Route At res z E Flow Cut Live.
pose proof(writer_route _ In)as W.
unfold routed_writer in W;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in W.
rewrite Route in W;destruct dest as[[[d|][h|]]|];try discriminate W.
injection W as W;unfold payment_handler in Body;rewrite <-W in Body;fold entry in Body.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look in E;[|injection E as <- <-;contradiction].
destruct(clock entry=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call entry fn args b ls rt)by(exists vs;auto).
pose proof(ep_entry_body _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) Enter)as Name;subst b.
set(call:=set_locals ls(dec_clock entry)).
assert(Here:reached frame_dispatch_call s (ep_bodyof fn) call)
by(exact(entry_reached _ _ _ _ _ _ _ _ _ At (conj eq_refl eq_refl) Enter)).
assert(Start:L call)by(exact(payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns entry call eq_refl Live)).
fold call in E;destruct(evaluate(ep_bodyof fn,call))as[[out|]u]eqn:B in E;[destruct out as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|injection E as <- <-].
eapply (payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B I Cut Start)].
- injection E as <- <-.
eapply (payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B Flow Cut Start)].
Qed.
End Driver.
End Qz33ac.

Module Qz33ad.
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
Import Qz21c2 Qz1cba Qz1f40 Qz21b1 Qzd62 Qz1a85 Qz1f52 Qz50 Qz2e71 Qz30f3 Qz30ef Qz313c Qz1b90 Qz162.
Open Scope N_scope.


Import Qz313d Qz329b Qz3385 Qz3380 Qz1eef Qz1a59 Qzf0b Qz9fd Qz67b Qz9ec Qzd57 Qz18bb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz31dd Qz313e Qz3115 Qz2640.
Lemma ordinary_pin_return (start a b:S) bs pl rows n bo arr tx log buf msg fence first packet:
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first ->
preserves_regions a b bs tx msg fence first ->
creation_cache a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
creation_cache b bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros (ws & kb & X & Bundle & Keep) Pass
(world & item & Loc & _ & Live & Journal & Group)
(u & q & owns & bytes & Fence & Gap & Owned & Size & Work & _ & L & Clear & Other & Tables).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b (Keep stamp Pin))
as((_ & next & addr & rows0 & (Place & Prefix) & _) & New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws (fst stamp) u q At L)as(-> & ->).
destruct(Pass _ Group)as(more & T & Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal
(runtime_subset b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide & R & Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other
(runtime_subset b bs tx msg fence first _ _ R Sub)))))))))).
Qed.
End Qz33ad.

Module Qz33ae.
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
Import Qz242d Qzdb Qz2f77 Qz2f74 Qz2f13 Qz437 Qz13ce Qz17c2 Qz436 Qz1bf Qze5 Qz113c Qz22 Qz1ba9 Qz1192 Qz1c94 Qz1c95 Qz400 Qz2ed3 Qz1f24 Qz17 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz2f88 Qz2fdc Qz1a3 Qz5 Qz1181 Qz1d Qz1175 Qz1173 Qz889 Qz5f Qz2324 Qz1cad Qz2f73 Qz22b1 Qz1 Qz45f Qz2fdf Qz2fc5 Qz2f3f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2f72 Qz2f74 Qz2f73 Qz2f71 Qz1175 Qz1173 Qz889 Qz198 Qz1f27 Qz62f Qz113c Qzd8a.
Import Qz2f77 Qz1181.
Import Qz2f6b Qz2330 Qz2f78 Qz2f79 Qz2f4a Qz1cad.
Import Qz2f6d Qz2f6a Qz2f40 Qz2fcf Qz2fc8 Qz2f5c Qz2eea Qz2ee8 Qz2ef5 Qz2f53 Qz2f00 Qz2f4f Qz2f45 Qz2eee Qz2eff Qz2f0e Qz2f52 Qz2f47.
(* The writer induction has a reached handler, but no continuing next
   iteration. Recover the pointer facts from this dispatch alone. *)
Lemma registered_creation_pointers input ctxt s0 k lower (a u:RunState) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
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
End Qz33ae.

Module Qz33af.
Import Qz1192.
Import Qz3177 Qz314f.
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
Import Qz242d Qzd62 Qzdb Qz3 Qz1b19 Qz17c2 Qz436 Qz1bf Qz473 Qz113c Qz22 Qzd57 Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz3200 Qz3205 Qz2fd1 Qz3208 Qz2fcf Qz2fe0 Qz3140 Qz3115 Qz1b90 Qz1a3 Qz5 Qz1d6a Qz1d Qz9ec Qz2f3f Qz1175 Qz1173 Qz889 Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.

Import Qz33ae Qzf0a Qzefc Qzd91 Qz1a70 Qzf0b Qz189c Qz1911 Qz13ce Qze5 Qz45b Qz1f27 Qz1cad Qz2f73 Qz22b1 Qz1 Qz45f Qz51.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

(* Split stack placement only at a successful start_child. All other
   paths, including a caught EvmErr, retain the executing parent. *)
Lemma registered_creation_entry input ctxt s0 k lower (a u e t:RunState) d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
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
End Qz33af.

Module Qz33b0.
Import Qz314f Qz3152.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzedd Qzed7 Qz464 Qz260e Qzd62 Qz1bbd Qzdff Qz3 Qz95d Qz2a5 Qz1 Qz2e57 Qze5 Qz4d Qz4c Qz2bf Qz1c32 Qzd57 Qz1ca7 Qz1ca5 Qz45f Qz195d Qz1f26 Qz1f25 Qz1f28 Qz1c15 Qz17 Qz481 Qzed4 Qz2ff Qz48b Qz31f Qz461 Qz51 Qz3091 Qz3099 Qz309b Qz2fca Qz3115 Qz313b Qz3154 Qz484 Qz1233 Qz5 Qz100d Qz13e9 Qz162 Qz1a2 Qz8c Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Import Qz315f Qz3362 Qz13e8 Qz1d6f.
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
assert(NR:Qz8c.normal_or_return r).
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
End Qz33b0.

Module Qz33b1.
Import Qz33b0 Qz13e8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242d Qz2c8 Qz1425 Qzd95 Qz1bbd Qz1cad Qz2e57 Qz436 Qz1bf Qze5 Qz248 Qzd57 Qz45b Qz1c13 Qz45f Qz191 Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz2fcb Qz315f Qz3161 Qz2fca Qz1233 Qz5 Qz1d Qz1c3a.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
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
End Qz33b1.

Module Qz33b2.
Import Qz436 Qz1cb2.
Import Qz1cb4 Qz3358 Qz334c Qz9ec Qz22b1.
Import Qz3344 Qz3351 Qz3336 Qz333a Qz18a4 Qz189c Qzd6b Qz1830.
Import Qz3352 Qz3354 Qz333d Qz3355 Qz334e Qz3265 Qz30fd Qz313e Qz2ed8 Qz1bf Qz473 Qz162 Qz3115 Qz67b Qz2f5 Qz13e5 Qz13e7 Qzc77 Qzf0b Qz9fd.
Import Qz33b0 Qz3161 Qz18f8 Qz30d3 Qzd68.
Import Qz314f Qz3159 Qz315d Qz6b0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz2f9 Qz21c4 Qz232b Qz225b Qz2447 Qz242d Qzd62 Qz3 Qz1cad Qz2e57 Qz2f43 Qze7e Qz436 Qz1bf Qz2b2 Qze5 Qz248 Qzd8a Qz22 Qzd57 Qz1192 Qz45f Qz1f2a Qz17 Qzdfe Qz1aa8 Qz1aa4 Qz2ff Qz2f0b Qz60f Qz31f Qz7e Qz12f9 Qz2fcb Qz315f Qz3091 Qz3156 Qz3014 Qz3140 Qz1233 Qz2041 Qz1a3 Qz5 Qz100d Qz1d Qz1a2.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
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
End Qz33b2.

Module Qz33b3.
Import Qz436 Qz31fb Qz335a Qz333d Qz30d3 Qz1830 Qzd68 Qzd6b Qz333a Qz18f8 Qz30fd.
Import Qz31fa Qz314f Qz3152.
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
Import Qz2f9 Qz232b Qz22b1 Qz2404 Qz242d Qz1a59 Qzd59 Qzd62 Qz3 Qz1 Qz1cad Qz2f73 Qz2ee9 Qz2f4e Qz1f27 Qz2f45 Qz17c2 Qz1bf Qze5 Qz248 Qzd57 Qz45b Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz2f88 Qz3158 Qz30a3 Qz315f Qz3166 Qz2fdb Qz3140 Qz2fdc Qz1233 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
cbn[Qz232b.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz242d.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a59.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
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
End Qz33b3.

Module Qz33b4.
Import Qzd62 Qz16f4 Qzefc Qz9fa.
Import Qz162.
Import Qz3265.
Import Qz336a Qz3338 Qz3313 Qz30fd Qz333a Qz18a4 Qz189c Qz1f23 Qzef9 Qz1f2a Qz20d2 Qz2231 Qz1ad8 Qz13e5 Qz2f5 Qz13e7 Qzd68 Qze5.
Import Qz3337 Qz1f16 Qz333d Qz3163 Qz67b.
Import Qz314f Qz3159 Qz315d Qz6b0.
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
Import Qzd6b Qz2f9 Qz2330 Qz22b1 Qz20fd Qz1a59 Qz25d4 Qz1f18 Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz2efe Qz2efd Qz2eff Qz17c2 Qze5 Qz248 Qzd57 Qz1192 Qz2ed3 Qz1f2a Qz17 Qzded Qz1aa7 Qz2e4 Qz1686 Qz31f Qz50 Qz2491 Qz315f Qz3098 Qz3097 Qz3140 Qz3115 Qz1233 Qz1684 Qz5 Qz67b Qz9fd Qz100d Qz6b0 Qz162 Qze1d.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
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
assert(E:x=s /\args=Qz2330.warm_args).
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
End Qz33b4.

Module Qz33b5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz29af Qz1f43 Qz242d Qzdb Qze7e Qz436 Qzd8a Qz113c Qz1192 Qz11b4 Qz2f08 Qz2f3c Qz2f0f Qz3014 Qz2fdd Qz2041 Qzd6c.
Import Qz2252 Qz29a7 Qz2257 Qz1ca3 Qzf0a Qz3 Qzf6c Qz1 Qz2f07 Qz13ce Qz1bf Qze5 Qz11d2 Qz473 Qz45b Qz2edb Qz1f2a Qz17 Qz2ff Qz2f27 Qz2f23 Qz60f Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz1a2 Qz2080 Qz1ad2 Qz5f.
Import Qz31e1 Qz3355 Qz334c Qz334e Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_lookup_packet_watch (o:S) watch input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(receipt_query x bs tx key \/ lookup_key x bs tx key) ->has_word(set_locals ls(dec_clock x))(strlit "addr")key ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg (Old & X & Rx & Track).
pose proof(proj1(receipt_lookup_packet (fun _ _=>False) input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg X Rx))as Rz.
split;[|exists X;exact(conj Rz Track)].
refine(eq_trans _ Old).
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(watch_frame o bs tx msg fence first watch x en eq_refl (conj Old(ex_intro _ X(conj Rx Track))))as(_ & Y & Ry & Ty).
destruct Query as[Query|K].
2:{ exact(history_lookup_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key (lookup_key_data x en _ _ _ K eq_refl eq_refl eq_refl) Arg Ien Y Ry watch Ty). }
assert(Q:receipt_query en bs tx key).
{ destruct Query as[Low|(Tx & Bl)];[now left|right].
exact(conj(table_resident_key_frame x en _ _ _ _ eq_refl Tx)(table_resident_key_frame x en _ _ _ _ eq_refl Bl)). }
exact(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien Y Ry watch Ty).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.

Lemma sender_lookup_packet_watch (o:S) watch input ctxt s0 k lower op (h x z:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(sender_lookup_address op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
exact(receipt_lookup_packet_watch o watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz (path_mapped _ _ _ _ M At) Entry Run Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Arg).
Qed.

Lemma paid_sender_site_packet_watch (o:S) watch input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
refine(sender_lookup_packet_watch o watch input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz Run Fl (proj1 Lay) Op Me Fr _ At Yes Here En Ix _).
- unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)).
Qed.
Lemma paid_nested_packet_watch (o:S) watch input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
calls_here site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(funds_setup op)e site v ->
Qz7e.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->finish_or_error res ->
read_watch o bs tx msg fence first watch v ->read_watch o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(cut_invocation_anchor a u e v fin funds_mark _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:nested_getter site=true).
{ unfold nested_getter;rewrite No;destruct site;cbn[calls_here]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity. }
destruct(getter_origin _ _ _ _ (proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fc Look)as Eq;subst site.

assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0 (strlit "ext_code_of") av (function_body guestFn_ext_code_of) ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx (or_introl eq_refl) Here Enter)
as(key & _ & _ & Ien & Addr & Target).
set(en:=set_locals ls(dec_clock x))in *.
refine(receipt_lookup_packet_watch o watch input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved (reached_trans _ _ _ _ _ _ Site Rp) Lz Mv Entry Run Fl Floor Ien (or_intror Target) _).
destruct Here0 as(_ & <-).
destruct Entry as(vals & Av & L & _).
change(extra.OPT_MMAP (eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _;reflexivity|discriminate L].
Qed.
End Qz33b5.

Module Qz33b6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzedd Qzed7 Qz464 Qz260e Qzd62 Qz1bbd Qzdff Qz3 Qz95d Qz2a5 Qz1 Qz2e57 Qze5 Qz4d Qz4c Qz2bf Qz1c32 Qzd57 Qz1ca7 Qz1ca5 Qz45f Qz195d Qz1f26 Qz1f25 Qz1f28 Qz1c15 Qz17 Qz481 Qzed4 Qz2ff Qz48b Qz31f Qz461 Qz51 Qz3091 Qz3099 Qz309b Qz2fca Qz3115 Qz313b Qz3154 Qz484 Qz1233 Qz5 Qz100d Qz13e9 Qz162 Qz1a2 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first watch:word 64).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Definition creation_watch (x:S):=Live x /\memory x watch=memory a watch.
Hypothesis Below:w2n watch+8<=scratchStart.

Lemma creation_watch_local (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
creation_watch x ->qbb o ev rec z ->creation_watch z.
Proof.
intros Fr Gap G D B Keep (L & Ix) Iz.
split;[exact(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
rewrite <-Ix;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
Qed.

Lemma creation_watch_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->creation_watch x ->creation_watch z.
Proof.
intros Fr Gap E D B L.
exact(creation_watch_local x z Fr Gap (f_equal snd E:globals z=globals x) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x)) L (qbb_data o x z ev rec E (proj1(proj1 L)))).
Qed.

Lemma creation_watch_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
creation_watch x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->creation_watch z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
refine(creation_watch_local x z Fe Gap (proj2(store_keeps_bindings _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_watch_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->creation_watch x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->creation_watch z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qz8c.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(creation_watch_local x y Fe Gap G D B _ L Iz) end.
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.
Lemma creation_watch_gas root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h creation_watch site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->
forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[refund_frame_fields List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(charge_inv_q root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_watch_local x z Fr Gap
(charge_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_watch_local x z Fr Gap
(credit_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.

Lemma creation_watch_stack root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h creation_watch site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At (L & BundleX) Enter Run Flow.
split;[exact(creation_stack_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
rewrite <-BundleX;exact(Low watch Below).
Qed.
Lemma creation_checked_watch (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->creation_watch s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s creation_watch site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->creation_watch t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>creation_watch_data x z Fe Gap)as T.
refine(mapped_lexical_check stmt s creation_watch (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_watch_clear x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_watch_store x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_watch f Ar T M site args Here). }
unfold create_direct in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_watch_stack stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_watch _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_watch_gas stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_watch_gas stmt s site f args M Fe Gap (or_intror Credit) Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End Qz33b6.

Module Qz33b7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2433 Qz242d Qz2f12 Qz2f11 Qz2f1b Qz1bf Qz1f2a Qzdfe Qz2f0b Qz2fb4 Qz2f0f Qz2f0a Qz60f Qz2fc7 Qz2fde Qz1a3 Qz2f3f.
Import Qz464 Qz2378 Qz235e Qz2324 Qz2345 Qz2364 Qz2363 Qz235f Qz1bbd Qzdb Qz3 Qz2f18 Qz1cac Qz436 Qz46 Qze5 Qz400 Qz1cab Qz45f Qz2ed6 Qz1f24 Qz1c15 Qz17 Qzed6 Qz2ff Qz31f Qz7e Qz461 Qz2fc5 Qz5 Qz1d Qz162 Qz4b Qz2fc6 Qz2e67.
Import Qz33b5 Qz334e Qzf0b Qz67b Qzd8a.
Import lemmas.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Import Qz2f4 Qz5da Qz5db Qz5d9 Qz634 Qz5f9.
Lemma creation_output_region (h en:S) second msg f args size b (hp:word 64):
mapped h ->receipt_root h msg ->output_callee f size b ->
reached (creation_prefix second) h(panLang.Call(Some(None,None))f args)en ->
heap_ptr_at en(heap_next hp size) ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n(msg+n2w 32)%w /\w2n(msg+n2w 32)%w+8<=w2n hp /\w2n msg+176<=w2n hp.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & R & Low) Kind Visit Ptr Top.
destruct R as(q & old & fresh & warm & P & _ & Cap & A & B & C & D & E & _).
assert(Init:pointer_property(above_floor(w2n msg+176+88))h)by(exists q;split;[exact P|lia]).
assert(Obs:creation_destination(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_ & -> & _)|(_ & [(-> & _)|(-> & _)])];vm_compute;reflexivity. }
destruct(observed_output_floor creation_destination _ h en _ _ (proj1 creation_destination_checked)
(proj1 M)(proj2 creation_destination_checked second)Init Visit Obs)as(stop & Hp & Floor & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in Hp;injection Hp as <-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> & _)|(-> & _)];vm_compute;discriminate).
change(w2n heap_limit)with 2952790016 in *.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
unfold heap_next in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;
change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change (2^3) with 8 in Floor.
pose proof(N.div_mod (w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.

Lemma history_creation_pair (h:S) ev rec second msg watch:
receipt_root h msg ->w2n sponge_frontier<=w2n watch ->w2n watch+8<=w2n msg+176 ->
mapped h ->Scratch h ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_prefix second)h(launch_cell h ev rec watch 0).
Proof.
intros Root Floor EndWatch M Layout Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct I as((_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch h en second _ M Layout Visit)as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
assert(Ptr:heap_ptr_at e(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(heap_next hp size)).
{ refine(writer_fresh x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells e z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run). }
split;[exact(fresh_output_light x z h ev rec hp(heap_next hp size)Fe Gap Post(proj1 I))|].
rewrite <-(proj2 I);unfold gas_cell.
rewrite(proj1 WORD_ADD_0).
destruct(proj1 I)as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->.
destruct(creation_output_region h en second msg f args size b _ M Root Kind Visit Ptr Top)as(Lo & Hi & TopMsg).
exact(fresh_low _ _ _ _ Post _ Floor ltac:(lia)).
Qed.

Lemma history_creation_setup (owns:word 64->N->Prop) base len watch input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
Qz2f1b.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
runtime_tables_owning e bs tx msg fence first owns ->owns base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_cell e ev rec watch 0 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed RX Owned Cell WL WH pre r Run Flow.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:receipt_root e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
pose proof RX as(hp0 & os & fs & ws & _ & _ & Max & _ & _ & _ & Mf & Fh & _).
change(w2n hp0<=scratchStart)in Max.
assert(Loc:launch_location ev watch 0)by(right;rewrite(proj1 WORD_ADD_0);lia).
refine(creation_prefix_cell watch 0 start e pre e d ev rec r Loc C Root M Fr Gap _
(history_creation_pair e ev rec d msg watch Msg ltac:(lia) WH M Scratch Fr Gap) (conj(proj1 Seed)eq_refl) Run Flow).
intros site f args (-> & ->) Here x p ls rt rv z At (Live & Slot0) Enter Body Fl.
destruct Seed as(I & (Idx & Target) & _).
split.
- refine(proj1(readable_above_anch input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(creation_runtime start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite <-Slot0.
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
destruct(creation_reached_cells start e x ev rec site args C Root M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(outer_effect e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(Dom & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(runtime_readable_sender 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>readable_key_regions bs tx msg fence first e x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(readable_create_argument e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode))))) Slot)as(addr & Addr & Key).
destruct(Pass owns RX)as(Y & Ry & Incl).
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
refine(proj1(receipt_lookup_packet_watch x watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ M At) Enter Body Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Addr _)).
split;[reflexivity|exists Y;split;[exact Ry|split;[exact WL|exists base,len;exact(conj(Incl base len Owned) Cell)]]].
Qed.
End Qz33b7.

Module Qz33b8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz2f9 Qz21c4 Qz232b Qz225b Qz2447 Qz242d Qzd62 Qz3 Qz1cad Qz2e57 Qz2f43 Qze7e Qz436 Qz1bf Qz2b2 Qze5 Qz248 Qzd8a Qz22 Qzd57 Qz1192 Qz45f Qz1f2a Qz17 Qzdfe Qz1aa8 Qz1aa4 Qz2ff Qz2f0b Qz60f Qz31f Qz7e Qz12f9 Qz2fcb Qz3091 Qz3156 Qz3014 Qz3140 Qz1233 Qz2041 Qz1a3 Qz5 Qz100d Qz1d Qz1a2.
Open Scope N_scope.
Import Qz33b5 Qz334e Qzf0b Qz67b Qz33b6 Qz33b7.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_sender_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "get_account")args.
Proof.
intros Decl start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L & Seed) Enter Body Fl.
split;[exact(creation_sender_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_ & _ & _ & Index & Pack).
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
refine(proj1(receipt_lookup_packet_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P (reached_trans _ _ _ _ _ _ Site Rp) Lz Mx Enter Body Fl Floor Index
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Index)))) Addr _)).
split;[exact Seed|exists X;split;[exact(proj1(Pack X RA))|split;[exact WL|exists base,len;exact(conj Reg Word)]]].
Qed.

Lemma creation_watch_prefix (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch t.
Proof.
intros D start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct (proj1 L) as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_watch X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End Qz33b8.

Module Qz33b9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242d Qz2c8 Qz1425 Qzd95 Qz1bbd Qz1cad Qz2e57 Qz436 Qz1bf Qze5 Qz248 Qzd57 Qz45b Qz1c13 Qz45f Qz191 Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz2fcb Qz33b8 Qz2fca Qz1233 Qz5 Qz1d Qz1c3a.
Open Scope N_scope.
Import Qzf0b Qz67b Qz33b6.

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first watch:word 64).
Hypothesis Below:w2n watch+8<=scratchStart.
Local Abbreviation Live:=(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch).

Lemma creation_watch_stage (en:S) p mark c yes b (s t:S) r arm:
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
refine(creation_watch_data a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre u Fr Gap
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
- exact(creation_checked_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_watch_data a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_watch_first_cut (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached gc_body h gc_rest1 m /\P m /\evaluate(gc_rest1,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ h t r
(fun _=>false) M Fr Gap C1 _ (proj1(proj2 creation_pointer_checks)) _ (reached_root _ _) Run Flow).
- intros y v;exact(creation_watch_prefix X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_watch_to_nonce (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->
forall site f args,create_reads f=true ->calls_here site f args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site f args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_watch_first_cut X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch y).
{ intros y v;exact(creation_checked_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below m y _ v create_reads
K (path_mapped _ _ _ _ M Visit) Fr Gap Im (Reads m Visit Im)). }
destruct(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ m last r
create_inc M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here)) Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(creation_watch_data a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End Qz33b9.

Module Qz33ba.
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
Import Qzd6b Qz2f9 Qz2330 Qz22b1 Qz20fd Qz1a59 Qz25d4 Qz1f18 Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz2efe Qz2efd Qz2eff Qz17c2 Qze5 Qz248 Qzd57 Qz1192 Qz2ed3 Qz1f2a Qz17 Qzded Qz1aa7 Qz2e4 Qz1686 Qz31f Qz50 Qz2491 Qz3098 Qz3097 Qz3140 Qz3115 Qz1233 Qz1684 Qz5 Qz67b Qz9fd Qz100d Qz6b0 Qz162 Qze1d.
Open Scope N_scope.
Import Qz33b6 Qzf0b.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_word (X:word 64->N->Prop) base len watch (s t:S) ev bs pl rows n bo arr tx log buf msg fence first ca:
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X ->X base len ->contained_word base len watch ->
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
memory t watch=memory s watch.
Proof.
intros builder RX Reg Cell M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
destruct(creation_setter_view s t ev (table_address r) ca M K Ev (conj D(eq_trans Link Slot)) Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en msg 152=Word(table_address r))by(rewrite(f_equal(fun x=>gas_cell x msg 152)Entry:gas_cell en msg 152=gas_cell s msg 152);exact Slot).
assert(H:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(truncate_row_data s en hp r (f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry) Row)as Re.
pose proof(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(created_access_key en bs tx msg fence first ca hp r Ce SlotE H (proj1 Re))as Query.
pose proof(join_reservations en bs tx msg fence first _ X Rm
(owning_state_frame s en _ _ _ _ _ X Entry RX))as Both.
destruct(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv
(fun b l=>message_table_regions bs pl rows n bo arr tx log builder fence first b l \/X b l)
ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) ltac:(left;right;auto)
Me Both (or_introl SlotE) Re H Query Tab Key V SetCall)as(_ & Keep & _).
rewrite (f_equal memory Exit:memory t=memory fin), <- (f_equal memory Entry:memory en=memory s).
exact(Keep base len watch (or_intror Reg) Cell).
Qed.

Lemma creation_warm_watch (X:word 64->N->Prop) base len watch (a e o s:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "warm_address")args.
Proof.
intros builder RA Reg Cell M Fr Gap Link Tr K Created Here x p ls rt r z Route (L & Seed) Enter Body Fl.
split;[exact(creation_warm_live a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix & Quiet & Words & Idx & Pack).
assert(E:x=s /\args=Qz2330.warm_args).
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
rewrite <-Seed, <- (f_equal memory Exit:memory t=memory z).
exact(creation_warm_word X base len watch s t ev bs pl rows n bo arr tx log buf msg fence first ca
(proj1(Pack X RA)) Reg Cell M Fr Ev Link Tr K Created Idx Run).
Qed.
End Qz33ba.

Module Qz33bb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2f9 Qz464 Qz2330 Qz22b1 Qz1a59 Qz233e Qzd62 Qz3 Qz1 Qz1cad Qz2e57 Qz2f00 Qz2f45 Qz2efe Qz2eff Qze7e Qz17c2 Qz436 Qz1bf Qze5 Qz248 Qz22 Qzd57 Qz1192 Qz45b Qz2ed3 Qz1f2a Qz17 Qz946 Qz2ff Qz60f Qz1686 Qz31f Qz7e Qz12f9 Qz50 Qz309e Qz3096 Qz33b9 Qz33ba Qz3164 Qz3155 Qz3140 Qz1233 Qz1684 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d.
Open Scope N_scope.
Import Qzf0b Qz67b Qz33b6.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qz3372 Qz1cb2 Qz1aa7.
Theorem created_alive_word input ctxt s0 k sys (en z:S) ret lower bs pl rows n bo arr tx log buf msg fence first target X watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
runtime_tables_owning en bs tx msg fence first X ->tracked X bs watch ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->memory z watch=memory en watch.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode RX Track Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(created_key_reads x bs tx msg fence first target
(created_key_keep en x _ _ _ _ _ _ (preserve_reservations_frame en x _ _ _ _ _ eq_refl) Mode)(proj2(proj2 I)))as(Kp & Kb).
pose proof(proj2(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_intror(conj Kp Kb)) eq_refl (proj1 I)
X (owning_state_frame en x _ _ _ _ _ X eq_refl RX))watch Track)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
exact(eq_trans (f_equal(fun g=>fst g watch)Data) Mid).
Qed.

Lemma creation_alive_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "is_account_alive")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle) Enter Body Fl.
split;[exact(creation_alive_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz2330.warm_args after_alive_cut)w site x)in L.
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
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
rewrite <-Bundle.
refine(created_alive_word input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca X watch
D Site Rp U P Lz Floor Index Addr Cx (owning_state_frame w en _ _ _ _ _ X eq_refl (proj1(Pack X RA))) _ Body).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_deploy_sites (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_named_reads m ev bs tx msg fence first ca ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->
forall site args,calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(creation_watch_to_nonce X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(creation_warm_watch X base len watch a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
RA Reg Cell Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qz33bb.

Module Qz33bc.
Import Qz3165.
Import Qz3160 Qz314f Qz3151 Qzd6b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2f9 Qz464 Qz2330 Qz22b1 Qz1a59 Qz233e Qzd62 Qz3 Qz1 Qz1cad Qz2e57 Qz2f00 Qz2f45 Qz2efe Qz2eff Qze7e Qz17c2 Qz436 Qz1bf Qze5 Qz248 Qz22 Qzd57 Qz1192 Qz45b Qz2ed3 Qz1f2a Qz17 Qz946 Qz2ff Qz60f Qz1686 Qz31f Qz7e Qz12f9 Qz50 Qz309e Qz3096 Qz315f Qz3162 Qz3163 Qz3164 Qz3155 Qz3140 Qz1233 Qz1684 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Import Qz51.
Import Qz189c Qzd6c.
Import Qz3373 Qz212f Qzef9 Qz2e8f Qze5 Qz50 Qz67b.
Import Qz334a Qz3265 Qz30fd Qz333a Qz18f8 Qz18a4 Qzd6b Qzd68 Qzc77 Qz13e5 Qz2f5 Qz13e7 Qz162 Qz1ebf Qz1606 Qz30d3 Qz1830 Qz9ec.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz464 Qz1d6c Qz2233 Qz212c Qz109f Qzd62 Qz3 Qz1 Qz436 Qz1bf Qz46 Qz22 Qzd57 Qz1192 Qz17 Qz946 Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz3164 Qz3155 Qz1a3 Qz5 Qz100d Qz1d Qz4b.
Import Qz31ca Qz3372 Qz3115 Qz313b Qzf0b Qz1cb2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz33bb Qz22b1 Qz1a59 Qz333d.
Theorem created_alive_registered input ctxt s0 k sys (en z:S) ret lower bs pl rows n bo arr tx log buf msg fence first target (X:word 64->N->Prop) cell dir floor packet (stop:word 64)(owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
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
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz2330.warm_args after_alive_cut)w site x)in L.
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
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
exact(created_alive_registered input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca chosen cell dir floor packet stop owns
D Site Rp U P Lz Floor Index Addr Cx Under Nib Sp0 Pl Bounds ltac:(lia) Room Cover Sub
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w en eq_refl Reg)
(covered_same _ _ _ _ w en eq_refl Covered) Body).
Qed.
End TrackCache.
End Qz33bc.

Module Qz33bd.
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
Import ListNotations.
Import Qzd6b Qz234c Qz2351 Qz234f Qz2352 Qz2353 Qz261e Qz20fd Qz1a59 Qz2357 Qz2640 Qz235b Qz2356 Qz2157 Qz1aaf Qzd62 Qz3 Qz1 Qz2e60 Qz436 Qz1bf Qzd8a Qz22 Qzd57 Qz1192 Qz2ed3 Qz17 Qz946 Qz2ff Qz60f Qz7e Qz12f9 Qzf17 Qz50 Qz3140 Qz3115 Qz3154 Qz2041 Qz1a3 Qz5 Qzf76 Qz1d Qz162.
Import Qz891 Qz9e3.
Open Scope N_scope.
Import Qzf0b Qz1aa7 Qz1cb2 Qz18d0 Qz2ef8.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem deploy_checks_word X watch main sys input ctxt s0 k (s t:S) sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys deploy_checks s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first X ->tracked X bs watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Sys Visit U P Run Low Sp Floor Sponge Key Bk Ix RX Track.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(f_equal(fun x:S=>memory x watch)Eq). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(bs0 & nib & B & Nib & Bound).
pose proof(proj1 Iy)as(h2 & os & fs & warm2 & HH & Align & Hi & BT & TF & FM & MF & Fh & BG & _).
rewrite (f_equal globals Ea:globals a=globals y),BG in B;injection B as <-.
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations x bs tx msg fence first O X R (owning_state_frame s x _ _ _ _ _ X Ex RX))as Joined.
destruct(deploy_mark_layout x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity) ltac:(left;right;split;reflexivity))as(Y & Keep).
assert(T:tracked Both bs watch).
{ destruct Track as(W & base & len & Reg & Cell);split;[exact W|exists base,len;exact(conj(or_intror Reg)Cell)]. }
pose proof(tracked_below y bs tx msg fence first Both hp watch Y H T)as Room.
pose proof(proj1 T)as WL.
rewrite (f_equal memory Et:memory t=memory b), <- (f_equal memory Ex:memory x=memory s), <- (Keep bs watch T), <- (f_equal memory Ea:memory a=memory y).
apply(witness_word_kept_sr a b watch q (proj1 Ma));[|exact Read].
exact(initialized_witness_word_sr input ctxt s0 k a b hp nib watch lower q D Root Ha Hi Room Nib ltac:(lia) ltac:(lia) U P Read ltac:(lia)).
Qed.
End Qz33bd.

Module Qz33be.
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
Import Qz2f9 Qz2331 Qz22b0 Qz2330 Qz22b1 Qz234c Qz1a59 Qzd62 Qz3 Qz1 Qz1cad Qz2f0d Qz2f15 Qz2f00 Qz2f45 Qz2efe Qz2eff Qz17c2 Qz436 Qzd91 Qz1bf Qze5 Qz1cb4 Qz248 Qzd8a Qz22 Qzd57 Qz1192 Qz45b Qz2ed3 Qz1f2a Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz2e4 Qz1686 Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz33bd Qz1cb2 Qz1aa7 Qz334c Qz309f Qz30a2 Qz33bb Qz3156 Qz3014 Qz3140 Qz3115 Qz843 Qz1233 Qzc2c Qz2041 Qz1684 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d.
Import Qz891 Qz9e3 Qz2e60.
Open Scope N_scope.
Import Qzf0b Qz67b Qz33b6.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_word X watch main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning en bs tx msg fence first X ->tracked X bs watch ->
memory z watch=memory en watch.
Proof.
intros D start builder Sys Sub U P Run Low Sp Floor Sponge Order Addr Created Ix RX Track.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(created_key_keep en e bs tx msg fence first target
(preserve_reservations_frame en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(creator_getter_cells input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl (or_intror CeKey) Sponge Order Get ltac:(lia))as(Pass & Im & Cells & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(lookup_indexes_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(created_key_keep e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(address_queries mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(created_key_reads e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
pose proof(owning_state_frame en e _ _ _ _ _ X eq_refl RX)as RE.
pose proof(receipt_getter_packet (fun _ _=>False) input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie)as P1.
pose proof(history_getter_tracked input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie X RE watch Track)as Held.
rewrite (f_equal memory Frame:memory z=memory last).
refine(eq_trans _ Held).
exact(deploy_checks_word X watch main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Sys (reached_trans _ _ _ _ _ _ Sub Post) U P Tail ltac:(lia) Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx (owning_state_frame mid x _ _ _ _ _ X eq_refl (proj1(P1 X RE))) Track).
Qed.

Lemma creation_deploy_watch (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle) Enter Body Fl.
split;[exact(creation_deploy_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz2330.warm_args after_alive_cut)w site x)in L.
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
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
rewrite <-Bundle.
refine(deploy_word X watch frame_dispatch_call a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index (owning_state_frame x en _ _ _ _ _ X eq_refl (proj1(Pack X RA))) _).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.

Lemma watch_to_nonce_sites (X:word 64->N->Prop) base len watch input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
runtime_tables_owning a bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(watch_to_deploy_sites X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low (path_mapped _ _ _ _ M At) Fr Gap Seed Here).
Qed.
End Qz33be.

Module Qz33bf.
Import Qz9ec Qz1a59 Qz67b Qzf0b.
Import Qz3166 Qz33be Qz30d5 Qz30d6 Qz18bb Qz3346 Qz3265 Qz333a Qz18f8 Qz18a4 Qzd6b Qzd68 Qzc77 Qz13e5 Qz2f5 Qz13e7 Qz162 Qz30fd Qz30d3 Qz1830 Qz333d.
Import Qz315d Qz3152 Qz314f Qz315c.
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
Import Qz2f9 Qz2331 Qz22b0 Qz2330 Qz22b1 Qz234c Qz1a59 Qzd62 Qz3 Qz1 Qz1cad Qz2f0d Qz2f15 Qz2f00 Qz2f45 Qz2efe Qz2eff Qz17c2 Qz436 Qzd91 Qz1bf Qze5 Qz1cb4 Qz248 Qzd8a Qz22 Qzd57 Qz1192 Qz45b Qz2ed3 Qz1f2a Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz2e4 Qz1686 Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz315e Qz309f Qz30a2 Qz315f Qz3165 Qz3156 Qz3014 Qz3140 Qz3115 Qz843 Qz1233 Qzc2c Qz2041 Qz1684 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d.
Import Qz891 Qz9e3 Qz2e60.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma covered_creation_deploy sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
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
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz2330.warm_args after_alive_cut)w site x)in L.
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
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
End Qz33bf.

Module Qz33c0.
Import Qz436 Qz2fcb Qz45f Qz51.
Import Qz33b1 Qz33b0 Qz33b2 Qz33b3 Qz33b4 Qz33bc Qz33bf Qz333d Qz18f8 Qz30d3 Qz1830 Qzd68 Qzd6b Qz3162 Qz2e57 Qz13e8.
Import Qz31fa Qz314f Qz3152.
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
Import Qz2f9 Qz232b Qz22b1 Qz2404 Qz242d Qz1a59 Qzd59 Qzd62 Qz3 Qz1 Qz1cad Qz2f73 Qz2ee9 Qz2f4e Qz1f27 Qz2f45 Qz17c2 Qz1bf Qze5 Qz248 Qzd57 Qz45b Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz2f88 Qz3158 Qz30a3 Qz315f Qz3166 Qz2fdb Qz3140 Qz2fdc Qz1233 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
End Qz33c0.

Module Qz33c1.
Import Qz31fc Qz33c0 Qz33b1 Qz33b0 Qz333d Qz18f8 Qz30d3 Qz1830 Qzd68 Qzd6b Qz436 Qz13e8 Qze5f Qz13e7.
Import Qz31fa Qz314f Qz3152.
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
Import Qz22b1 Qz21c6 Qz2c8 Qz1425 Qzd62 Qz1002 Qzd95 Qz17dc Qzdf2 Qzdf0 Qz3 Qz1 Qz1cad Qz2e57 Qz2f73 Qz1f27 Qz2eee Qz1569 Qz437 Qz17c2 Qz1bf Qze5 Qz248 Qz22 Qzd57 Qz45b Qz1c13 Qz45f Qz191 Qz17 Qz944 Qz2ff Qz60f Qz63b Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz30a5 Qz315f Qz31fb Qz2fce Qz3140 Qz1233 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d Qz9ec Qz1c3a Qzdf1.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Lemma covered_creation_child sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args cell dir floor packet bytes (owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
(Qz437.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
End Qz33c1.

Module Qz33c2.
Import Qzd6b Qz13e7.
Import Qz3152 Qz314f Qz315d.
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
Import Qz21c2 Qz2378 Qz21c5 Qz2345 Qz2364 Qz2363 Qz235f Qz2322 Qz2f18 Qz436 Qze5 Qz113c Qzd57 Qz400 Qz17 Qz2ff Qz3115 Qz3154 Qz5 Qz162 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Import Qz3360 Qz333d Qz3362 Qz1d6f Qzd5f Qzd62 Qzd6c Qz50 Qz7e Qz5.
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
(pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz314f.account_snapshot e x bs tx /\delayed_registration Reg x)) /\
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
assert(Empty:Qz21c2.preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
assert(Sz:Qz314f.account_snapshot e z bs tx).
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
End Qz33c2.

Module Qz33c3.
Import Qz3152 Qz314f Qz315d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz2324 Qz2316 Qz235f Qz242d Qz21c7 Qzd62 Qz2f1b Qz1569 Qz437 Qz2da Qz1b19 Qz436 Qz1bf Qze5 Qz113c Qz22 Qzd57 Qz45b Qz1bed Qz1c94 Qz400 Qz1cab Qz45f Qz2ed3 Qz2edb Qz1f24 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz31f5 Qz308c Qz31fe Qz31fd Qz3140 Qz31f3 Qz308b Qz3115 Qz313b Qz1a3 Qz5 Qz1d Qz2f3f Qz5f Qz64.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz31ff Qz33c2 Qz333d Qz3362 Qz17.
Lemma registered_creation_expand sel ws kb (start e x z:S) site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet bytes (owns chosen:word 64->N->Prop):
owns packet bytes ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
creation_registered_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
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
End Qz33c3.

Module Qz33c4.
Import Qz436 Qz1cb2.
Import Qz1cb4 Qz3358 Qz334c Qz9ec Qz22b1.
Import Qz3344 Qz3351 Qz3336 Qz333a Qz18f8 Qz18a4 Qz189c Qz30d3 Qzd68 Qzd6b Qz1830.
Import Qz3352 Qz3354 Qz333d Qz3355 Qz334e Qz3265 Qz30fd Qz313e Qz2ed8 Qz1bf Qz473 Qz162 Qz3115 Qz67b Qz2f5 Qz13e5 Qz13e7 Qzc77 Qzf0b Qz9fd.
Import Qz315d Qz314f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz22b1 Qz2252 Qz225b Qz242d Qz1a59 Qz2257 Qzd62 Qz1ca3 Qzf0a Qz3 Qze7e Qz13ce Qz1bf Qze5 Qzd8a Qz473 Qz113c Qz22 Qzd57 Qz1192 Qz45b Qz2edb Qz1f2a Qz17 Qz1aa8 Qz1aa4 Qz2ff Qz2f08 Qz2f3c Qz2f0f Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz3164 Qz3156 Qz31e1 Qz3115 Qz2041 Qz1a3 Qzd6c Qz5 Qz1d Qz1a2 Qz1ad2 Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Import Qz1cb5 Qz21c2 Qz2324 Qz225b Qz242d Qzd62 Qzdb Qz3 Qz2f12 Qz2f11 Qz2f17 Qz2f1b Qze7e Qz436 Qz1bf Qz46 Qze5 Qz22 Qzd57 Qz1192 Qz1cab Qz1f24 Qz1f2a Qz17 Qzdfe Qz1aa8 Qz1aa4 Qz2ff Qz2ee1 Qz2f0a Qz60f Qz31f Qz7e Qz461 Qz12f9 Qz31fd Qz3156 Qz3014 Qz3140 Qz2041 Qz1a3 Qz5 Qz1d6a Qz1d Qz1a2.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz31fe Qz33c2 Qz3362 Qz18f8.
Lemma registered_creation_getter X q ws kb input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf site args cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->calls_here site(strlit "get_account")args ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
preserves_invocation(creation_prefix false)e(creation_registered_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor (w2n stop-w2n packet) owns sel)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here
(out & Init & Path) Nib Sp Pl Bounds KeyGap Room Cover Sub G x p ls rt r z At
((( (Watch & Cell) & Seed & Snap & Del) & Buf & Ga) & Words) Enter Body Fl.
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
destruct(creation_getter_bundle cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args
D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here x p ls rt r z At
(conj(conj(conj(conj Watch Cell)(conj Seed Snap))(conj Buf Ga))Words) Enter Body Fl)
as(((WatchZ & Pin & Step) & Placed) & Rec).
destruct(delay_force G (quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel Owned Room) x Del)as(Reg & Covered).
destruct Scan as(Ie & (Idx & Target) & _).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct(creation_reached_cells start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom & Byte & Keys & Writes) & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(mapped_preserved _ _ _ _ Body Mx)as Mz.
refine(conj(conj(conj WatchZ(conj Pin(conj Step(delay_here G z Mz _))))Placed)Rec).
pose proof Bounds as(BL & LB & BA & AT & AF).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+ refine(registered_paid_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia) ltac:(lia) Room ltac:(lia) c z rv key _ Body Time Addr Key Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Rp)).
+ pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key (readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic))) Addr Ic owns (proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ & _ & ByteZ & _).
refine(covered_band dir tx (w2n arr+128) sel c z Mx (covered_same _ _ _ _ x c eq_refl Covered) _ DomainZ ByteZ _ _ _).
* intros h H.
pose proof(proj1(proj1 Re))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(get_account_heap_grows c z (w2n hp) rv (proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max))) Body)as(topZ & Q & Span).
exists topZ;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account,c)(proj1 Mx) _ _ _ Body);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account,c)(proj1 Mx) _ _ _ Body);vm_compute;reflexivity.
* intros b len O LowZ _ addr CellZ;apply Frozen;split;[unfold contained_word in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
End TrackCache.
End Qz33c4.

Module Qz33c5.
Import Qz3152 Qz314f Qz315d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz2324 Qz2316 Qz235f Qz242d Qz21c7 Qzd62 Qz2f1b Qz1569 Qz437 Qz2da Qz1b19 Qz436 Qz1bf Qze5 Qz113c Qz22 Qzd57 Qz45b Qz1bed Qz1c94 Qz400 Qz1cab Qz45f Qz2ed3 Qz2edb Qz1f24 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz31f5 Qz308c Qz31fe Qz31fd Qz3140 Qz31f3 Qz308b Qz3115 Qz313b Qz1a3 Qz5 Qz1d Qz2f3f Qz5f Qz64.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz33c2 Qz33c3 Qz33c4 Qz3362 Qz333d Qz18f8 Qz30d3 Qz1830 Qzd68 Qzd6b Qz9ec.
Lemma registered_creation_setup X ws kb input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb X ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
G e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
forall q,copy_clear ev rec q ->handler_outside ev rec q ->cellP e ev rec q(memory e q) ->
creation_registered_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor (w2n stop-w2n packet) owns sel pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub0:forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len)by(intros;apply Cover;now left).
assert(LowArr:w2n bs<=w2n arr+128)by(destruct Bounds as(A & B & L & _);lia).
set(Layout:=fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz314f.account_snapshot e x bs tx /\delayed_registration G x).
assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 (Old & Snap & Del);split.
- exact(pinned_operand cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (proj1 D0) Old).
- split;[|exact(delay_move G x z (proj1 D0) Del)].
destruct D0 as((_ & Dom & Byte & Below) & _).
exact(account_snapshot_trans e x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Old Dom Byte Below)). }
refine(checked_pair_watch e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(creation_registered_pair cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor (w2n stop-w2n packet) owns sel d false Sub0 LowArr Level M Scratch Floor Fr Gap Front Before After)
e r pre (reached_root _ _) _ Run Flow).
- intros site f args [->|(-> & ->)] Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(registered_creation_expand cacheTag X ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet (w2n stop-w2n packet) owns sel Owned Room
Before After C V Hw (path_mapped _ _ _ _ M At) Fr Gap Clear I Enter Body Fl).
+ exact(registered_creation_getter cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args cell dir floor packet stop owns sel D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here Under Nib Sp Pl Bounds KeyGap Room Cover Sub).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:preserves_regions e e ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(conj(account_snapshot_start e bs tx)(delay_here G e M Reg))))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma registered_creation_prefix_at sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
G e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
pinned_bundle cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz314f.account_snapshot a pre bs tx /\G pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb (Floor & Order & Ix & _) Target Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(creation_site e ev rec 112 Fr Gap (proj1(proj1 I)) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qz64.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(registered_creation_setup sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen
D Work Front Before After (pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)
U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub Reg pre r Run Flow _ Cls Hand Cell)
as(((_ & Stored & Snap & Del) & _) & _).
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
split;[exact Stored|split].
- exact(account_snapshot_trans a e pre bs tx (account_snapshot_frame a a e bs tx Ea(account_snapshot_start a bs tx)) Snap).
- exact(delay_force G (quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned Room) pre Del).
Qed.
End TrackCache.
End Qz33c5.

Module Qz33c6.
Import Qz337e Qz2fd1 Qz1911 Qz13ce Qz13cb Qz1d6a.
Import Qz33c1 Qz33c5 Qz333d Qz333a Qz30fd Qz18f8 Qz30d3 Qz1830 Qzd68 Qzd6b Qz28c5 Qz25f2.
Import Qz314f Qz3152.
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
Import Qz235d Qz22b1 Qz23f7 Qz29a7 Qz242d Qz2322 Qz21c6 Qzd62 Qzdb Qz1 Qz1cad Qz2f40 Qz2f73 Qz1cae Qz1f27 Qz1b19 Qz17c2 Qz436 Qz1bf Qz113c Qz22 Qz1c39 Qzd57 Qz45b Qz1bed Qz1ca6 Qz45f Qz1f28 Qz2ed3 Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qzef9 Qz7e Qz12f9 Qz50 Qz51 Qz2fe1 Qz308f Qz315f Qz31fc Qz3091 Qz31ff Qz2fcf Qz3140 Qz2f87 Qz3087 Qz3115 Qz1b90 Qz1a3 Qz5 Qz1d Qz9ec Qz2f3f Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma covered_creation_handler sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S) ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
w2n(block_key_address bs)+64<=w2n log ->creation_journal_names a log ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let Reg:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
Reg e ->
Reg t /\driver_stack_placed t.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender
Under Nib Sp Pl Bounds Room Cover Sub Reg Held.
pose proof Ctx as(_ & _ & Setup).
assert(Shift:forall x y,state_frame y=state_frame x ->Reg x ->Reg y).
{ intros x y Eq (R & C).
exact(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y Eq R)
(covered_same _ _ _ _ x y Eq C)). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(registered_creation_prefix_at cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Under Nib Sp Pl Bounds High Room Cover Sub Held)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(Place:forall x:S,executing_stack_state x ev rec ->driver_stack_placed x).
{ intros x St;destruct(executing_scratch_ptr x ev rec St)as(sp & _ & L & H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
assert(ErrStack:forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
{ intros ex E0.
destruct(creation_op_parent input ctxt s0 k lower a u e t d ev rec r D U P Site Handler Body Low
Me Fr Gap Ctx Run Flow)as[(((St & _) & _) & _)|((val & H) & _)].
- exact(Place t St).
- congruence. }
pose proof(creation_packet_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- split;[exact(proj2(proj2(EarlyB t _ Early eq_refl)))|].
destruct(Setup t _ Early eq_refl)as(((St & _) & _) & _);exact(Place t St).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Ix & Pass).
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:quiet_cells a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(packet_reservations_trans a pre en _ _ _ _ _ _ Pass (packet_reservations_frame pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre & Spre & Gpre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(account_snapshot_frame a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(gc_body,en)=(rr,mid) ->finish_or_error rr ->
Reg mid /\
(executing_stack_state mid ev rec \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) /\driver_stack_placed mid) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _ (conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(covered_creation_launch cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Under Nib Sp Pl Bounds Room Cover Sub Journal (Shift pre en Eq Gpre) (conj Init(conj Ben Sen)) BodyRun Good)
as[(((((St & _) & _) & _) & _) & Done)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:create_flow rr).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(receipt_child_launch input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V (proj1(proj1(proj1(proj1(proj1 Live))))) Call Rest F)as Launch.

assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> & _)|(-> & Err)];auto. }
destruct(registered_creation_child cacheTag sel ws kb input ctxt s0 k lower a u w last e v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D U P Nib Sp Pl Front Bundle Under (reached_trans _ _ _ _ _ _ Rh (reached_trans _ _ _ _ _ _ V Call))
Body Low (proj1 Journal) Bounds High Sub Room Cover Fr Gap (proj1 Iw) (proj2 Iw) Launch Test ChildCase)as(Done & Placed).
split;[exact(Shift last mid Exit Done)|right].
destruct Cases as[(H & Ret)|(_ & Bad)].
- left;exact(conj Ret(registered_stack_frame last mid Exit(Placed H))).
- now right. }
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
+ exact(conj(Shift mid t Back (proj1(Step _ Throw eq_refl))) (ErrStack err eq_refl)).
+ set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1cae.frame_set_var mid _ val _).
enough(Reg w /\driver_stack_placed w)as(Rw & Pw)by exact(conj(Shift w t Back Rw)(registered_stack_frame w t Back Pw)).
destruct(Step _ Call Logic.I)as(Gmid & Alt).
pose proof(Shift mid post F Gmid)as Gpost.
destruct Alt as[St|[(E & Sw)|(ex & E)]].
* assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(executing_stack_data mid post ev rec (f_equal (@memory_globals _)F) St)as (Stack & Bank & Record).
split;[|exact(Place w(executing_stack_phrase _ post w ev rec 1 _ started_tail_checked Mp Fr Stack Bank Record Tail Go))].
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
Stack Tail Go)as Refund.
destruct(refund_read_frame post w Refund)as(Dom & Byte & Keys).
exact(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room post w Mp Dom Byte Keys (refund_below_scratch post w Refund) Gpost).
* injection E as H;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
assert(Ew:state_frame w=state_frame post)by(rewrite(Qz1c39.started_skip post w ret Hs Tail);reflexivity).
exact(conj(Shift post w Ew Gpost)(registered_stack_frame mid w (eq_trans Ew F) Sw)).
* discriminate E.
Qed.
End TrackCache.
End Qz33c6.

Module Qz33c7.
Import Qz335f Qz3363 Qz3366 Qz3329 Qz2157 Qz238c Qz243b Qz1a59 Qz2437 Qz260e.
Import Qz239f Qz23e2 Qz2445 Qz243e Qz13ae Qz436 Qz46 Qz2f0 Qz9ff Qz51 Qz3140 Qz3201 Qz3215 Qz3202 Qz3203 Qz313b Qz3154.
Import Qz1d6f.
Import Qz3376 Qz3377 Qz3378 Qz248 Qz1ca3.
Import Qz22b1 Qz2252 Qz260f Qz2444 Qz242d Qzd62 Qz17dc Qzf0a Qz3 Qz1b19 Qz1bf Qzdf8 Qz2e3 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz2edb Qz17 Qz946 Qz13a3 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz3213 Qz10a4 Qz31f3 Qz2ff3 Qz3115 Qz1a3 Qzd6c Qz1a51 Qz5 Qz1181 Qz1d Qz96d Qz162 Qz1c8 Qz1ad2 Qz5f Qz4b.
Import Qz2388.
Import Qz3379 Qz337b Qz337c Qz13cd Qz2db.
Import Qz3356 Qz336e Qz3354 Qz336f Qz30d3 Qz18f8 Qz1830 Qzd68 Qzd6b.
Import Qz22 Qz31f8 Qz12f9 Qz9ec.
Import Qz3369 Qz333d Qz336c Qz31f7 Qz45f.
Import Qz314f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz236d Qz236f Qz1a59 Qz224f Qz224e Qzf94 Qzd62 Qz2078 Qzf0a Qzdb Qz3 Qzf6c Qz2f05 Qzf91 Qz2f20 Qz2f07 Qz2f06 Qz13ce Qz1b19 Qz436 Qz1bf Qz46 Qze5 Qz2bf Qz11d2 Qz2e3 Qz473 Qz113c Qzd57 Qz2f21 Qz45b Qz2edb Qz2ed8 Qz1f24 Qz17 Qz946 Qz971 Qz13a3 Qzf88 Qz2076 Qz2ff Qz60f Qz1911 Qz1cd9 Qz31f Qz7e Qz50 Qz51 Qz31f4 Qz31f6 Qz31f3 Qz30b4 Qz30b9 Qz3115 Qz255 Qz1a3 Qzd6c Qz5 Qz1d Qz162 Qzf70 Qz2077 Qz2080 Qz2075 Qz1ad2 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_child input ctxt s0 k lower (s en t:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n ws ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
let builder:=BuilderKeyBuffer buf in
reached frame_dispatch_call s begin_generic en ->lower<=clock t ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys en en bs tx msg fence first ->paid_layout_entry en t rec ->
executing_stack_state en ev rec ->guest_arenas en ->log_between en ev rec ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->G en ->G t /\driver_stack_placed t.
Proof.
intros bytes D start (o & Out & Path) Nib Sp Pl Bounds Cover U P Front Parent Sep Incl Room G builder Main Time Launch T J Rows Layout Stack Arena Between Seed Init.
pose proof(reached_trans _ _ _ _ _ _ Path Main)as Origin.
pose proof(reached_trans _ _ _ _ _ _ Out Origin)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(CutTime:lower<=clock(snd(evaluate(begin_generic,en))))by(rewrite Launch;exact Time).
split.
2:{ refine(registered_paid_stack input ctxt s0 k lower en t ev rec D M Root U P CutTime Me Arena Parent Sep Stack Between
(reached_message_site_mode false en t ev rec (proj1 Me) Arena Parent Sep Stack Between Logic.I Launch) _).
destruct Rows as(from0 & to0 & H);exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,from0,to0;exact(conj T(conj J H)). }
destruct Layout as(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals).
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

destruct(evaluate_invariants _ _ _ _ Launch)as(Dt & _ & Bt & _).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Started:G final).
2:{ refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room final t
(mapped_preserved _ _ _ _ Run Mi) _ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))
(fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(registered_paid_start bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns sel Owned Room entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ CutTime(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_entry_tables en en entry cm _ _ _ _ _ _ _ _ _ _ _ _ Me eq_refl Di Bi At Keys Older Args Rows T J)
as(_ & Te & Je & sender & recipient & From & To & A & C).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
assert(Initial:G p).
{ refine(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room en p Me
(eq_trans(f_equal (@memaddrs 64 _)E) Di) (eq_trans(f_equal (@be 64 _)E) Bi) _ _ Init).
- intros key I;rewrite(f_equal globals E:globals p=globals entry);exact(Keys key I).
- intros a B;rewrite(f_equal memory E:memory p=memory entry);apply Older;lia. }
destruct Seed as(_ & item & ad & inner & (Placed & Cache) & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cache) Placed)as(_ & Bound).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry),Globals by(cbn;tauto);exact World. }
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
rewrite Body in TimeP;cbn[snd]in TimeP.
pose proof Bounds as(BL & LB & BA & AT & AF).
refine(registered_paid_prologue bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel
(fun b len H=>Cover b len(or_introl H)) ltac:(lia) Owned Room input ctxt s0 k p z child (cr+n2w 103)%w lower r ws
D Visit Act Fr ltac:(lia) _ _ Front ltac:(lia) W Initial Body Flow TimeP _).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High;exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals E).
exact(registered_paid_switch buf cell dir floor packet stop owns sel input ctxt s0 k lower p r z child cm
bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit
(ex_intro _ o(conj Out(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ At Pro))))
Nib Sp Pl Bounds Room Cover Incl Initial Body TimeP Act Fr (eq_trans(Cells _ _)Ptr)
(indexed_transfer_tables_same_data entry p _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)Te)
ltac:(now rewrite H) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C)).
Qed.
End TrackCache.
End Qz33c7.

Module Qz33c8.
Import Qz1d6f.
Import Qz3376 Qz3377 Qz3378 Qz248 Qz1ca3.
Import Qz22b1 Qz2252 Qz260f Qz2444 Qz242d Qzd62 Qz17dc Qzf0a Qz3 Qz1b19 Qz1bf Qzdf8 Qz2e3 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz2edb Qz17 Qz946 Qz13a3 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz3213 Qz10a4 Qz31f3 Qz2ff3 Qz3115 Qz1a3 Qzd6c Qz1a51 Qz5 Qz1181 Qz1d Qz96d Qz162 Qz1c8 Qz1ad2 Qz5f Qz4b.
Import Qz2388.
Import Qz3379 Qz337b Qz337c Qz13cd Qz2db.
Import Qz3356 Qz336e Qz3354 Qz336f Qz30d3 Qz18f8 Qz1830 Qzd68 Qzd6b.
Import Qz22 Qz31f8 Qz12f9 Qz9ec.
Import Qz3369 Qz333d Qz336c Qz31f7 Qz45f.
Import Qz314f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz236d Qz236f Qz1a59 Qz224f Qz224e Qzf94 Qzd62 Qz2078 Qzf0a Qzdb Qz3 Qzf6c Qz2f05 Qzf91 Qz2f20 Qz2f07 Qz2f06 Qz13ce Qz1b19 Qz436 Qz1bf Qz46 Qze5 Qz2bf Qz11d2 Qz2e3 Qz473 Qz113c Qzd57 Qz2f21 Qz45b Qz2edb Qz2ed8 Qz1f24 Qz17 Qz946 Qz971 Qz13a3 Qzf88 Qz2076 Qz2ff Qz60f Qz1911 Qz1cd9 Qz31f Qz7e Qz50 Qz51 Qz31f4 Qz31f6 Qz31f3 Qz30b4 Qz30b9 Qz3115 Qz255 Qz1a3 Qzd6c Qz5 Qz1d Qz162 Qzf70 Qz2077 Qz2080 Qz2075 Qz1ad2 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_handler input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
placed_frame_buffer s ev ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout s ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,sel b len ->X b len) ->
(forall en mid,
reached frame_dispatch_call s begin_generic en ->lower<=clock mid ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys en en bs tx msg fence first ->paid_layout_entry en mid rec ->
executing_stack_state en ev rec ->guest_arenas en ->log_between en ev rec ->
Layout en ->G en ->G mid /\driver_stack_placed mid) ->
G t /\driver_stack_placed t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms (_ & _ & Chain) N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Journal InX Push.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:guest_arenas h)by(change(guest_arenas(state_frame h));rewrite Eq;exact Arena).
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(registered_paid_setup cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap (proj1 Inv) Buf Ah Arena Incl Room
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia) ltac:(lia) Eq Seed) Init RM Lay Links W1 W2 Targ InX)as Prefix.
refine(registered_paid_exit cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time ltac:(tauto) Eq Run Flow Ms Fr Gap (proj1 Inv) _ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & R & L);exact(conj Bank(conj Q R)).
- intros pre v en mid val E (tgt & Path0) Data0 Ret Reach Act Same0 Call End Args Live (Q & Reg).
pose proof(proj2(proj2(proj2(Prefix pre None E I))))as LogEq.
pose proof(eq_trans Data0(eq_sym Same0))as Data.
pose proof Live as((Ex & Obs) & _).
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Ex)as St.
assert(Log:log_between en ev rec).
{ intros p Cell;apply(log_between_packet s ev rec (proj1(proj1(proj2 Inv))) p).
change(gas_cell s ev 88=panSem.Word p). rewrite <-(f_equal(fun x=>gas_cell x ev 88)Eq:gas_cell h ev 88=gas_cell s ev 88),<-LogEq.
unfold gas_cell;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:current_chain en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(transport_spill_links s en ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(Ga:guest_arenas en).
{ unfold guest_arenas,arena_pointers;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)). }
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
destruct(registered_sender_tables input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap (proj1 Inv) Arena Lay Links W1 W2 Buf RM Targ Journal h Hit Eq pre E (proj2(proj1 Reg)))as(Tables & LogName & Key).
assert(Knd:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(paid_keys_from_path h pre v en ev f0 tgt bs tx msg fence first Knd (path_mapped _ _ _ _ Ms Hit) Fr Ev Path0 Data0 Args Key)
as(sender & recipient & From & To & Sender & Recipient).
pose proof(eq_trans Same0(eq_sym Data0))as Same.
destruct(evaluate_invariants _ _ _ _ E)as(D0 & _ & B & _).
assert(Pass:forall addr,readable_key bs tx msg fence first pre addr ->readable_key bs tx msg fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx msg fence first addr _ K).
intros other R.
refine(runtime_tables_heap_frame pre en bs tx msg fence first other R _ _ _ _).
- rewrite D0;exact(reached_domain _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first).
{ refine(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(reached_domain _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:readable_paid_keys en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj (Pass sender Sender)(Pass recipient Recipient)))). }
assert(Heap:operand_heap pre en).
{ refine(conj(f_equal snd Same)(conj _(conj _ _))).
- rewrite D0;exact(reached_domain _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst Same:memory en=memory pre). }
refine(Push en mid At (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Call)) Call Ien Jen Keys _ St Ga Log
(pinned_operand cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia) ltac:(lia) Heap Q)
(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre en
(mapped_preserved _ _ _ _ E (path_mapped _ _ _ _ Ms Hit)) Heap Reg)).
refine(paid_layout_opening en en mid ev rec tail root stack (path_mapped _ _ _ _ Ms At) Ga eq_refl Fr Gap St Cs N Log _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj (Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End Qz33c8.

Module Qz33c9.
Import Qz2388.
Import Qz3379 Qz337b Qz337c Qz13cd Qz2db.
Import Qz3356 Qz336e Qz3354 Qz336f Qz30d3 Qz18f8 Qz1830 Qzd68 Qzd6b.
Import Qz22 Qz31f8 Qz12f9 Qz9ec.
Import Qz3369 Qz333d Qz336c Qz31f7 Qz45f.
Import Qz314f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz236d Qz236f Qz1a59 Qz224f Qz224e Qzf94 Qzd62 Qz2078 Qzf0a Qzdb Qz3 Qzf6c Qz2f05 Qzf91 Qz2f20 Qz2f07 Qz2f06 Qz13ce Qz1b19 Qz436 Qz1bf Qz46 Qze5 Qz2bf Qz11d2 Qz2e3 Qz473 Qz113c Qzd57 Qz2f21 Qz45b Qz2edb Qz2ed8 Qz1f24 Qz17 Qz946 Qz971 Qz13a3 Qzf88 Qz2076 Qz2ff Qz60f Qz1911 Qz1cd9 Qz31f Qz7e Qz50 Qz51 Qz31f4 Qz31f6 Qz31f3 Qz30b4 Qz30b9 Qz3115 Qz255 Qz1a3 Qzd6c Qz5 Qz1d Qz162 Qzf70 Qz2077 Qz2080 Qz2075 Qz1ad2 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_quiet_handler input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
placed_frame_buffer s ev ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout s ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
G t /\driver_stack_placed t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms (_ & _ & Chain) N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:guest_arenas h)by(change(guest_arenas(state_frame h));rewrite Eq;exact Arena).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(registered_quiet_setup cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap (proj1 Inv) Bh Ah Arena Incl Room
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia) ltac:(lia) Eq Seed) Init RM Lay Links W1 W2)as Prefix.
refine(registered_quiet_exit cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time Kind Eq Run Flow Ms Fr Gap (proj1 Inv) _ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & R & L);exact(conj Bank(conj(conj Q R)L)).
- intros pre en mid E Data At Args Launch Live (Q & Reg) LogEq Ret Fin.
pose proof Live as((Ex & Obs) & _).
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Ex)as St.
assert(Log:log_between en ev rec).
{ intros p Cell;apply(log_between_packet s ev rec (proj1(proj1(proj2 Inv))) p).
change(gas_cell s ev 88=panSem.Word p). rewrite <-(f_equal(fun x=>gas_cell x ev 88)Eq:gas_cell h ev 88=gas_cell s ev 88),<-LogEq.
unfold gas_cell;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:current_chain en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(transport_spill_links s en ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
exact(registered_quiet_push cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D (reached_trans _ _ _ _ _ _ Site Hit) Op E Data At Args Launch Live Fr Gap Log Cs N (proj1 Work) ltac:(lia) (fun b len W=>Cover b len (or_introl W)) Q Reg).
Qed.
End TrackCache.
End Qz33c9.

Module Qz33ca.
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
Import Qz2226 Qz1d6f Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz352 Qz1bf Qz2b2 Qze5 Qzd8a Qz45b Qz17 Qz90 Qz2ff Qz10 Qzef9 Qz31f Qz7e Qz9ff Qz50 Qz13e8 Qz1919 Qz5 Qz1cd2 Qz1cd3 Qz100d Qzc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section History.
Context {F:Type}(s:state 64 F)(watch:word 64)(P:state 64 F->Prop).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Below:w2n watch+8<=scratchStart.
Hypothesis Transfer:forall x y,operand_heap x y ->P x ->P y.
Let Step:=fun x=>P x /\memory x watch=memory s watch.
Lemma watch_move x y:operand_heap x y ->Step x ->Step y.
Proof.
intros A (I & W);split;[exact(Transfer x y A I)|].
exact(eq_trans(proj2(proj2(proj2 A)) watch Below)W).
Qed.
Lemma watch_same (x y:state 64 F):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq;apply watch_move;apply(operand_heap_frame x x y Eq);repeat split;intros;reflexivity.
Qed.
Definition history_destruction_writers main (start:state 64 F) lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.

Theorem history_destruction_return main (start t:state 64 F) lower ev rec:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->Step s ->history_destruction_writers main start lower ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_flow h y ev Step r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _;exact(watch_move x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(watch_same s h Eq Seed). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
set(Q:=fun y:state 64 F=>Step y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(watch_same x y SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code s);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(proj2 Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
rewrite(f_equal (@memory 64 _) Fin:memory t=memory last).
exact(eq_trans(Words watch ltac:(lia))(proj2 Qz)).
Qed.
End History.
End Qz33ca.

Module Qz33cb.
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
Import Qz1e66 Qz1d6c Qz256a Qz2437 Qz226a Qz24bd Qz242d Qz1a59 Qz109f Qz1502 Qzd59 Qzd62 Qz3 Qz2f5 Qz1 Qz437 Qz436 Qz1bf Qz46b Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz17 Qzdfe Qz2ff Qz60f Qz9e5 Qz19d Qz1db0 Qz7e Qz12f9 Qz50 Qz31f Qz51 Qz3164 Qz31cd Qz31d8 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec Qz6b7.
Import Qz256c.
Import Qz3365 Qz3115 Qz1cba Qz67b Qzf0b Qz9fd Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_placed_word (X:word 64->N->Prop) base len watch input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
witness_cache_after_workspaces start ws ->journal_cache_gap log items item ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->runtime_tables_owning en bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
Step t /\runtime_tables_owning t bs tx msg fence first X /\memory t watch=memory en watch.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old RX Reg Cell Low EndWatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(history_transfer_word_region X base len watch input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Pro RX Reg Cell Low ltac:(lia) EndWatch Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0)
as(_ & Own & Word).
split;[|exact(conj(Own X RX)Word)].
exact(transfer_placed input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient (readable_reserved _ _ _ _ _ _ _ SR) (or_introl RR) Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem history_destruction_transfer_region input ctxt initial k kb ws (X:word 64->N->Prop) base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt & item & address & inner & Pl & Gaps & Loc0 & High & Rs & Sep).
assert(Gap:journal_cache_gap log inner item).
{ intros b0 size0 c size [(-> & ->)|(q & I & Seg)] Piece.
- exact(Loc0 c size Piece).
- pose proof(Sep q I c size b0 size0 (or_intror(or_intror Piece))Seg)as Away.
unfold segment_apart in *;tauto. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate Read].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(move_placed_word X base len watch input ctxt initial k s ws item inner address (w2n tx) kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Work Gap U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(destruction_same bs pl rows n bo arr tx log buf address msg fence first (w2n tx) kb ws item inner Before After x y eq_refl (conj Rs Pl))
(preserve_reservations_frame x y _ _ _ _ _ eq_refl X Rt) Reg Cell Low EndWatch)as((Rnew & Pnew) & Rz & Word).
split;[split;[exact Rz|]|exact Word].
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
Qed.

Theorem history_destruction_transfer input ctxt initial k kb ws (X:word 64->N->Prop) base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n watch+8<=w2n tx ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch.
exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Reg Cell Low (or_introl EndWatch)).
Qed.
End Qz33cb.

Module Qz33cc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1d6c Qz22b1 Qz24bb Qz225b Qz242d Qz1a59 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz1bf Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz1aa8 Qz1aa4 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz3164 Qz3156 Qz2041 Qz1a3 Qz5 Qz100d Qz1d.
Import Qz31cb Qz334c Qz2fdd Qz3014 Qz3115 Qz1aa7 Qzf0b Qz1cb2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem history_destruction_getter input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z /\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
destruct Old as(Rt & item & address & inner & Pl & Gaps & Loc0 & High & Rs & Sep).
destruct(destruction_getter input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first (w2n tx) ws item inner
D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound (conj Rs Pl))as((Rnew & Pnew) & _).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.

assert(Query:receipt_query y bs tx key).
{ destruct Key as[SepKey|New];[now left|right].
exact(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I))). }
pose proof(owning_state_frame x y bs tx msg fence first X eq_refl Rt)as Ry.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Visit.
split.
- split.
+ exact(proj1(receipt_getter_packet X input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry)).
+ exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_getter_tracked input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry).
Qed.
End Qz33cc.

Module Qz33cd.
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
Import Qz221e Qz2264 Qz2563 Qz2226 Qz1a59 Qz101c Qz319 Qzdb Qz3 Qz2a5 Qz1afd Qz352 Qz1f52 Qze5 Qz1b09 Qzd8a Qzd57 Qz1c2b Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz3164 Qz31c8 Qz1b90 Qz1b0a Qz5 Qz67b Qz9fd Qz657 Qz100d Qz152 Qzda Qz162 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qzf0b.
Lemma history_deletion_word {F}(s h x t:state 64 F) ev rec tail bs tx msg fence first hp site args body ls rt ret
(X:word 64->N->Prop) (watch:word 64):
runtime_tables_owning x bs tx msg fence first X ->(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
memory t watch=memory x watch.
Proof.
intros RT Low M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101c.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.

destruct RT as(ptr & old & fresh & warm & Now & _ & _ & _ & TF & FM & MF & FH & _).
refine(deletion_protected_word s y t ev tx msg hp watch tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) base len Seg)as(Own & Above);left;lia.
Qed.
End Qz33cd.

Module Qz33ce.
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
Import Qz1d6c Qz2261 Qz2226 Qz2260 Qz257f Qz222b Qz24c5 Qz24c7 Qz242d Qz1a59 Qz1f4f Qz24cd Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1f52 Qz1bf Qz1b09 Qzd8a Qz22 Qz2ece Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz31c9 Qz31cd Qz1a3 Qz1a51 Qz5 Qz67b Qz1181 Qz9fd Qz100d Qz1d.
Import Qz33cd Qz3115 Qz24ce Qz3164 Qz50 Qz31f Qzf0b Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem history_destruction_deletion_region input ctxt initial k kb ws X (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rx & item & address & inner & Pl & Gaps & Loc0 & High & Rs & Sep).
assert(SepRows:forall q,List.In q inner ->apart_from(packet_allocations s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,packet_allocations s ev p len ->forall c sz,instance_segments item c sz ->segment_apart p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rtmp.
refine(runtime_tables_heap_frame u w bs tx msg fence first owns (Pre owns Rtmp) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rtmp.
exact(proj1(emit_relocation_step input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv A C))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s u ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).

pose proof(lreach_reached _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(saved_emitter input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Packet Log Header
(preserve_reservations_trans s u y _ _ _ _ _ Pre (preserve_reservations_frame u y _ _ _ _ _ eq_refl)) R). }
destruct(indexed_readable_destruct_deletion_input input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
split.
- split.
+ exact(proj1(deletion_call_reserved s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr Chain Ptr ltac:(lia) ltac:(lia) Packet Cov Dom Cells Hx At Here En Call) Prev X R0).
+ destruct(deletion_call_placed s h x z pl rows n bo arr log buf address (w2n tx) kb ws item inner ev rec tail bs tx msg fence first hp site args body ls rt v
Before After SepRows SepCache Prev (conj Rs Pl) Mh Eh Fr Chain Ptr ltac:(lia) ltac:(lia) Packet Cov
Dom Cells Hx At Here En Call)as((Rnew & Pnew) & _).
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_deletion_word s h x z ev rec tail bs tx msg fence first hp site args body ls rt v X watch Rx Low
Mh Eh Fr Chain Ptr ltac:(lia) ltac:(lia) Packet Cov Dom Cells Hx At Here En Call).
Qed.

Theorem history_destruction_deletion input ctxt initial k kb ws X (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
w2n watch+8<=w2n tx ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low.
exact(history_destruction_deletion_region input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log R0 Incl (or_introl Low)).
Qed.
End Qz33ce.

Module Qz33cf.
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
Import Qz1d6c Qz2226 Qz2260 Qz257f Qz222b Qz24c5 Qz242d Qz1a59 Qz1f4f Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1f52 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz3164 Qz31cd Qz31cf Qz1a3 Qz5 Qz67b Qz1181 Qz9fd Qz100d Qz1d.
Import Qz31d0 Qz3115 Qz21e7 Qz2580 Qz24cd Qz50 Qz31f Qzf0b Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem history_destruction_emit_region input ctxt initial k kb ws X (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt & item & address & inner & Pl & Gaps & Loc0 & High & Rs & Sep).
assert(SepRows:forall q,List.In q inner ->apart_from(packet_allocations s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,packet_allocations s ev p len ->forall c sz,instance_segments item c sz ->segment_apart p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
destruct(destruction_emit input ctxt initial k address (w2n tx) kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here (conj Rs Pl) En Call Bound)as((Rnew & Pnew) & _).
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(lreach_reached _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(emit_relocation_step input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.

pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:preserves_reservations s y bs tx msg fence first).
{ intros owns RT;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns RT))). }
split.
- split.
+ exact(saved_emitter input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Visit Fr Ex Packet Res Header Pre Call X R0).
+ exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- destruct Rt as(hp & os & fs & ws0 & Ptr & _ & Max & _ & Tx & Fm & Mf & Fh & _).
refine(emitter_older_word input ctxt initial k y z ev hp v watch D M0 Visit Fr Ex Ptr Max ltac:(lia) _ Call).
refine(separated_vector_frame s y ev rec l watch Packet Fr Slot Header _ _).
+ change(w2n hp<=scratchStart)in Max;lia.
+ intros data cap Data Size Small Heap;left;destruct(Res l data cap Slot Data Size Small Heap)as(Above & _);lia.
Qed.

Theorem history_destruction_emit input ctxt initial k kb ws X (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
w2n watch+8<=w2n tx ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low.
exact(history_destruction_emit_region input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl (or_introl Low)).
Qed.
End Qz33cf.

Module Qz33d0.
Import Qz162.
Import Qz3265.
Import Qz336a Qz3338 Qz3313 Qz30fd Qz333a Qz18a4 Qz189c Qz1f23 Qzef9 Qz1f2a Qz20d2 Qz2231 Qz1ad8 Qz13e5 Qz2f5 Qz13e7 Qzd68 Qze5.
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
Import Qz1d6c Qz2233 Qz2195 Qz218e Qzd62 Qzdb Qz3 Qz1 Qzd91 Qz46 Qzd57 Qz17 Qz13a3 Qz2ff Qz31f Qz7e Qz3164 Qz1a70 Qz5 Qz9fd Qz100d Qz4b.
Import Qz31cc Qz334d Qz3115 Qz21c3 Qzf0b Qzd6b Qz1bf9 Qz18bb Qz1aa7 Qz67b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Context (cell dir:word 64)(floor:N)(packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun u:state 64 F=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u.
Let Reads:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=F).
Lemma registered_destruct_warm (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
(forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
(forall p len,X p len ->owns p len) ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->G x ->Reads x ->startup_stack x ev rec ->
Step z /\G z /\Reads z /\startup_stack z ev rec.
Proof.
intros Sub Incl M B At Here En Run Old Reg Rx Stack.
destruct(history_destruction_warm o bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run Old)as(Post & Keep).
split;[exact Post|].
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
assert(Key:has_word y(strlit "addr")(ev+n2w 240)%w)by reflexivity.

assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(registered_address bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run S152 Hi
ltac:(now rewrite Bytes) BsO TxO FenceO (warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl (conj(proj1 Reg)(conj(proj2 Reg)(covered_incl x dir _ _ X owns Incl Rx)))))as(Rz & Lz & _).
split;[exact(conj Rz Lz)|].
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X y z Mx (covered_same _ _ _ _ x y eq_refl Rx) _ Dom Byte _ _ _).
+ intros q H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(checked_success_heap_growth (function_body guestFn_warm_address) y z hp (Some(panSem.Return v))
ltac:(vm_compute;reflexivity) Mx Hp Al Lim Run Logic.I)as(top & Pt & _ & Grow & _).
exists top;auto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_warm_address,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_warm_address,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ intros p len O _ _ q Cell;exact(Keep p len q O Cell).
- refine(startup_stack_above y z ev rec scratchStart Fr Pf _
(Qz20d2.warm_address_above y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run) (startup_stack_data x y ev rec eq_refl Stack)).
intros k In.
destruct(warm_address_event y z ev a _ v Fr Mx Act S168 Key Run)
as[Same|(entry & fin & ret & Start & End & T & K & V & SetCall)].
+ now rewrite(f_equal (@globals 64 _) Same:globals z=globals y).
+ rewrite(f_equal (@globals 64 _) End:globals z=globals fin).
assert(C:code entry=guest_table)by exact(eq_trans(f_equal (@code 64 _) Start)(proj1 Mx)).
rewrite(htab_set_frame_keys entry fin _ C SetCall k In).
now rewrite(f_equal (@globals 64 _) Start:globals entry=globals y).
Qed.
End Warm.
End Qz33d0.

Module Qz33d1.
Import Qz13a3.
Import Qz33cc Qz1f23.

Import Qzd6c.
Import Qz3373 Qz212f.
Import Qz334a Qz3265 Qz30fd Qzc77 Qz13e5 Qz2f5 Qz13e7 Qz162 Qz1ebf Qz1606.
Import Qz242d Qz2480 Qz2ee2 Qz13d6 Qz436 Qz1bf Qze5 Qz1cb4 Qz1cb1 Qz22 Qz1192 Qz1bed Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz2f0b Qz2ee1 Qz2f0a Qz60f Qz7e Qz51 Qz334c Qz2e67 Qz2e6a Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz2f8c Qz1d Qz4b.
Import Qz3344 Qz3345 Qz3346 Qz30d3 Qzd6b Qzd68 Qzd62 Qz18a4 Qz189c Qz1830 Qz333a Qz2e8f Qz13e8 Qz13e9 Qz9ec Qz2640 Qzef9 Qz45b Qz18f8 Qz50 Qz13ce.

Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1d6c Qz22b1 Qz24bb Qz225b Qz242d Qz1a59 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz1bf Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz1aa8 Qz1aa4 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz3164 Qz3156 Qz2041 Qz1a3 Qz5 Qz100d Qz1d.
Import Qz31cb Qz334c Qz2fdd Qz3014 Qz3115 Qz1aa7 Qzf0b Qz1cb2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem registered_destruction_getter input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output start main sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
C x ->G x ->R x ->startup_stack x ev rec ->C z /\G z /\R z /\startup_stack z ev rec.

Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound G R (out & Init & Origin) Nib Sp Pl Bounds GapKey Room Cover Old Reg Covered Stack.
destruct(history_destruction_getter input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old)as(Post & Keep).
split;[exact Post|].
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.

pose proof Bounds as(_ & JB & BA & AT & AF).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Visit.
assert(O:under_output start (function_body guestFn_get_account) y)
by(exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Origin Path))).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
assert(K:readable_key bs tx msg fence first y key).
{ destruct Key as[Sep|New];[now left|right]. exact(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New). }
split.
- destruct K as[Sep|Created].
+ refine(linked_getter_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key
D U P Nib Sp Pl ltac:(lia) ltac:(lia) O Visit Run Bound Room Cover A _ (proj1 Gy)(proj2 Gy)).
intros call dst Rc Lc Slot.
exact(separated_account_query call bs pl rows n bo arr tx log builder msg fence first dst key
(runtime_subset call bs tx msg fence first _ owns Rc (fun p len H=>Cover p len(or_introl H))) Lc GapKey Slot Sep).
+ exact(created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key
D U P Nib Sp Pl ltac:(lia) ltac:(lia) O Visit Run Bound Room Cover A Created (proj1 Gy)(proj2 Gy)).
- split.
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X x z Mx Covered _ Dom Byte _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_get_account) y z (w2n hp) _ (proj1 Mx)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
* intros base len Own High _ watch Cell;apply Keep;split;[unfold contained_word in Cell;lia|exists base,len;auto].
+ destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Stack as(_ & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Top).
pose proof(proj1 I)as Live.
pose proof(proj2(proj2 I))as Reads.
pose proof(readable_key_reads bs tx msg fence first y key K Reads)as Query.
assert(Phase:readable_phase true y tx key).
{ destruct Query as[[L|H]|[R0 _]].
- left;right;exact(indexed_low_read y bs pl rows n bo arr tx log builder msg fence first key Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R0. }
refine(startup_stack_above y z ev rec (w2n ev) Fr (N.le_refl _) _ _ (startup_stack_data x y ev rec eq_refl Stack)).
* intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exact(get_account_frame_keys y z _ (proj1 Mx) Run _ (or_introl eq_refl)).
-- exact(get_account_frame_keys y z _ (proj1 Mx) Run _ (or_intror(or_introl eq_refl))).
-- exact(get_account_frame_keys y z _ (proj1 Mx) Run _ (or_intror(or_intror(or_introl eq_refl)))).
-- exact(get_account_frame_keys y z _ (proj1 Mx) Run _ (or_intror(or_intror(or_intror eq_refl)))).
-- pose proof(get_account_returns_scratch y z sp v Mx Ptr Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Ptr].
* intros q Big;exact(readable_account_high input ctxt s0 k y z v q sp lower bs pl rows n bo arr tx log builder msg fence first
D Visit Live key Phase A Ptr ltac:(lia) (N.le_trans _ _ _ (proj1 Fr)Big) U P Run Bound).
Qed.
End Qz33d1.

Module Qz33d2.
Import Qz13a3.
Import Qz33cc Qz1f23.

Import Qzd6c.
Import Qz3373 Qz212f.
Import Qz334a Qz3265 Qz30fd Qzc77 Qz13e5 Qz2f5 Qz13e7 Qz162 Qz1ebf Qz1606.
Import Qz242d Qz2480 Qz2ee2 Qz13d6 Qz436 Qz1bf Qze5 Qz1cb4 Qz1cb1 Qz22 Qz1192 Qz1bed Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz2f0b Qz2ee1 Qz2f0a Qz60f Qz7e Qz51 Qz334c Qz2e67 Qz2e6a Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz2f8c Qz1d Qz4b.
Import Qz3344 Qz3345 Qz3346 Qz30d3 Qzd6b Qzd68 Qzd62 Qz18a4 Qz189c Qz1830 Qz333a Qz2e8f Qz13e8 Qz13e9 Qz9ec Qz2640 Qzef9 Qz45b Qz18f8 Qz50 Qz13ce.

Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1d6c Qz22b1 Qz24bb Qz225b Qz242d Qz1a59 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz1bf Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz1aa8 Qz1aa4 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz3164 Qz3156 Qz2041 Qz1a3 Qz5 Qz100d Qz1d.
Import Qz31cb Qz334c Qz2fdd Qz3014 Qz3115 Qz1aa7 Qzf0b Qz1cb2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Import Qz1e66 Qz1d6c Qz256a Qz2437 Qz226a Qz24bd Qz242d Qz1a59 Qz109f Qz1502 Qzd59 Qzd62 Qz3 Qz2f5 Qz1 Qz437 Qz436 Qz1bf Qz46b Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz17 Qzdfe Qz2ff Qz60f Qz9e5 Qz19d Qz1db0 Qz7e Qz12f9 Qz50 Qz31f Qz51 Qz3164 Qz31cd Qz31d8 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec Qz6b7.
Import Qz256c.
Import Qz3365 Qz3115 Qz1cba Qz67b Qzf0b Qz9fd Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).

Import Qz33cb Qz3364 Qz24c3 Qz222a Qz2de5 Qz9fd Qz4ac.
Theorem registered_destruction_transfer input ctxt initial k kb ws (X:word 64->N->Prop) cell dir floor packet stop (owns:word 64->N->Prop) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
creation_journal_names s log ->startup_stack s ev rec ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output boot main s ->input_nibble_order boot pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->startup_stack x ev rec ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D boot main builder Work Sys U P Before After M Fetch B Loc Order Floor Time Init (Journal & Cap) AtStart G R (out & Out & Origin) Nib Sp Pl Bounds GapKey Room Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
pose proof Bounds as(_ & JB & BA & AT & AF).
assert(Words:forall base len watch,X base len ->contained_word base len watch ->
w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros base len watch O C Above End.
exact(history_destruction_transfer input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work O C ltac:(lia) ltac:(destruct C;lia) Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split.
{ destruct Covered as(hp & parts & records & zones & index & H & Seed & Read).
destruct(Read (table_address index) 88 (or_intror(or_introl(conj eq_refl eq_refl))))as(O & Lo & Hi).
exact(proj1(Words _ _ (table_address index) O ltac:(unfold contained_word;lia) Lo Hi)). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
assert(Cx:FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity))).
{ assert(Keep:keeps_key(strlit "journal_cap")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj2 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal_cap"))Eq)Cap). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate Read].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Seg.
pose proof(reached_trans _ _ _ _ _ _ Sys Seg)as Visit.
pose proof(readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR)as Sy.
split.
{ pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
exact(destruct_move_registered input ctxt initial k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key (ev+n2w 240)%w
D U P Nib Sp Pl ltac:(lia) ltac:(lia) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Origin Seg))) Visit Room Cover
eq_refl eq_refl Sy RR (conj Jx Cx) Bounds GapKey (proj1 Gy) Call Bound (proj2 Gy)). }
split.
+ destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X x z Mx Covered _ Dom Byte _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_move_ether) y z (w2n hp) _ (proj1 Mx)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Call)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_move_ether,y)(proj1 Mx) _ _ _ Call);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_move_ether,y)(proj1 Mx) _ _ _ Call);vm_compute;reflexivity.
* intros base len Own High End watch Cell;exact(proj2(Words base len watch Own Cell High End)).
+ destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Stack as(_ & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _).
pose proof AtStart as(_ & _ & _ & b0 & ht0 & cap0 & fp0 & sp0 & _ & _ & _ & _ & _ & _ & _ & P0 & F0 & _ & Le & Top).
destruct(readable_move_records input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key (ev+n2w 240)%w
D U P Visit Call Bound (indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl Sy RR)as(_ & _ & _ & _ & High).
refine(startup_stack_above y z ev rec (w2n ev) Fr (N.le_refl _) _ _ (startup_stack_data x y ev rec eq_refl Stack)).
* intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];try (apply(move_start_keys y z _ (proj1 Mx) Call);cbn[move_keys List.map List.In];tauto).
transitivity(Some(ValWord sp));[exact(move_start_scratch y z sp v Mx Ptr Call)|symmetry;exact Ptr].
* intros q Big;pose proof(N.le_trans _ _ _ (proj1 Fr)Big)as Hi.
refine(High q Hi (destruct_witness_cell input ctxt initial k h q lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi _ move y z _ Into Call Bound)).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exists fp0,sp0;repeat split;try assumption;lia.
Qed.
End Qz33d2.

Module Qz33d3.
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
Theorem registered_destruct_cells {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm sel:
mapped s ->owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
caller_table_links s ->covered_reads dir (w2n arr+128) (w2n tx) sel s ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links t /\covered_reads dir (w2n arr+128) (w2n tx) sel t.
Proof.
intros M Layout (_ & Cat) Links C0 End Al Grow Keys Dom Byte Keep Low.
pose proof C0 as(h & parts & records & zones & ix & Ptr & Frozen & Span).
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+ refine(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
+ refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx) parts records zones ix M Cat Layout Cold End (proj1 Grow) (Keys _ _) (Keys _ _) Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;apply Low;pose proof(Span b len P)as(_ & _ & Hi).
unfold contained_word in C;lia.
- split;[exact(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns Layout Cold End (proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links)|].
refine(covered_band dir tx (w2n arr+128) sel s t M C0 _ Dom Byte (Keys _ _) (Keys _ _) _).
+ intros h0 P0;unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-;exists top;exact(conj End(proj1 Grow)).
+ cbn;tauto.
+ cbn;tauto.
+ intros base len Own High Hi watch Cell;apply Low;unfold contained_word in Cell;lia.
Qed.
End Qz33d3.

Module Qz33d4.
Import Qz33d3.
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

Import Qz3268 Qz3265 Qz333a Qz33cf Qz228d Qz2227 Qzef9 Qz1f23 Qz281b.
Import Qz1cb6 Qz1cba Qz2565 Qz2581 Qz221b Qz21e5 Qz2582 Qz2583 Qz2580 Qz20b9 Qz21b3 Qz24a3 Qz1f41 Qzd62 Qzdb Qz3 Qz2f5 Qz2a5 Qze5 Qz1b09 Qzd8a Qzd57 Qz11fa Qz17 Qz2ff Qz7e Qz1a51 Qz5 Qz67b Qz1d Qz162.
Import Qz46 Qz1a55 Qz1a5e Qz21e7 Qz13e7 Qz19a2 Qz1175 Qz19b1.
Import Qz270b Qz1a6b.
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
Import Qz1d6c Qz2226 Qz2260 Qz257f Qz222b Qz24c5 Qz242d Qz1a59 Qz1f4f Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1f52 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz3164 Qz31cd Qz31cf Qz1a3 Qz5 Qz67b Qz1181 Qz9fd Qz100d Qz1d.
Import Qz31d0 Qz3115 Qz21e7 Qz2580 Qz24cd Qz50 Qz31f Qzf0b Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem registered_destruction_emit input ctxt initial k kb ws X cell dir floor packet (stop:word 64) (owns:word 64->N->Prop) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->

reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
(forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->startup_stack x ev rec ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D boot main builder Res R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G R Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros watch End;exact(history_destruction_emit input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(lreach_reached _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(emit_relocation_step input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.

pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:preserves_reservations s y bs tx msg fence first).
{ intros X0 RT;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl X0 (proj1(Rel X0 RT))). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as ((Runtime & Cat) & Links).
destruct Runtime as(hp & old & fresh & warm & Layout).
pose proof Layout as(H & Align & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tr & Wm & Gr & ND & Bounds).
assert(Lay:runtime_lookup_layout y bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(conj H(conj Align(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wm _))))))))))))).
split;[split;[|exact(proj2 Gr)]|split;[exact ND|intros p len O;exact(Bounds p len(Cover p len O))]].
intros r I;destruct(proj1 Gr r I)as(Ready & Apart).
exact(conj Ready(fun b1 len p bytes O=>Apart b1 len p bytes(Cover b1 len O))). }
destruct(transfer_log_frontier y z _ hp v (or_introl eq_refl) Mx H Align Lim Call)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)key=FLOOKUP(globals y)key).
{ intros key [<-|[<-|[<-|[<-|[]]]]];lazymatch goal with |- FLOOKUP _ ?key=_ =>
exact(full_globals_sound _ _ (preserves_key_sound key 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) y z _ (proj1 Mx) Call) end. }
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory z a=memory y a).
{ intros a0 Cell;exact(emitter_lookup_word input ctxt initial k s y z ev rec l hp v a0 bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M0 Visit Fr Ev Ex Packet Slot Header After Res Pre Lay (or_introl Cell) Call). }
destruct(registered_destruct_cells y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) hp top old fresh warm X
Mx Layout (proj1(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg))
Links (covered_same dir (w2n arr+128) (w2n tx) X x y eq_refl Covered) Pt Al Span Keys Dom Byte Keep
(fun p H0=>proj2(Words p H0)))as(Gz & Lz & Rz).
split;[exact(conj Gz Lz)|split;[exact Rz|]].
- refine(startup_stack_above y z ev rec (w2n ev) Fr (N.le_refl _) _ _ (startup_stack_data x y ev rec eq_refl Stack)).
+ intros key [<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with |- FLOOKUP _ ?key=_ =>
exact(full_globals_sound _ _ (preserves_key_sound key 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) y z _ (proj1 Mx) Call) end.
+ intros a0 Above;exact(emitter_band_word input ctxt initial k y z ev hp v a0 D M0 Visit Fr Ex H Lim
(or_intror(N.le_trans _ _ _ (proj1 Fr)Above)) (upper_vector_frame s x ev rec a0 Packet Fr Header Above) Call).
Qed.
End Qz33d4.

Module Qz33d5.
Import Qz13e7.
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
Import Qz221e Qz2264 Qz2226 Qz1a59 Qz24cd Qz18ac Qz1af6 Qz101c Qz319 Qzdb Qz3 Qz1 Qz1afd Qz1aec Qz1aef Qz1ab6 Qz1ac6 Qz352 Qz16f4 Qz46 Qze5 Qz1b09 Qzd8a Qz1c2b Qz1c14 Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz1b90 Qz1b0a Qz19b7 Qz5 Qz1ab4 Qz657 Qz100d Qz152 Qzda Qz162 Qz1a2 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz24ce Qz33d3 Qzef9 Qz1f23 Qz30fd Qz18a4 Qz189c Qz281b Qz2f5 Qz2a5 Qzd5f Qzd8a.
Import ListNotations.
Theorem registered_deletion_step {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret pl rows n bo arr log buf cell dir floor owns packet bytes sel:
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
gas_cell s ev 136=Word tab ->scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
w2n rec+104<=w2n oo ->Qz221e.covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,bounded_deletion_cell s tab a ->memory x a=memory s a) ->
mapped x ->heap_in_range x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
preserves_reservations s x bs tx msg fence first ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=F) in
frame_record ev ->G x ->Read x ->startup_stack x ev rec ->G t /\Read t /\startup_stack t ev rec.
Proof.
intros Res H Msg Tx Pub Order R BoundRec Step Dom Keep M (h & P & Lo & Max & A) T K V Run.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(heap_fold x h z P Z)as Id;subst z.
assert(Rx:deletion_ready x tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & Bound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(setter_keeps_frontier (w2n h)x t _ M (ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment x t _ M (ex_intro _ h(conj P A))Run Logic.I)as(q & Q & Al);rewrite Pt in Q;injection Q as <-.
intros Pre Low G Read Fr ((Tables & Cat) & Links) C0 Stack.
pose proof Tables as(h0 & old & fresh & warm & Layout).
pose proof(heap_fold x h h0 P (proj1 Layout))as Eq0;subst h0.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Keys:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)nm=FLOOKUP(globals x)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];lazymatch goal with |- FLOOKUP _ ?name=_ =>
exact(full_globals_sound _ _ (preserves_key_sound name 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) x t _ (proj1 M) Run) end. }
assert(Post:registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links t /\Read t).
{ refine(registered_destruct_cells x t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes h top old fresh warm sel
M Layout (conj Tables Cat) Links C0 Pt Al (conj More Cap) Keys D Byte _ Low).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & W & Gr & _).
intros a A0.
assert(Fz:frozen_lookup x h bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(frozen_lookup_below x h bs tx msg fence first owns Tables P a Fz)as Bound.
apply(deletion_step_low x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->gas_cell x tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite frame_slot_offset by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(deletion_reserved_clear s x h owns ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a
Res H Pub Order R (N.le_trans _ _ _ Bound Max) Pre Fz keys nodes ord cap A1 A2 A3 A4 Small).
}
destruct Post as(Reg & L & New).
split;[exact(conj Reg L)|split;[exact New|]].
refine(startup_stack_above x t ev rec (w2n ev) Fr (N.le_refl _) _ _ Stack).
- intros nm [<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with |- FLOOKUP _ ?name=_ =>
exact(full_globals_sound _ _ (preserves_key_sound name 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) x t _ (proj1 M) Run) end.
- intros p Big;refine(deletion_step_keep x t tab ok on oo key p oc size stride value ret Rx M T K V Run (N.le_trans _ _ _ (proj1 Fr)Big) _).
destruct Order as(Floor & O & N & Kt & Tab);unfold table_apart,seg_apart;lia.
Qed.
End Qz33d5.

Module Qz33d6.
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
Import Qz221e Qz2264 Qz2226 Qz1a59 Qz24cd Qz18ac Qz1af6 Qz101c Qz319 Qzdb Qz3 Qz1 Qz1afd Qz1aec Qz1aef Qz1ab6 Qz1ac6 Qz352 Qz16f4 Qz46 Qze5 Qz1b09 Qzd8a Qz1c2b Qz1c14 Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz1b90 Qz1b0a Qz19b7 Qz5 Qz1ab4 Qz657 Qz100d Qz152 Qzda Qz162 Qz1a2 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz33d5 Qzef9 Qz30fd Qz18a4 Qz189c Qz333a Qz33ce.
Import Qz1d6c Qz2261 Qz2226 Qz2260 Qz257f Qz222b Qz24c5 Qz24c7 Qz242d Qz1a59 Qz1f4f Qz24cd Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1f52 Qz1bf Qz1b09 Qzd8a Qz22 Qz2ece Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz31c9 Qz31cd Qz1a3 Qz1a51 Qz5 Qz67b Qz1181 Qz9fd Qz100d Qz1d.
Import Qz33cd Qz3115 Qz24ce Qz3164 Qz50 Qz31f Qzf0b Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem registered_deletion_call(s h x t:S)ev rec tail bs tx msg fence first hp site args body ls rt ret pl rows n bo arr log buf cell dir floor owns packet (stop:word 64) sel:
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
Qz221e.covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
preserves_reservations s x bs tx msg fence first ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
G x ->Read x ->startup_stack x ev rec ->G t /\Read t /\startup_stack t ev rec.
Proof.
intros M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101c.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.
intros Pre Low G Read Reg Covered Stack.
exact(registered_deletion_step s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key (Word val) ret
pl rows n bo arr log buf cell dir floor owns packet (w2n stop-w2n packet) sel
Res H Msg Tx Pub Order R BoundRec Sy Dom (fun a D=>Keep tab Pub a (or_intror(or_intror D))) Mu Heap T K V Run
(preserve_reservations_trans s x y _ _ _ _ _ Pre (preserve_reservations_frame x y _ _ _ _ _ eq_refl)) Low Fr
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)
(covered_same dir (w2n arr+128) (w2n tx) sel x y eq_refl Covered)(startup_stack_data x y ev rec eq_refl Stack)).
Qed.

Theorem registered_destruction_deletion input ctxt initial k kb ws X cell dir floor packet (stop:word 64) (owns:word 64->N->Prop) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->

reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->startup_stack x ev rec ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D boot main builder Log R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G Read.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros watch End;exact(history_destruction_deletion input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre own0 Rtmp.
refine(runtime_tables_heap_frame u w bs tx msg fence first own0 (Pre own0 Rtmp) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path own0 Rtmp.
exact(proj1(emit_relocation_step input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path own0 Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv A C))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s u ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).

pose proof(lreach_reached _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(saved_emitter input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Packet Log Header
(preserve_reservations_trans s u y _ _ _ _ _ Pre (preserve_reservations_frame u y _ _ _ _ _ eq_refl)) R). }
destruct(indexed_readable_destruct_deletion_input input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
exact(registered_deletion_call s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
pl rows n bo arr log buf cell dir floor owns packet stop X
Mh Eh Fr Chain Ptr ltac:(lia) ltac:(lia) Packet Cov Dom Cells Hx At Here En Call Prev (fun p H0=>proj2(Words p H0))
Reg Covered Stack).
Qed.
End Qz33d6.

Module Qz33d7.
Import Qz2226 Qz190d Qz1be Qz484 Qz2df Qz50 Qz4c Qz46 Qzdb Qz4d.
Import Qz214a Qz2169 Qz2168 Qzef9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz464 Qz1d6f Qz2148 Qz2149 Qz109f Qz3 Qz2f5 Qz352 Qze5 Qz2bf Qz45b Qz45f Qz1c2b Qz195d Qz17 Qz946 Qz944 Qz2ff Qz945 Qz51 Qz31f Qz7e Qz1233 Qz1a3 Qz5 Qz100d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_leaf_stack {F}(h x z:state 64 F) ev rec q r:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
destruct_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->startup_stack x ev rec ->startup_stack z ev rec.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
exact(startup_stack_data x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(sstore_stack_cells_keep x z ev rec (proj2(store_keeps_bindings _ _ _ _ Run)) _ Live).
intros j J;unfold Qzdb.gas_cell.
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem destruct_joint_flow {F}(h t:state 64 F) ev rec (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->startup_stack x ev rec ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z /\startup_stack z ev rec) ->
P h ->startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t /\startup_stack t ev rec.
Proof.
intros M Ev Fr Move Write Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h (fun u=>P u /\startup_stack u ev rec) destruct_leaf destruct_calls M _ _ _ destruct_checked r t (conj Init Entry) Run _).
- intros x y Mx Eq D B (Px & Sx);split;[|exact(startup_stack_data x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L (Px & Sx) Body Flow.
split;[|exact(destruct_leaf_stack h x z ev rec q o (proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(destruct_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L (Px & Sx) En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|exact(startup_stack_data x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ split;[|exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)Px).
+ apply bool_decide_spec in Mask;subst f.
split;[exact(Move x z Mx(binding_heap x ev (strlit "to_address_masked") args 0 body ls rt o z eq_refl Mx Fr (Active site x L) En Body Flow)Px)|].
destruct(quiet_call_finishes_as_return x z (strlit "to_address_masked") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) En Body Flow)as(v & ->).
assert(Look:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Look)as ->.
pose proof Fr as(_ & Hi & _);change scratchEnd with 2965299200 in Hi.
destruct(to_address_masked_writes (set_locals ls(dec_clock x)) z ev v (proj1 Mx) (Active site x L)
ltac:(change(dimword 64)with 18446744073709551616;lia) Body)as(G & W).
refine(sstore_stack_cells_keep x z ev rec G _ Sx).
intros j J;unfold Qzdb.gas_cell;apply W;left;cbn[List.In]in J.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz33d7.

Module Qz33d8.
Import Qz33d7 Qz2226.
Import Qzef9.
Import Qz2ff.
Import Qzd6c Qzd6b Qz333b.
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
Import Qz2485 Qz1f13 Qz20fd Qz2492 Qz2132 Qz2135 Qz214a Qz2136 Qz1f0f Qz2157 Qzd62 Qz3 Qz352 Qze5 Qzd57 Qz45b Qz1c2b Qz17 Qzdfe Qz31f Qz7e Qz3115 Qz313b Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Import Qz313d Qz31a6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qz13e8 Qz2e8f Qz3188 Qz333c Qz333a Qz3265 Qz30fd Qzd62 Qz18a4 Qz189c Qz18f8 Qzd68 Qz162 Qz4b Qz50 Qz67b.

Import Qz3336 Qz1916 Qz1a73 Qz1d6f.
Theorem registered_destruct_flow (h t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G x /\Read x in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->mapped h ->frame_record ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->I x ->startup_stack x ev rec ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z /\startup_stack z ev rec) ->
I h ->startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t /\startup_stack t ev rec.
Proof.
intros builder G Read I Sub Room M Fr Before After Writers Init Stack Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max)) Rx)|].
intro C;refine(covered_band dir tx (w2n arr+128) sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q (_ & Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->operand_heap x y ->I x ->I y).
{ intros x y Mx Op (Pre & Rx & C).
pose proof Op as(Gl & D & B & W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl) W Rx)as(Ry & Cy).
exact(conj(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
exact(destruct_joint_flow h t ev rec I r lower M (proj1 Stack) Fr Move Writers Init Stack Run Good Time).
Qed.
End Qz33d8.

Module Qz33d9.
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
Import Qz1d6c Qz2226 Qz2260 Qz257f Qz222b Qz24c5 Qz242d Qz1a59 Qz1f4f Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1f52 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz3164 Qz31cd Qz31cf Qz1a3 Qz5 Qz67b Qz1181 Qz9fd Qz100d Qz1d.
Import Qz31d0 Qz3115 Qz21e7 Qz2580 Qz24cd Qz50 Qz31f Qzf0b Qz162.
Import Qz33ca Qz33cb Qz336a Qz3373 Qz33cc Qz33ce Qz33cf Qz12f9 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).

Import Qz33d0 Qz3374 Qz33d1 Qz33d2 Qz33d4 Qz33d6 Qz33d8 Qz30d3 Qz1830 Qz18f8 Qz30fd Qz18a4 Qz189c Qzd68 Qzd6b Qz13a3 Qzef9 Qz45b Qz9ec Qz2226.
Theorem registered_destruction_body input ctxt initial k kb ws (X:word 64->N->Prop) cell dir floor packet stop (owns:word 64->N->Prop) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
creation_journal_names s log ->startup_stack s ev rec ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output boot main s ->input_nibble_order boot pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,X p len ->owns p len) ->
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
forall h t r,reached main s opcode h ->state_frame h=state_frame s ->
store_bundle h bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G h ->R h ->startup_stack h ev rec ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\startup_stack t ev rec.
Proof.
intros D boot main builder Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start G R Out Nib Sp Pl Bounds Gap Room Sub Incl Res R0 Pack.
intros h t r Hit Eq Seed Gh Rh Sh Run Good Cut.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
assert(Base:forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len)
by(intros p len O;exact(Sub p len(or_introl O))).
refine((fun result=>conj(proj1(proj2(proj1 result)))(proj2 result))
(registered_destruct_flow h t ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns X
Sub Room Mh Fr Before After _ (conj Seed(conj Gh Rh)) Sh Run Good Cut)).
intros site f args x body ls rt v z Name At Here (Old & Reg & Covered) Stack En Call Bound.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(registered_destruct_warm s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After cell dir floor packet (w2n stop-w2n packet) owns
h x z root stack ev rec tail l a b site args body ls rt v Base Incl Mh Bh At Here En Call Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call
Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound
Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_transfer input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start Out Nib Sp Pl Bounds Gap Room Sub
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_emit input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init (proj1 Journal) Base
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_deletion input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init (proj1 Journal)
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
Qed.
End Qz33d9.

Module Qz33da.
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
Import Qz3115 Qz3260 Qz1bf9.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze packet locations at dispatch. Operand-stack writes need only
   preserve heap data until we reidentify the chain on return. *)
Theorem history_chain_bundle_region (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb (sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (b=msg /\len=176))) ->
reserved_chain s bs tx msg fence first frames ->w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (fun b len=>sel b len \/chain_regions s frames b len).
Proof.
intros builder ((w0 & i0 & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
(owns & Own & Full) RT Clean Ends Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
set(X:=fun b len=>(sel b len \/chain_regions s frames b len) \/cache_regions ws item b len).
assert(Clear:forall q,List.In q inner ->apart_from X q).
{ intros q I.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[[Selected|W]|Curr].
{ destruct(Ends b len Selected)as[Old|[-> ->]].
2:{ pose proof(proj2(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)
fence (w2n first-w2n fence) d size (or_introl(or_intror(conj eq_refl eq_refl))) Seg)as Sep.
pose proof Lay as(_ & _ & _ & _ & _ & Fm & Size & _).
unfold segment_apart in *;lia. }
left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
{ exact(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size (or_introl(conj Res W)) Seg). }
destruct(N.lt_ge_cases lo (w2n b+len))as[Large|Small].
- apply(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+ pose proof(cache_slot_below_block s ws bs item Cache Place);lia.
+ right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
assert(Base:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner).
{ destruct Prev as(pr & Data & Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low (Floor p RegP))]. }
split.
- refine(combine_runtime_regions s bs tx msg fence first sel (chain_regions s frames) RT _).
refine(runtime_subset s bs tx msg fence first _ _ Own _).
intros b len (p & r & I & Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len [Selected|(p & r & I & Rel)] c k Seg.
{ exact(Clean ws item Cache b len Selected c k Seg). }
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+ exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+ right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.

Theorem history_chain_bundle (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb (sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->
reserved_chain s bs tx msg fence first frames ->w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (fun b len=>sel b len \/chain_regions s frames b len).
Proof.
intros builder Head Own RT Clean Ends.
exact(history_chain_bundle_region s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel
Head Own RT Clean (fun b len W=>or_introl(Ends b len W))).
Qed.
End Qz33da.

Module Qz33db.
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
Import Qz1d6c Qz2226 Qz2260 Qz257f Qz222b Qz24c5 Qz242d Qz1a59 Qz1f4f Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1f52 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz3164 Qz31cd Qz31cf Qz1a3 Qz5 Qz67b Qz1181 Qz9fd Qz100d Qz1d.
Import Qz31d0 Qz3115 Qz21e7 Qz2580 Qz24cd Qz50 Qz31f Qzf0b Qz162.
Import Qz33ca Qz33cb Qz336a Qz3373 Qz33cc Qz33ce Qz33cf Qz12f9 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem history_destruction_cases input ctxt initial k kb ws (X:word 64->N->Prop) base len (watch:word 64) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->
X base len ->contained_word base len watch ->w2n log+journal_bytes<=w2n base ->
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->
reached Qz1d.entry_call boot main s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
history_destruction_writers s watch
(fun q=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X) main s lower.
Proof.
intros D boot main builder Cache Reg Cell Low Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site f args x body ls rt v z Hit Eq Name At Here (Old & Word) En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
assert(T:Qz1cb2.tracked X bs watch)by(split;[unfold contained_word in Cell;lia|exists base,len;auto]).
change(store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory s watch).
rewrite <-Word.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(history_destruction_warm s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old)as(Post & Keep).
exact(conj Post(Keep base len watch Reg Cell)).
- destruct(history_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old)as(Post & Keep).
exact(conj Post(Keep watch T)).
- destruct(history_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old)as(Post & Keep).
exact(conj Post(Keep watch T)).
- exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(history_destruction_emit_region input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(history_destruction_deletion_region input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Qz33db.

Module Qz33dc.
Import Qz2e63 Qz2e64 Qz2e61 Qz1bf Qz210e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1eea Qz1d8b Qz1ee9 Qz1da0 Qz1d88 Qz1da1 Qz1d9f Qz3 Qz1688 Qz17 Qz2ff Qz60f Qz62f Qz1242 Qz13d7 Qz31f Qz7e Qz9ff Qz12f9 Qz119b Qz1a3 Qz5 Qz100d Qz1d Qz1eeb Qz13d8 Qz1d85 Qz162 Qz8b Qz5f Qz4b Qzc31.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Theorem dispatch_storage_world_above input ctxt s0 k sys s h lower ws item x z v sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->witness_storage_cache s h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,s))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
reached after_storage_mark s world_body x ->scratch_value sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->unchanged_above x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Pre)as H.
pose proof(reached_trans _ _ _ _ _ _ H At)as RootX.
pose proof(reached_trans _ _ _ _ _ _ Pre At)as Visit.
pose proof(reached_return_time _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(world_high x z floor sp v (path_mapped _ _ _ _ M RootX) Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(lreach_reached _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(reached_return_time _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:rlp_site site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(paired_source_arena rlp_site start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
- assert(Trie:storage_trie_frames x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 My) En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(dispatch_cache_entries input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp & Heap & Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:heap_ptr_at e h0)by exact(proj1 Pt).
unfold heap_ptr_at in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(storage_trie_high e zz hp fp sp ws item val (path_mapped _ _ _ _ M Path)
Pt O WS Ready Body a (N.le_trans _ _ _ Low Big)). }
pose proof(world_read_writers input ctxt s0 k x floor D RootX High
(dispatch_reads_from_trie input ctxt s0 k sys x z sp lower v bs floor
D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+ exact(Writers q y f inputs body local sh u rv L Call (or_introl Root) Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call (or_intror(or_introl Read)) Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call (or_intror(or_intror Hash)) Entry Body).
+ intros a A;exact(dispatch_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
Visit Bs Limit q y L Entry Body a (N.le_trans _ _ _ High A)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz464 Qz210d Qz1d88 Qz1ba1 Qz3 Qz16f6 Qz1688 Qz17 Qz2ff Qz60f Qz945 Qz1242 Qz13d7 Qz7e Qz12f9 Qz51 Qz466 Qz1233 Qz119b Qz1a3 Qz5 Qz100d Qz1d Qz162 Qz8b Qz4b Qzc31.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Import HostMemory.
Import ListNotations.
Theorem dispatch_storage_suffix_above input ctxt s0 k sys s h lower ws item t ret sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->witness_storage_cache s h ws item ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
scratch_value sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->unchanged_above s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>unchanged_above s x floor).
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(checked_lexical_exit after_storage_mark s P Same suffix_read_allow _ Ms (proj1 suffix_read_check)
_ t (fun _ _=>eq_refl) Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(lreach_code _ _ _ _ (proj1 Ms)L)as C.
rewrite <-(H a High).
unfold suffix_read_allow in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "ws_get_storage") args b ls rt r C ltac:(vm_compute;reflexivity) En Body Flow)as(v & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(world_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(storage_cursor_at s x after_storage_mark sp site Ms Ptr (proj2 suffix_read_check)L)as K.
exact(dispatch_storage_world_above input ctxt s0 k sys s h lower ws item (set_locals ls(dec_clock x)) z v sp floor bs
D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time) Bs Limit
(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1242.call_child _ _ _ _ _ _ _ Here En)) K Low Bound Body a High).
Qed.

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
Import Qz1ef2 Qz1cc4 Qz21e4 Qz222d Qz1f40 Qz2297 Qz20fd Qz20dd Qz210f Qz1a55 Qz20fc Qz248f Qz2495 Qz2490 Qz1a59 Qz1a6b Qz1f39 Qz1f23 Qz1d6e Qz1f1f Qz210c Qz210e Qz1aa1 Qz2488 Qz1aa3 Qzd62 Qz3 Qz2a5 Qz1 Qz16f6 Qz436 Qz1a85 Qze5 Qz22 Qzd57 Qzea5 Qz17 Qzdfe Qz2ff Qz60f Qz390 Qzef9 Qz13d7 Qz63b Qz7e Qz9ff Qz12f9 Qzf17 Qz50 Qz119b Qz1a3 Qzd6c Qz5 Qz9fd Qz1d Qz9ec Qz1f31 Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem dispatch_marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys after_storage_mark before ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack mark ev rec ->mapped mark ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block mark bs addr ->has_word mark(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
state_frame before=state_frame marked ->
evaluate(after_storage_mark,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
startup_stack done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(mark_startup_stack mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(startup_stack_frame_eq marked before ev rec Next Live)as Sb.
pose proof Sb as(_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp & Heap & _ & Lim & _ & WC).
refine(startup_stack_above before done_ ev rec (w2n ev) Fr (N.le_refl _) _ _ Sb).
- exact(storage_suffix_keys before done_ top v (path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit)) Ptr Read).
- exact(dispatch_storage_suffix_above input ctxt s0 k sys before hp lower ws item done_ v top (w2n ev) bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr (proj1 Fr) Bound Read End).
Qed.

Theorem dispatch_original_storage_stack input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys original c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack c ev rec ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(startup_stack_frame_eq c t ev rec Frame Live).
- apply(startup_stack_frame_eq done_ t ev rec Exit).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(dispatch_marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark) _
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) K Write Next Read ltac:(lia)).
exact(rt_same c mark _ _ _ _ _ _ _ _ _ _ _ _ R (f_equal (@memory 64 _) Entry)(f_equal (@globals 64 _) Entry)
(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry)).
Qed.
End Qz33dc.

Module Qz33dd.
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
Import asm.
Import Qzd6b Qz2485 Qz1f1b Qz1ef2 Qz1cc4 Qz1efd Qz1a80 Qz1ef5 Qz1a92 Qz1efc Qz1a55 Qz1a87 Qz1ef7 Qz248f Qz1a59 Qz1a6b Qz1f23 Qz1d6e Qz1f20 Qz1f22 Qz1f0f Qz1cc1 Qz1f21 Qz2486 Qz1cc2 Qz1cc0 Qz1ef9 Qzd62 Qzdb Qz3 Qz16f3 Qz1 Qz159 Qz994 Qz17e Qz16f6 Qz1713 Qz16f4 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qz1f2a Qz17 Qzdfe Qz2ff Qzd63 Qzef9 Qz7e Qz50 Qz18bb Qz1a52 Qz5 Qz67b Qz9fd Qz100d Qz9ec Qz6b7 Qz170f Qz179f Qz1ad8 Qz162 Qze1d Qz8c Qz12b9 Qz4b.
Import Qzf0b.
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
Import Qz1f1b Qz1ef2 Qz1cc4 Qz2293 Qz2294 Qz1f1a Qz1cc2 Qz2295 Qz1f42 Qz1cc0 Qzdb Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1710 Qz46 Qz1688 Qz17 Qzdfe Qz1aa8 Qz1aaa Qz50 Qzd6c Qz5 Qz100d Qz9ec Qz6b7 Qz170f Qz6b0 Qz1175 Qz889 Qz8c.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem linked_stack_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record c tx ->remaining_links c tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
(forall ev rec,frame_record ev ->startup_stack c ev rec ->startup_stack mid ev rec) /\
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
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Bound:w2n(block_key_address bs)+52<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Site))as Mx.
destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & b2 & ls2 & rt2 & rv & y & A & D & E & _ & ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_ =>
assert(Enter:Qz7e.entry_call x1(strlit "htab_set")xs b2 ls2 rt2) end.
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Mark))). }
pose proof(get_storage_rows c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order (N.le_refl _) (N.le_refl _) Site (conj eq_refl eq_refl)(or_introl eq_refl) Enter)as Ready.
refine(startup_stack_above c (set_locals (locals x1) y) ev rec scratchStart Fr (proj1 Fr) _ _ Stack).
+ intros key I.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Qz1710.hset_lookup)as ->.
exact(eq_trans(htab_set_frame_keys (set_locals ls2(dec_clock x1)) y _ (proj1 Mx) E key I)
(f_equal (fun gs=>FLOOKUP gs key) G1)).
+ intros a High;exact(eq_trans(selected_mark_high x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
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
End Qz33dd.

Module Qz33de.
Import Qz16f6.
Import Qz6b0.
Import Qz33dc Qz33dd Qz1bf Qz189c Qz248f Qzd6c.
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
Import Qz1a55 Qz1a6b Qz1d6e Qz1f20 Qz1cc2 Qz1f2b Qz1f2c Qzd62 Qz3 Qz1 Qz1a85 Qzd57 Qz17 Qzdfe Qz1aa8 Qz2ff Qz13d7 Qz63b Qz7e Qz50 Qz5 Qz100d Qz9ec Qz6b7.
Import Qz1aaa.
Import Qz1f22 Qz1cc4 Qz1ef2 Qz1f1b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz210f Qz1efc Qze5 Qzef9 Qz1a3 Qz1d Qz12f9 Qz60f Qz4b Qz9ff.

Theorem dispatch_current_stack input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack c ev rec ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->caller_table_links c ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack Addr Sk Order Cache Key Links Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
assert(RM:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first)
by(exists hp,o,f,w;exact R).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(Links bs tx B T)as(Fields & Rows & _).
destruct(linked_stack_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb
M Addr Sk Order RM Fields (conj (Rows (Build_record_table 24 52 56 32) ltac:(cbn;tauto)) (Rows (Build_record_table 56 20 24 8) ltac:(cbn;tauto))) Cache Key Run)
as(mid & last & L & End & Close & StackMid & A & Km & Cm & Rm & _).
apply(startup_stack_frame_eq last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(startup_stack_frame_eq mid last ev rec Frame Live).
- apply(startup_stack_frame_eq done_ last ev rec Exit).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(dispatch_marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(rt_same mid mark _ _ _ _ _ _ _ _ _ _ _ _ Rm (f_equal (@memory 64 _) Entry)(f_equal (@globals 64 _) Entry)
(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) K Write Next Read ltac:(lia)).
Qed.
End Qz33de.

Module Qz33df.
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
Import Qz22b1 Qz22b2 Qz1a59 Qz2b53 Qzdb Qz1 Qz1a85 Qzd57 Qz17 Qzefa Qz2e73 Qzf0b Qz67b Qz9fd Qz1606 Qz6b0 Qzd66 Qz889 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem history_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning s bs tx msg fence first X ->
(forall q,List.In q items ->apart_from X q) ->
forall base len watch,X base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory en=memory s).
refine(selected_packet_words en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
(preserve_reservations_frame s en bs tx msg fence first Entry X RX) Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ right;exact High. }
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
End Qz33df.

Module Qz33e0.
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
Import Qz1cba Qz22b1 Qz1f40 Qz2b51 Qz212c Qz20fd Qz29a7 Qz2192 Qz1a59 Qz233e Qz1d6e Qz2110 Qzd62 Qz3 Qz1 Qz16f6 Qz436 Qz1a85 Qz1f52 Qz1bf Qz22 Qzd57 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz51 Qz3155 Qz31b3 Qz30ef Qz1b90 Qz2041 Qz1a3 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz189c Qz4b.
Import Qzdb.
Import Qz2161 Qz3372 Qz33df Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem history_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
floored_rows s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
w2n kb+128<=w2n log ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall base len watch,X base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory t watch=memory s watch.
Proof.
intros D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time base len watch Own High Cell.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr & (rn & Count & Cap & Dir & Hist & Tables & _) & _).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target /\account_block_key account bs target \/
table_resident_key_at account tx 8 20 target /\table_resident_key_at account bs 72 20 target).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- right;exact(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)
(read_indexes_state_frame s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Mode Arg Ta)as Pass.
assert(Both:R after /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
split.
{ exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target Kp Kb Arg Rc). }
left.
apply(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame)).
exact(created_key_keep account after bs tx msg fence first target (fun Y R=>proj1(Pass Y R)) Ca).
- split.
{ exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Rc). }
right;exact Pos. }
destruct Both as(Ra & Pos).
destruct(Pass X (preserve_reservations_frame s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn2 & _ & _ & (hp & outer & members & _ & _ & Id & (Ts2 & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
assert(Stable:memory after watch=memory account watch).
{ apply Keep;split;[unfold contained_word in Cell;lia|exists base,len;auto]. }
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory account=memory s),
<-Stable,<-(f_equal (@memory _ _) Frame:memory en=memory after).
exact(history_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address (w2n tx) items target ret X
Me (storage_buffer_rows en bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first (w2n tx) items ltac:(lia) Re) B L Ad K Ox Pos Tail (preserve_reservations_frame after en _ _ _ _ _ Frame X RaX)
Away base len watch Own High Cell).
Qed.
End Qz33e0.

Module Qz33e1.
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
Import Qz1cb5 Qz226f Qz22b1 Qz2292 Qz1a59 Qz22a1 Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1bf Qze5 Qz1ebf Qz1192 Qz17 Qz1aa8 Qz1aa4 Qz60f Qz31f Qz7e Qz12f9 Qz115a Qz2eb2 Qz2ea0 Qz3115 Qz313b Qz31be Qz1a3 Qzd6c Qz5 Qz100d Qz1d Qz4b.
Import Qz313d Qz31a6.
Import Qz33e0 Qzd57 Qz67b Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz7e.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall base len watch,X base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory z watch=memory x watch.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L (Input & Mode0) Run Time Bundle.
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(store_operand x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Bundle)as Init.
pose proof Init as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _) & _).
pose proof(read_indexes_state_frame x s bs tx eq_refl (proj1 Input))as Ix.
pose proof(proj2(setter_mode_keep x s bs tx msg fence first (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(preserve_reservations_frame x s bs tx msg fence first eq_refl) Mode0))as Query.
change(separated_block_account_key bs target \/created_key s bs tx msg fence first target)in Query.
assert(ModeKey:(created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qz1192.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT & item & address & inner & _ & _ & _ & _ & Rows & Sep).
refine(history_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log builder msg fence first first address inner target kb v X sys
D Sys (reached_trans _ _ _ _ _ _ Path Visit) U Pair Rows RT _ Room Low B L Addr Key ModeKey Run Time).
intros q I b n0 d size R;exact(Sep q I b n0 d size (or_introl R)).
Qed.
End Qz33e1.

Module Qz33e2.
Import Qz162.
Import Qz189c Qz4b Qzd6c.
Import Qz33e1 Qz3265 Qz30fd Qz31bf Qz18f8 Qz18a4 Qzd6b Qz2640 Qzc77 Qz13e5 Qz2f5 Qz2ff Qz13e7.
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
Import Qz1cb5 Qz226f Qz22b1 Qz2292 Qz1a59 Qz22a1 Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1bf Qze5 Qz1ebf Qz1192 Qz17 Qz1aa8 Qz1aa4 Qz60f Qz31f Qz7e Qz12f9 Qz115a Qz2eb2 Qz2ea0 Qz3115 Qz313b Qz31be Qz1a3 Qzd6c Qz5 Qz100d Qz1d Qz4b.
Import Qz313d Qz31a6.
Import Qz33e0 Qzd57 Qz67b Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem registered_store_write_exit input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz7e.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
(forall a len,message_table_regions bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
G x ->R x ->G z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle
G R Sub Bounds Rx Reads Rz.
split.
{ exact(proj1(store_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time
(runtime_subset z bs tx msg fence first _ owns (proj1(proj1 Rz)) Sub) Bundle)). }
split;[exact Rz|].
pose proof(history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle)as Hold.
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(path_mapped _ _ _ _ Map(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr0 & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X x z Mx Reads _ Dom Byte _ _ _).
- intros h0 H;unfold heap_ptr_at in H,Ptr0;rewrite Ptr0 in H;injection H as <-.
destruct(returning_marked_heap_floor (function_body guestFn_set_storage) s z(w2n hp)v (proj1 Mx)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr0(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_set_storage,s)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_set_storage,s)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
- intros b len O Lo _ a WordAt;destruct Bounds as(_ & JB & BA & _);exact(Hold b len a O ltac:(lia) WordAt).
Qed.
End Qz33e2.

Module Qz33e3.
Import Qz22a8 Qz22b2 Qz210f Qz212f Qz24ab Qz2e73 Qzef9 Qze5.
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
Import Qz1cba Qz22b1 Qz1f40 Qz2b51 Qz212c Qz20fd Qz29a7 Qz2192 Qz1a59 Qz233e Qz1d6e Qz2110 Qzd62 Qz3 Qz1 Qz16f6 Qz436 Qz1a85 Qz1f52 Qz1bf Qz22 Qzd57 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz51 Qz3155 Qz31b3 Qz30ef Qz1b90 Qz2041 Qz1a3 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz189c Qz4b.
Import Qzdb.
Import Qz2161 Qz3372 Qz33df Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Import Qz334a Qz3265 Qz30fd Qz333a Qz18f8 Qz18a4 Qzd6b Qzd68 Qzc77 Qz13e5 Qz2f5 Qz13e7 Qz162 Qz1ebf Qz1606 Qz30d3 Qz1830 Qz9ec.
Theorem registered_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first prior address items target kb ret X sys
cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let C:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
floored_rows s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
w2n kb+128<=w2n log ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
under_output start body s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
G s ->C s ->
(forall en fin,mapped en ->G en ->C en ->
floored_rows en bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
has_word en(strlit "addr")target ->has_word en(strlit "key")kb ->has_word en(strlit "outer")address ->
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,en)=(Some(panSem.Return ret),fin) ->G fin) ->
G t /\ (forall ev rec,frame_record ev ->startup_stack s ev rec ->four_word_value s ->startup_stack t ev rec).
Proof.
intros builder G C D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time
Query (out & Init & Origin) Nib Sp Pl Bounds Gap Space Sub Gs Cs Update.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr & (rn & Count & Cap & Dir & Hist & Tables & _) & _).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target /\account_block_key account bs target \/
table_resident_key_at account tx 8 20 target /\table_resident_key_at account bs 72 20 target).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- right;exact(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)
(read_indexes_state_frame s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Mode Arg Ta)as Pass.
assert(Both:R after /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
split.
{ exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target Kp Kb Arg Rc). }
left.
apply(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame)).
exact(created_key_keep account after bs tx msg fence first target (fun Y R=>proj1(Pass Y R)) Ca).
- split.
{ exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Rc). }
right;exact Pos. }
destruct Both as(Ra & Pos).
destruct(Pass X (preserve_reservations_frame s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn2 & _ & _ & (hp & outer & members & _ & _ & Id & (Ts2 & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
pose proof Bounds as(_ & JB & BA & _ & AF).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s account Entry Gs)as Ga.
assert(Next:G after).
{ refine(registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns account after v target
D U P Nib Sp Pl ltac:(lia) ltac:(lia)
(ex_intro _ out(conj Init(Qz1a3.reached_trans _ _ _ _ _ _ Origin At)))
(Qz1a3.reached_trans _ _ _ _ _ _ Visit At) Read ltac:(lia) Space Sub Gap Arg _ (proj1 Ga)(proj2 Ga)).
destruct Query as[Sep|Cr];[now left|right].
exact(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Cr). }
assert(Ca:C after).
{ pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(proj1(proj1 Ga))as(hp & os & fs & wm & Ptr & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X account after Ma (covered_same _ _ _ _ s account Entry Cs) _ Dom Byte _ _ _).
- intros h H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(returning_marked_heap_floor (function_body guestFn_get_account_optional) account after(w2n hp)v (proj1 Ma)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Read)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account_optional,account)(proj1 Ma) _ _ _ Read);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account_optional,account)(proj1 Ma) _ _ _ Read);vm_compute;reflexivity.
- intros base len Own High _ watch Cell;apply Keep;split;[unfold contained_word in Cell;lia|exists base,len;auto]. }
split.
2:{ intros ev rec Fr Stack Four.
assert(Live:startup_stack after ev rec).
{ pose proof(startup_stack_frame_eq s account ev rec Entry Stack)as LiveA.
destruct Mode as[(Phase & _)|(Resident & _)].
- exact(optional_startup_stack input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec
D Map (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) Ta Phase Arg Fr LiveA U P Read ltac:(lia)).
- exact(resident_startup_stack input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec
D Map (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) Ta Resident Arg Fr LiveA U P Read ltac:(lia)). }
destruct(receipt_selection en fin bs pl rows n bo arr tx log builder msg fence first prior kb address (w2n tx) items target ret
Me (storage_buffer_rows en bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first (w2n tx) items ltac:(lia) Re)
B L Ad K Ox Tail)as(u & w & hp & outer & registry & count & Width2 & Shift & Mu & Ru & Au & Ku & Tu & Selected & Write & Final).
apply(startup_stack_frame_eq w t ev rec (eq_trans Exit Final)).
pose proof(startup_stack_frame_eq after u ev rec (eq_trans Shift Frame) Live)as StackU.
destruct Pos as[Created|Pos].
- exact(proj1(created_stack_word u w bs pl rows n bo arr tx log buf msg fence first prior kb address (w2n tx) items hp outer registry count target ret ev rec
Mu Ru Selected L (created_key_keep en u bs tx msg fence first target (preserve_reservations_frame en u bs tx msg fence first Shift) Created)
Au Ku Tu (Width2(Width Four)) Fr StackU Write)).
- exact(proj1(selected_stack_word u w bs pl rows n bo arr tx log buf msg fence first prior kb address (w2n tx) items hp outer registry count target ret ev rec
Mu Ru Selected L Pos Au Ku Tu (Width2(Width Four)) Fr StackU Write)). }
refine(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns fin t Exit _).
exact(Update en fin Me (transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns after en Frame Next)
(covered_same _ _ _ _ after en Frame Ca)
(storage_buffer_rows en bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first (w2n tx) items ltac:(lia) Re)
Ad K Ox Pos Tail).
Qed.
End Qz33e3.

Module Qz33e4.
Import Qz99a Qz2ab5.
Import pan_commonProps.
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
Import Qzd6b Qz2119 Qz254e Qz249c Qz2127 Qz2126 Qz2122 Qz1 Qz1718 Qz1721 Qz1a85 Qzd57 Qz1611 Qz17 Qzefa Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1605 Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import Qz13e7 Qz14e7.
Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3260 Qz2b72.
Import Qz2640 Qz11fa Qzd62 Qz13e5 Qz2f5 Qz18f8 Qz50 Qz4b.
Import panProps.

(* A hit changes an inner storage row only. The caller can own more than
   the regions separated from that row. Frame its top-level tables. *)
Theorem registered_storage_hit {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret
cell dir floor packet bytes (wide X:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes /\caller_table_links u in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped s ->G s ->covered_reads dir (w2n arr+128)(w2n tx)X s ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
(forall q,List.In q items ->apart_from X q) ->
selected_storage s tx prior log kb address(w2n tx)items hp outer registry count ->
has_word s(strlit "key")kb ->
eval s storage_selection_guard<>Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl (B & JB & BA & AT & AF) M ((Wide & Cat) & Links) Read
(pr & (rn & _ & _ & _ & _ & _ & Owners & Ext & _) & _) Away
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) K Hit Run.
destruct Choice as[Bad|(r & I & W & Pair)];[contradiction|].
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Wide as(top & old & fresh & warm & Full).
change(owned_rollback_layout s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P & _ & _ & BT & TF & FM & MF & FH & Bs & Ts & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_ & Ah & L & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & (Gr & Sep) & ND & Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A & C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof(Qz2640.runtime_subset s bs tx msg fence first X wide Wide Incl)as RX.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(reserved_before_write s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(Each r I)as(Tr & Earlier & _).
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
as(stop & row & Pt & Align & Grow & HitId & _ & _ & Gt & Keep & Peers).
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
assert(Cells:forall a,lookup_layout_cell bs tx msg active a ->memory t a=memory s a).
{ intros a [C|[C|[C|(q0 & b & len & InQ & Sg & C)]]].
- apply(Keep bs 80 a);[left;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[left;left;right;auto|right;lia|exact C].
- apply(Keep fence (w2n first-w2n fence) a);[left;right;auto|right;lia|unfold contained_word in *;lia].
- exact(Peers q0 b len a (List.in_or_app _ _ _ (or_intror InQ)) Sg C). }
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[A|[T|[MsgCell|(i & b & n0 & Ii & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply List.in_or_app;now left|auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(run_keeps_key (strlit "bs") after_init_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(run_keeps_key (strlit "ts") ts_allow _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
split.
- split.
+ exact(keep_lookup_rows s bs tx msg fence first hp old fresh warm wide Full t stop Pt Align Grow BG TG Dom Byte Cells).
+ refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm
(w2n tx) parts records zones ix M Cat Full Cold Pt (proj1 Grow) _ _ Dom Byte Frozen _).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity.
* intros b len Pick a C;destruct(Areas b len Pick)as(O & Lo & _);refine(Keep b len a (or_intror O) _ C);right;lia.
- exact(payment_cold_growth s t bs tx msg fence first hp stop old fresh warm wide Full Cold Pt (proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
Qed.
End Qz33e4.

Module Qz33e5.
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
Open Scope N_scope.

Import Qz171d Qz1a8f Qz9fa Qz9f7 Qz67b Qz162.
Lemma mark_not_storage {F}(s:state 64 F)tx fresh address tab off:
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.NoDup(map table_address fresh) ->
gas_cell s tx 32=Word address ->List.In off[8;24;40;56] ->gas_cell s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a /\record_offset a=off /\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists 0%nat,(Build_record_table 8 20 24 32)
|exists 2%nat,(Build_record_table 24 52 56 32)|exists 4%nat,(Build_record_table 40 52 56 8)|exists 6%nat,(Build_record_table 56 20 24 8)];
repeat split;discriminate. }
destruct Row as(i & a & A & <- & Diff).
destruct(bound_row_nth _ _ _ i a Tr A)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8) Tr eq_refl)as(v & V & (_ & Sv) & _).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.

Lemma storage_field_separation {F}(s:state 64 F) tx old fresh warm address:
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.NoDup(map table_address ((old++fresh)++warm)) ->
gas_cell s tx 32=Word address ->
(forall r,List.In r old ->table_address r<>address) /\
(forall i,List.In i [8;24;40;56] ->gas_cell s tx i<>Word address).
Proof.
intros Tr Unique Slot.
rewrite List.map_app in Unique;apply nodup_app_inv in Unique as(U & _).
split.
- intros r I;destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))
as(pre & item & post & Eq & (_ & V) & _).
cbn[record_offset]in V;rewrite Slot in V;injection V as ->.
exact(Qz1a8f.nodup_app_apart table_address old fresh r item U I ltac:(rewrite Eq;apply List.in_elt)).
- intros i I V;rewrite List.map_app in U;apply nodup_app_inv in U as(_ & N).
exact(mark_not_storage s tx fresh address address i Tr N Slot I V eq_refl).
Qed.

Lemma reusable_relocated_segment {F}(t:state 64 F)(hp top:word 64) r q:
reusable_instance_ready t top q ->table_address q=table_address r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
forall b len,instance_segments q b len ->instance_segments r b len \/w2n hp<=w2n b.
Proof.
intros (_ & _ & _ & Live) Id [->|Low] b len Seg;[now left|].
destruct Live as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
destruct Lay as((F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
End Qz33e5.

Module Qz33e6.
Import Qz1718.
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
Import Qzd76 Qz2127 Qz9fd.
Import ListNotations.

Definition replace_at_address (row q:table_instance):=
if decide(table_address q=table_address row) then row else q.

Lemma replace_fields (row:table_instance) xs:
(forall q,List.In q xs ->table_address q=table_address row ->
table_bytes q=table_bytes row /\table_stride q=table_stride row) ->
List.Forall2 same_instance_field xs (List.map(replace_at_address row)xs).
Proof.
induction xs as[|q xs IH];intros Sizes;cbn;constructor.
- unfold same_instance_field,replace_at_address;destruct(decide _)as[E|E];[exact(conj E(Sizes q(or_introl eq_refl)E))|auto].
- exact(IH(fun r I=>Sizes r(or_intror I))).
Qed.

Lemma replaced_member row xs q:
List.In q (List.map(replace_at_address row)xs) ->
(q=row /\exists r,List.In r xs /\table_address r=table_address row) \/
(List.In q xs /\table_address q<>table_address row).
Proof.
intros M;apply List.in_map_iff in M as(r & <- & I);unfold replace_at_address.
destruct(decide _)as[E|E];[left;split;[reflexivity|exists r;auto]|right;auto].
Qed.

Lemma replace_lookup_rows {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns row:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
forall (t:state 64 F) stop,heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a ->memory t a=memory s a) ->
(forall q,List.In q((old++fresh)++warm) ->table_address q=table_address row ->
table_bytes q=table_bytes row /\table_stride q=table_stride row) ->
reusable_instance_group t stop owns(row::remove_address row ((old++fresh)++warm)) ->
owned_rollback_layout t bs tx msg fence first stop
(List.map(replace_at_address row)old)(List.map(replace_at_address row)fresh)(List.map(replace_at_address row)warm)owns.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep Sizes Group.
pose proof(replace_fields row old(fun q I=>Sizes q (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))as O.
pose proof(replace_fields row fresh(fun q I=>Sizes q (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))as T.
pose proof(replace_fields row warm(fun q I=>Sizes q (in_or_app _ _ _ (or_intror I))))as W.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- refine(same_field_bindings t bs _ _ _ _ O). apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ _ _ _ T). apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(same_field_bindings t msg _ _ _ _ W). apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros spec [<-|[<-|[]]];vm_compute;discriminate.
* split.
-- refine(group_sub t stop owns _ _ _ Group).
intros q I;rewrite <-!List.map_app in I.
destruct(replaced_member _ _ _ I)as[(-> & _)|M];[now left|right;now apply remove_spec].
-- split;[|intros b len P;specialize(Bounds b len P);lia].
rewrite <-!List.map_app,<-(same_field_addresses _ _ (replace_fields row _ Sizes));exact Unique.
Qed.
End Qz33e6.

Module Qz33e7.
Import Qz1429.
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
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1757.
Import Qz170c Qz11fa Qz1758 Qz1656 Qz14e8 Qz14e7 Qzd60.
Import Qz14e9.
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
Import Qz14be Qzd6b Qz2640 Qz1a5b Qz13e7 Qzd62 Qz14e8 Qz14d5 Qz3 Qz2a5 Qz1 Qz14e7 Qz1715 Qz191e Qz1757 Qz15e6 Qz260 Qz17 Qz15c4 Qz1e49 Qz50 Qz30f8 Qz1a75 Qz1a76 Qz15ba Qz18a4 Qzdeb Qzefd Qz1684 Qzf0b Qz5 Qz67b Qz9fd Qz162 Qz9f7.
Import Qz14f3 Qz1550 Qz18b3.
Import Qzc2d Qz14e9 Qz2e76 Qz19a2 Qzd6c Qz1441 Qz18f8 Qz9ec Qz4b.
Import Qz21c2 Qzd57.
Import Qzefa Qz1444 Qz14e3 Qz30fc.

Import Qz2b72 Qz30fd Qz154f.
Open Scope N_scope.
(* A catalog may contain additional records not referenced by the
   directory. Frame just the common records and the unique index. *)
Import Qz33e5 Qz33e6 Qz1921 Qz192b Qz1a52 Qz1718 Qz9f7.
Theorem registered_outer_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix row:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
owned_rollback_layout t bs tx msg fence first top
(List.map(replace_at_address row)old)(List.map(replace_at_address row)fresh)(List.map(replace_at_address row)warm)owns ->
gas_cell s tx 32=Word(table_address row) ->
(forall r,List.In r(old++fresh) ->table_address r=table_address row ->
row=r \/w2n hp<=w2n(array_keys(table_arrays_at row))) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall r,List.In r(old++fresh) ->table_address r<>table_address row ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->

history_frozen s dir ceiling more others zs ix ->
(forall b len,directory_read_piece s hp dir more others zs b len \/instance_segments ix b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds) Sub Post Slot32 Moves Cells RowWords Stop Grow Accounts Key Dom Byte (m & Alt & AltLimit & Id & Live) Keep.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Full:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(EqB:os=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
destruct(storage_field_separation s tx old fresh warm (table_address row) Tx ND Slot32)as(NoBlock & NoMark).
pose proof Post as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _ & PostGroup & _).
set(new:=List.map(replace_at_address row)old++List.map(replace_at_address row)fresh).
assert(ReadyNew:forall q,List.In q new ->reusable_instance_ready t top q).
{ intros q I;exact(proj1(proj1 PostGroup q (in_or_app _ _ _ (or_introl I)))). }
assert(Pick:forall q,List.In q new ->exists r,List.In r(old++fresh) /\table_address q=table_address r /\
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))).
{ intros q I;unfold new in I;rewrite <-List.map_app in I.
destruct(replaced_member _ _ _ I)as[(-> & r & Ir & IdR)|(Iq & _)].
- exists r;exact(conj Ir(conj(eq_sym IdR)(Moves r Ir IdR))).
- exists q;auto. }
pose proof(proj1 Alt)as A;unfold heap_ptr_at in A;rewrite Ptr in A;injection A as <-.
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(history_protected_meet parts records others zones)as Shrink.
set(common:=fun v=>records v /\others v).
pose proof(history_directory_meet s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,directory_read_piece s hp dir parts common zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(directory_read_piece_origin s s hp hp dir more parts others zs Alt (fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
set(ext:=external_regions parts hp top).
assert(Shape:ext=parts \/ (ext=with_builder_region parts hp top /\w2n hp+24<=w2n top)).
{ unfold ext,external_regions;destruct(decide _);auto. }
pose proof(catalog_directory_piece_frame s t hp top dir parts ext common zones Both M Dom Byte Stop Grow Shape Accounts Pieces)as Dt.
assert(Extend:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region ext common zones b len).
{ intros b len P;destruct(Shrink b len P)as((p & size & Cover & L & R) & Separated).
split;[exists p,size;split;[unfold ext,external_regions;destruct(decide _);[left|];exact Cover|lia]|exact Separated]. }
exists top,ext,common,zones,(List.map(replace_at_address row)old),(List.map(replace_at_address row)fresh),index.
do 4(split;[assumption|]).
split.
- refine(group_owners_weaken t top _ owns _ (fun b len P=>Sub b len (or_introl P)) _).
refine(group_sub t top owns _ _ _ PostGroup);intros;apply in_or_app;now left.
- split.
+ intros q I Case.
assert(Pre:List.In q(old++fresh) /\table_address q<>table_address row /\
(List.In q old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address q))).
{ destruct Case as[Old|(i & Off & Slot)].
- destruct(replaced_member _ _ _ Old)as[(_ & r & Ir & Eq)|(O & Diff)].
+ contradiction(NoBlock r Ir Eq).
+ split;[apply in_or_app;now left|auto].
- assert(SlotS:gas_cell s tx i=Word(table_address q)).
{ unfold gas_cell in *;rewrite <-Slot;symmetry;apply Cells.
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite <-List.map_app in I.
destruct(replaced_member _ _ _ I)as[(-> & _)|(O & Diff)].
+ contradiction(NoMark i Off SlotS).
+ split;[exact O|split;[exact Diff|right;exists i;auto]]. }
destruct Pre as(Iq & Diff & StrongQ).
exact(joint_ready_frame s t hp top q (Strong q Iq StrongQ) Grow Dom Byte (fun b len a S=>RowWords q Iq Diff b len a S)).
+ split.
* intros q I;destruct(Pick q I)as(r & Ir & Eq & Move).
exact(catalog_relocated_reusable s t hp top dir parts common zones r q Both
(fun b len P=>Shrink b len(Sep r Ir b len P)) (ReadyNew q I) Eq Move).
* split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(joint_ready_frame s t hp top index Ready Grow Dom Byte (fun b len a S=>Keep b len(or_intror S)a)).
-- split.
++ intros b len c k [Prefix|[Record|(q & I & Seg)]] Sg.
** exact(Apart b len c k (or_introl Prefix) Sg).
** exact(Apart b len c k (or_intror(or_introl Record)) Sg).
** destruct(Pick q I)as(r & Ir & Eq & Move).
destruct(reusable_relocated_segment t hp top r q (ReadyNew q I) Eq Move b len Seg)as[Old|Above].
--- apply(Apart b len c k);[right;right;exists r;auto|exact Sg].
--- right;pose proof(ready_below s hp index Ready c k Sg);lia.
++ split;[exact Scratch|split].
** intros b len P;exact(Extend b len(Safe b len P)).
** split.
--- destruct Floor as(L & R & Z);split;[exact L|split].
+++ intros ad [AA _];exact(R ad AA).
+++ intros ad k b len [AA _];exact(Z ad k b len AA).
--- split;[exact(N.le_trans _ _ _ Bound Grow)|split].
+++ destruct Regions as(C & D & E & G & I).
exact(conj(Extend _ _ C)(conj(Extend _ _ D)(conj(Extend _ _ E)(conj(Extend _ _ G)(Extend _ _ I))))).
+++ exact(conj(Extend _ _ Registered)IndexAway).
Qed.
End Qz33e7.

Module Qz33e8.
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
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz15fe.
Import Qze57 Qz1227.
Import Qzf7f Qz254e Qzefa.
Theorem registered_jset_relocation {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall last row,reusable_instance_ready t last row ->table_address row=table_address outer ->
row=outer \/table_stride row=table_stride outer /\w2n hp<=w2n(array_keys(table_arrays_at row)).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
intros last row Ready Id.
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
assert(Same:truncate_row fin next outer ->row=outer).
{ intros Same;exact(reusable_address_unique t last next row outer Ready (proj1(truncate_row_frame fin t next outer Frame Same))Id). }
assert(Move:forall ns ord ht,truncate_row fin ht (relocated_row outer next ns ord) ->
table_stride row=table_stride outer /\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros ns ord ht Live.
rewrite(reusable_address_unique t last ht row _ Ready (proj1(truncate_row_frame fin t ht _ Frame Live))Id).
split;[reflexivity|exact(proj1 Grow)]. }
destruct Query as[Query|(High & KeyFit)].
2:{ destruct(public_set_high_key en fin next outer key (Word value) rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[OldRow|(ns & ord & ht & Ht & _ & Moved)].
- left;exact(Same OldRow).
- right;exact(Move ns ord ht Moved). }
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct Q as[Z|Res].
- left;exact(Same(proj2(empty_linked_set en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))).
- destruct(resident_query_truncate_result en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[OldRow|(ns & ord & ht & Ht & _ & Moved)].
+ left;exact(Same OldRow).
+ right;exact(Move ns ord ht Moved).
Qed.
End Qz33e8.

Module Qz33e9.
Import Qzc30 Qz9f7 Qz2115.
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
Import Qz2a0 Qz2116 Qz2118 Qzd59 Qz3 Qz2f5 Qz1 Qz99a Qzd57 Qz17 Qz1609 Qzd6c Qz5 Qz67b Qz9fd Qz1605 Qz15db Qz162 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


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
Import Qz2115 Qzdb Qz3 Qz1 Qz160f Qz161 Qz1716 Qz46 Qz16ea Qzd57 Qz183 Qz17 Qz15d4 Qz15fb Qz50 Qz1609 Qz15f7 Qz15ee Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1604 Qz15db Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.


Import Qz254e Qz22a7 Qz33e8.
Local Lemma mixed_set_group {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr [Q|[High End]] T K V Group Ne Bounds Log Run.
- exact(jset_group s t hp log target key val ret owns peers M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run).
- exact(scratch_jset_group s t hp log target key val ret owns peers M H Fit J Cap Tr High End T K V Group Ne Bounds Log Run).
Qed.

Local Lemma outer_relocated {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,heap_ptr_at t top /\truncate_row t top row /\(row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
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
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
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
assert(Qe:mixed_query en h target key).
{ destruct Q as[Q|High];[left|now right]. destruct Q as[Z|(Allocated & Pre & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|].
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->table_address target<>table_address q).
{ intros q [<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(mixed_set_group en fin h log target key hp rv owns (src::peers) Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap) Re Qe Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Ev)
as(top & row & P & At & Grow & Id & Size & Done & Gf & Keep & Rest).
assert(Rel:row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ assert(Away:apart_from(fun b n=>b=log /\n=journal_bytes)target).
{ intros b n c k [-> ->] Seg;exact(proj2(proj1 Group target(or_introl eq_refl)) _ _ _ _ Log Seg). }
destruct(registered_jset_relocation en fin h log target key hp rv Re He (proj2 Span)
ltac:(pose proof(w2n_lt hp);specialize(Bounds _ _ Log);lia)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)
Away Qe Me Tab Key Val Ev top row (proj1 Done) Id)as[Same|(Stride & High)];[now left|right;split;[exact Stride|lia]]. }
assert(Same:forall b len a,instance_segments src b len ->contained_word b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(state_frame t)a=memory(state_frame mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid h src Ready Z)as(Src & Empty & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exists top,row,src;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
split;[exact(truncate_row_frame fin t top row Exit Done)|].
split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]]].
split;[exact(raise_row_bound t h top src(truncate_row_segments mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold root_known_empty,gas_cell;rewrite(Same(table_address src)88);[exact Empty|left;auto|].
unfold contained_word;rewrite Addr,frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- split;[unfold has_word;rewrite(kl _ _ (strlit "inner") _ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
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

Theorem registered_miss_group {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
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
exists top row src,heap_ptr_at t top /\truncate_row t top row /\(row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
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
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_relocated s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)
as(h & row & src & Ptr & TrRow & Rel & A & Grow & Id & Width & Addr & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_group u t h log src valuekey ret owns (row::peers) (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Tail)
as(top & updated & Pt & At & Span & Eq & W & Rt & Gt & Keep' & Rest').
assert(EndRow:truncate_row t top row).
{ destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
apply(raise_row_bound t h top row);[apply(truncate_row_segments u t h row TrRow D B)|lia].
intros b len a;exact(Rest' row b len a (or_introl eq_refl)). }
exists top,row,updated;split;[exact Pt|split;[exact EndRow|]]. split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End Qz33e9.

Module Qz33ea.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6b5 Qzdb Qze58 Qz46 Qz11fa Qzefa Qz170c Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz1175 Qzd66 Qz889 Qze55 Qze1d Qz189c.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Lemma payment_replaced_links {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns row:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
truncate_row t top row ->
(forall r,List.In r(old++fresh) ->table_address r=table_address row ->table_bytes r=table_bytes row) ->
(forall a,contained_word bs 80 a \/contained_word tx 72 a ->memory t a=memory s a) ->
(forall r,List.In r(old++fresh) ->table_address r<>table_address row ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->
caller_table_links s ->caller_table_links t.
Proof.
intros(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Done Width Cold Peer Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold heap_ptr_at in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t top q).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
gas_cell s base(record_offset spec)=Word(table_address item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item (in_or_app _ _ _ (or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r Ready(proj1 Tr));congruence).
subst item;destruct(decide(table_address r=table_address row))as[Same|Diff].
- exists row;exact(conj(eq_sym Same)(conj(eq_sym(Width r I Same))Done)).
- exists r;split;[reflexivity|split;[reflexivity|]];apply(widen_truncate_row t hp top r Grow);apply(truncate_row_segments s t hp r Tr Dom Byte).
exact(Peer r I Diff). }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Cold;right;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
destruct(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)as(next & Id & _ & Ready).
exists top,next;split;[exact Stop|split;[now rewrite Id,Cells|exact Ready]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
destruct(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)as(next & Id & Size & Ready).
exists top,next;split;[exact Stop|split].
+ rewrite Id.
destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Cold;[exact Val|]].
left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj Ready(eq_trans Size Wb)).
Qed.
End Qz33ea.

Module Qz33eb.
Import Qz99a Qz2ab5.
Import pan_commonProps.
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
Import Qzd6b Qz2119 Qz254e Qz249c Qz2127 Qz2126 Qz2122 Qz1 Qz1718 Qz1721 Qz1a85 Qzd57 Qz1611 Qz17 Qzefa Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1605 Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import Qz13e7 Qz14e7.
Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Import Qz3268 Qz3260 Qz2b72.
Import Qz2640 Qz11fa Qzd62 Qz13e5 Qz2f5 Qz18f8 Qz50 Qz4b.
Import panProps.

Import Qz33e7 Qz33e9 Qz33ea Qz33e6 Qz9f7 Qzdb.
Theorem registered_storage_miss {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret
cell dir floor packet bytes (wide X:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes /\caller_table_links u in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped s ->G s ->covered_reads dir (w2n arr+128)(w2n tx)X s ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
selected_storage s tx prior log kb address(w2n tx)items hp outer registry count ->
has_word s(strlit "key")kb ->
has_word s(strlit "addr")target ->has_word s(strlit "outer")address ->
(w2n target<=w2n log \/mixed_query s hp outer target) ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl (B & JB & BA & AT & AF) M ((Wide & Cat) & Links) Read
(pr & (rn & _ & _ & _ & _ & _ & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) K Addr Table Query Miss Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Wide as(top & old & fresh & warm & Full).
change(owned_rollback_layout s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P & _ & _ & BT & TF & FM & MF & FH & Bs & Ts & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_ & Ah & L & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & (Gr & Sep) & ND & Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A & C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
set(active:=(old++fresh)++warm)in *.
destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct Query as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp wide(outer::rest)).
{ refine(group_sub s hp wide active _ _ Gr).
intros q [<-|I0];[exact InO|exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->table_address outer<>table_address q)
by(intros q I;exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I)))).
assert(Log:wide log journal_bytes)by(apply Sub;left;left;right;right;right;left;right;split;reflexivity).
destruct(registered_miss_group s t hp log outer target kb ret wide rest
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Done & Rel & Align & Grow & Eq & Size & New & _ & _ & Gt & Unique & Keep & Peers).
assert(Sizes:forall q,List.In q active ->table_address q=table_address row ->
table_bytes q=table_bytes row /\table_stride q=table_stride row).
{ intros q I E;rewrite(reusable_address_unique s hp hp q outer(proj1(proj1 Gr q I))(proj1 Ro)(eq_trans E Eq)).
split;[exact(eq_sym Size)|destruct Rel as[->|[Stride _]];congruence]. }
assert(Moves:forall q,List.In q(old++fresh) ->table_address q=table_address row ->
row=q \/w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros q I E;rewrite(reusable_address_unique s hp hp q outer(proj1(proj1 Gr q(List.in_or_app _ _ _ (or_introl I))))(proj1 Ro)(eq_trans E Eq)).
destruct Rel as[R|[_ R]];auto. }
assert(Cells:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a ->memory t a=memory s a).
{ intros a [C|[C|C]].
- apply(Keep bs 80 a);[apply Sub;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[apply Sub;left;right;auto|right;lia|exact C].
- apply(Keep fence (w2n first-w2n fence) a);[apply Sub;right;auto|right;lia|unfold contained_word in *;lia]. }
assert(Other:forall r,List.In r(old++fresh) ->table_address r<>table_address row ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I Ne b len a;apply Peers with (q:=r);unfold rest;apply remove_spec;split;[apply List.in_or_app;now left|congruence]. }
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(run_keeps_key (strlit "bs") after_init_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(run_keeps_key (strlit "ts") ts_allow _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
assert(Span:w2n hp<=w2n stop<=w2n heap_limit)by lia.
assert(After:reusable_instance_group t stop wide(row::remove_address row active)).
{ refine(group_sub t stop wide _ _ _ Gt).
intros q [<-|I];[right;now left|right;right].
apply remove_spec in I as(A & D);apply remove_spec;split;[exact A|congruence]. }
pose proof(replace_lookup_rows s bs tx msg fence first hp old fresh warm wide row Full t stop Pt Align Span BG TG Dom Byte Cells Sizes After)as Post.
split.
- split.
+ exists stop,(List.map(replace_at_address row)old),(List.map(replace_at_address row)fresh),(List.map(replace_at_address row)warm);exact Post.
+ refine(registered_outer_catalog s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm
(w2n tx) parts records zones ix row M Cat Full Sub Post _ Moves (fun a C=>Cells a (or_intror(or_introl C))) Other Pt (proj1 Span)
_ _ Dom Byte Frozen _).
* rewrite Eq;exact(proj2 Slot).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity.
* intros b len Pick a C;destruct(Areas b len Pick)as(O & Lo & _);refine(Keep b len a (Incl b len O) _ C);right;lia.
- refine(payment_replaced_links s t bs tx msg fence first hp stop old fresh warm wide row Full Done _ _ Other Pt (proj1 Span)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
+ intros q I E;exact(proj1(Sizes q(List.in_or_app _ _ _ (or_introl I))E)).
+ intros a [C|C];apply Cells;auto.
Qed.
End Qz33eb.

Module Qz33ec.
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
Import Qz22b1 Qz22b2 Qz1a59 Qz2b53 Qzdb Qz1 Qz1a85 Qzd57 Qz17 Qzefa Qz2e73 Qzf0b Qz67b Qz9fd Qz1606 Qz6b0 Qzd66 Qz889 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Import Qz33e4 Qz33eb Qz254e Qz333a Qz30fd Qz18a4 Qz189c Qzd62 Qzd6b Qz18f8 Qz1605 Qz2640.
Theorem registered_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address items target ret X
cell dir floor packet (stop:word 64)(wide:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet(w2n stop-w2n packet) /\caller_table_links u in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
creation_journal_bounds bs tx log bo arr floor ->
G s ->covered_reads dir (w2n arr+128)(w2n tx)X s ->
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first (w2n tx) items ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
(forall q,List.In q items ->apart_from X q) ->G t.
Proof.
intros builder G Sub Incl Bounds Gs Read M R B A Addr Key Table Pos Run Away.
pose proof(runtime_subset s bs tx msg fence first X wide (proj1(proj1 Gs)) Incl)as RX.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address (w2n tx) items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s en Entry Gs)as Ge.
pose proof(covered_same _ _ _ _ s en Entry Read)as Ce.
refine(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide fin t Exit _).
destruct(classic(eval en storage_selection_guard=Some(ValWord(n2w 1))))as[Miss|Hit].
2:{ exact(registered_storage_hit en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret
cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Away Selected K Hit Update). }
refine(registered_storage_miss en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret
cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Selected K Ad T _ Miss Update).
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(created_outer_query en bs tx msg fence first hp outer target
(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created) (proj2 Slot) H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(preserve_reservations_frame s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell en tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique en hp top outer q (proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qz33ec.

Module Qz33ed.
Import Qz2110 Qz210f Qzef9.
Import Qz33e2 Qz33e3 Qz33ec Qz333a Qz30d3 Qz1830 Qz9ec.
Import Qz162.
Import Qz189c Qz4b Qzd6c.
Import Qz33e1 Qz3265 Qz30fd Qz31bf Qz18f8 Qz18a4 Qzd6b Qz2640 Qzc77 Qz13e5 Qz2f5 Qz2ff Qz13e7.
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
Import Qz1cb5 Qz226f Qz22b1 Qz2292 Qz1a59 Qz22a1 Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1bf Qze5 Qz1ebf Qz1192 Qz17 Qz1aa8 Qz1aa4 Qz60f Qz31f Qz7e Qz12f9 Qz115a Qz2eb2 Qz2ea0 Qz3115 Qz313b Qz31be Qz1a3 Qzd6c Qz5 Qz100d Qz1d Qz4b.
Import Qz313d Qz31a6.
Import Qz33e0 Qzd57 Qz67b Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem registered_store_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz7e.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
(forall a len,message_table_regions bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
under_output start frame_dispatch_call sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n(block_key_address bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->owns packet(w2n stop-w2n packet) ->
(forall b len,X b len ->owns b len) ->
G x ->R x ->
(store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z) /\
(forall rec,startup_stack x ev rec ->startup_stack z ev rec).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle
G R Sub Bounds (out & InitOut & Root) Nib Sp Pl Gap Space Packet Incl Rx Reads.
enough(Post:G z /\ (forall rec,startup_stack x ev rec ->startup_stack z ev rec)).
{ split;[|exact(proj2 Post)].
refine(registered_store_write_exit input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
cell dir floor packet stop owns D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle Sub Bounds Rx Reads (proj1 Post)). }
destruct Track as(Input & Mode0).
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(store_operand x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Bundle)as Init.
pose proof Init as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _) & _).
pose proof(read_indexes_state_frame x s bs tx eq_refl (proj1 Input))as Ix.
pose proof(proj2(setter_mode_keep x s bs tx msg fence first (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(preserve_reservations_frame x s bs tx msg fence first eq_refl) Mode0))as Query.
change(separated_block_account_key bs target \/created_key s bs tx msg fence first target)in Query.
assert(ModeKey:(created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qz1192.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT & item & address & inner & _ & _ & _ & _ & Rows & Sep).
assert(Away:forall q,List.In q inner ->apart_from X q).
{ intros q I b n0 d size O;exact(Sep q I b n0 d size (or_introl O)). }
enough(RowsPost:G z /\ (forall child rec,frame_record child ->startup_stack s child rec ->four_word_value s ->startup_stack z child rec)).
{ split;[exact(proj1 RowsPost)|].
intros rec Live.
exact(proj2 RowsPost ev rec Fr (startup_stack_frame_eq x s ev rec eq_refl Live)
(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Map) At) En)). }
refine(registered_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first first address inner target kb v X sys
cell dir floor packet stop owns D Sys (reached_trans _ _ _ _ _ _ Path Visit) U Pair Rows RT Away Room Low B L Addr Key ModeKey Run Time Query
(ex_intro _ out(conj InitOut(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Path Visit))))
Nib Sp Pl Bounds Gap Space _ (transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x s eq_refl Rx)
(covered_same _ _ _ _ x s eq_refl Reads) _).
- intros b len [A|(-> & ->)];[exact(Sub b len A)|exact Packet].
- intros en fin M Ge Ce Re Ad K Ox Pos Tail.
exact(registered_storage_update en fin bs pl rows n bo arr tx log buf msg fence first first kb address inner target v X
cell dir floor packet stop owns Sub Incl Bounds Ge Ce M Re B L Ad K Ox Pos Tail Away).
Qed.
End Qz33ed.

Module Qz33ee.
Import Qz214a Qz2169 Qz2168 Qzef9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz464 Qz1d6f Qz2148 Qz2149 Qz109f Qz3 Qz2f5 Qz352 Qze5 Qz2bf Qz45b Qz45f Qz1c2b Qz195d Qz17 Qz946 Qz944 Qz2ff Qz945 Qz51 Qz31f Qz7e Qz1233 Qz1a3 Qz5 Qz100d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_joint_flow {F}(h t:state 64 F) ev rec (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->startup_stack x ev rec ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
P h ->startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t /\startup_stack t ev rec.
Proof.
intros M Ev Fr Move Write Stack Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active L))Ev). }
refine(mapped_lexical_check opcode h (fun u=>P u /\startup_stack u ev rec) sstore_leaf sstore_calls M _ _ _ sstore_checked r t (conj Init Entry) Run _).
- intros x y Mx Eq D B (Px & Sx);split;[|exact(startup_stack_data x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L (Px & Sx) Body Flow.
split;[|exact(sstore_leaf_stack h x z ev rec q o (proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(sstore_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L (Px & Sx) En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|exact(startup_stack_data x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ split;[|exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)Px).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[|exact(Stack site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia))].
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz33ee.

Module Qz33ef.
Import Qz214a.
Import Qz33ee Qz216a Qz1d6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2168 Qz2169 Qz1d95 Qzdb Qz3 Qz1710 Qz46 Qze5 Qz1688 Qz45b Qz17 Qza4 Qzef9 Qz31f Qz7e Qz5 Qz100d Qz9ec Qz6b7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_joint_tables {F}(h t:state 64 F) ev rec r lower kb bs (P:state 64 F->Prop):
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->startup_stack x ev rec ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
P h ->startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t /\startup_stack t ev rec.
Proof.
intros M Ev Fr Move Step Key Fit Room Sk Write Pre Init Run Good Time.
refine(sstore_joint_flow h t ev rec P r lower M Ev Fr Move Step _ Pre Init Run Good Time).
intros site f args x body ls rt v z W L Here Ix Px En Body Bound.
assert(NoWrap:w2n(block_key_address bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) \/ startup_stack z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C (Sk site x L) NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Ix Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(sstore_stack_cells_keep x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold gas_cell;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qz33ef.

Module Qz33f0.
Import Qz33ef Qz216a Qzef9.
Import Qz2ff.
Import Qzd6c Qzd6b Qz333b.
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
Import Qz2485 Qz1f13 Qz20fd Qz2492 Qz2132 Qz2135 Qz214a Qz2136 Qz1f0f Qz2157 Qzd62 Qz3 Qz352 Qze5 Qzd57 Qz45b Qz1c2b Qz17 Qzdfe Qz31f Qz7e Qz3115 Qz313b Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Import Qz313d Qz31a6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import Qz13e8 Qz2e8f Qz3188 Qz333c Qz333a Qz3265 Qz30fd Qzd62 Qz18a4 Qz189c Qz18f8 Qzd68 Qz162 Qz4b Qz50 Qz67b.

Import Qz3336 Qz1916 Qz1a73 Qz1d6f.
Theorem registered_store_flow (h t:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G x /\Read x in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t /\
(forall rec,startup_stack h ev rec ->w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->I x ->startup_stack x ev rec ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
startup_stack t ev rec).
Proof.
intros builder G Read I Sub Room Bounds AreaBound M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max)) Rx)|].
intro C;refine(covered_band dir tx (w2n arr+128) sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q (_ & Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->operand_heap x y ->I x ->I y).
{ intros x y Mx Op (Pre & Rx & C).
pose proof Op as(Gl & D & B & W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl) W Rx)as(Ry & Cy).
exact(conj(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
enough(Step:forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z).
{ split;[exact(sstore_flow h t ev I r lower M Ev Fr Move Step Init Run Good Time)|].
intros rec Stack Fit RoomSk Keep.
exact(proj2(sstore_joint_tables h t ev rec r lower kb bs I M Ev Fr Move Step Kb Fit RoomSk All Keep Init Stack Run Good Time)). }
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof Pre as(Bundle & Rx & ReadX).
destruct Bundle as(RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep).

pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(cache_slot_below_block x ws bs item (proj1 Prefix) Place)as(_ & Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct Eff as[S|W].
{ refine(Move x z Mx _ Pre).
refine(conj Gl(conj D(conj B _))). intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);change(w2n a+8<=w2n heap_limit)in EndA;lia. }
split.
2:{ assert(Rz:Read z).
{ refine(covered_band dir tx (w2n arr+128) sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold heap_ptr_at;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y (Ly & _);pose proof Bounds as(_ & JBound & ArrBound & _);destruct W as[W|W];apply W;right;lia. }
split;[|exact Rz].
destruct W as[Words|Block].
2:{ exact(registered_key_area x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _
Mx Gl D B Block (fun p len O=>Sub p len (or_introl O)) AreaBound Bounds Rx). }
pose proof Bounds as(_ & JBound & ArrBound & TxBound & FloorBound).
assert(SafePrefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0 & os & fs & warm0 & H & Al & Max & BL & TL & MF0 & Fst & Limit & _).
split.
* refine(registered_heap_above x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) (w2n bs)
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (proj1 Rx) SafePrefix (N.le_refl _) ltac:(lia) ltac:(lia) _ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp0)by lia. refine(payment_links_window x z bs tx msg fence first hp0 hp0 owns hp0 0 (w2n bs)
(proj1(proj1 Rx)) H _ (N.le_refl _) (or_introl (show_fence)) (or_intror eq_refl) _ _ D B (N.le_refl _) (or_intror SafePrefix) _ (proj2 Rx)).
-- unfold heap_ptr_at;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
}
destruct(readable_storage_buffer_records_keep x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix Gl D B (or_intror W))as(_ & _ & _ & _ & Post).

split.
* refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ sel RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
* exists item,address,inner;refine(conj (conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++ exact(evm_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner kb
K88 ltac:(lia) Before After Gl D B Early Rows).
++ exact(key_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner
(proj1 Order) Gap After Gl D B Block Rows).
Qed.
End Qz33f0.

Module Qz33f1.
Import Qzd62.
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
Import Qzd6b Qzdf9 Qz2485 Qz1a59 Qz1d93 Qz1d99 Qz1d94 Qz1d95 Qz1f16 Qz170d Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qzf16 Qz17e Qz16f6 Qz1710 Qz16f8 Qze5 Qz1f29 Qz1688 Qz45b Qz1017 Qzf1d Qz1f25 Qz1f28 Qz2e59 Qzf1e Qz17 Qzdfe Qzded Qza4 Qz944 Qz63 Qz17c6 Qz1aab Qz2ff Qz3c Qz945 Qz31f Qz7e Qz50 Qz2e5c Qz843 Qz18bb Qzd6c Qz1a51 Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz13e9 Qz9ec Qz6b7 Qz170f Qz6b0 Qz162 Qz8c Qz4b.
Import Qz16ea.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Import Qz3336 Qz3339 Qz30fd Qz3265 Qz13e7.
Import Qz333a Qz333b Qz18a4 Qz189c Qz18f8 Qzd68 Qz2e8f Qz1a73 Qz1916 Qz2640 Qz1704 Qz16ff Qzd6c Qz50.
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
Import Qz1cc4 Qzd62 Qz3 Qzf16 Qz1710 Qze5 Qz1688 Qzd57 Qzf1e Qz17 Qzdfe Qz2ff Qz31f Qz7e Qz2e6f Qz3115 Qz313b Qz31aa Qz5 Qz100d Qz9ec Qz6b7.
Import Qz313d Qz31a6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import Qz31ab.
Theorem registered_store_warm (h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
(sel owns:word 64->N->Prop) site args body ls rt v cell dir floor packet (stop:word 64):
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Qz7e.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
(forall p len,sel p len ->owns p len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
G x ->Read x ->store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G z /\Read z.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run G Read Sub Incl Early Bounds Rx ReadX.
split;[exact(proj1(store_warm_site h x z bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
sel site args body ls rt v M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run))|].
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x e eq_refl Rx)as Rc.
destruct(registered_warm_storage e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v cell dir floor packet _ owns sel
ltac:(lia) Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order (runtime_subset e bs tx msg fence first _ owns (proj1(proj1 Rc)) Sub) Run Sub Early Bounds Incl
(conj(proj1 Rc)(conj(proj2 Rc)(covered_same _ _ _ _ x e eq_refl ReadX))))as(R & LinksZ & ReadZ).
exact(conj(conj R LinksZ)ReadZ).
Qed.
End Qz33f1.

Module Qz33f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5dc Qz3 Qz2f4 Qz5da Qz5dd Qz78e Qz13d7 Qz31f Qz7e Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import SourceSemantics Parameters.
Import list.
Import Qz2107 Qz1cc2 Qz1cc4 Qz1cc3 Qz1cba Qz2e78 Qz2e7a Qz1bf Qz60f Qz1d Qz12f9 Qz9fd Qzdfe Qz6b7 Qz9ec Qzdb Qz17 Qz22 Qz2ff Qz1a3 Qz100d Qzd6c Qz11fa.
Import ListNotations.

Import Qz2e7b Qzd6b Qz3115 Qz2485 Qz1a59 Qz67b Qz2e76 Qzf0b Qz46 Qzd62.
Import lemmas.
Theorem history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
216<=w2n bs ->runtime_tables_owning c bs tx msg fence first X ->
X base len ->w2n(block_key_address bs)+64<=w2n base ->contained_word base len watch ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
assert(RM:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first)
by(exists hp,o,f,w;exact R).
refine(storage_read_word c t bs pl rows n bo arr tx log builder msg fence first watch v M RM Sk Order
ltac:(unfold contained_word in Cell;lia) _ _ Run).
- intros x Rx G Dm B W.
pose proof(buffer_reservations c x (n2w 88) bs pl rows n bo arr tx log builder msg fence first RM
(N.le_refl 88) Floor Order G Dm B (fun p _ _ H=>W p H) X RT)as RTx.
set(base_regions:=message_table_regions bs pl rows n bo arr tx log builder fence first).
exists (fun p n=>base_regions p n \/X p n),base,len.
split;[exact(join_reservations x bs tx msg fence first base_regions X Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- destruct RT as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Own)as(_ & Size & End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact End.
Qed.
End Qz33f2.

Module Qz33f3.
Import Qz2ea0.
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
Import Qz1cc3 Qz1cba Qz1f39 Qz1aa1 Qz1a93 Qz20f5 Qz319 Qz2f5 Qz2e60 Qz437 Qz1a88 Qz1bf Qz22 Qz43d Qz11fa Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz2e85 Qz2eae Qzc77 Qz1a3 Qzdea Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162.
Import Qz2e71 Qz21b1.
Import Qz436 Qz20b9 Qz1a85 Qzd57 Qz260 Qz2eaf Qz2eb4 Qz2eb2 Qz4b.
Import Qz21e4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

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
Import Qz3268 Qz3260 Qz2b72.
Theorem registered_storage_witness input ctxt s0 fuel sys s t lower ws item bs pl rows n bo arr tx log buf msg fence first ret
cell dir floor packet bytes (owns sel:word 64->N->Prop) hp old fresh warm:
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
live_cache s ws item ->reader_ready s ws ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
apart_from(read_segments bs tx msg ((old++fresh)++warm))item ->
covered_reads dir (w2n arr+128) (w2n tx) sel s ->cache_clear_of sel s ->(forall b len,sel b len ->24<=len) ->w2n bs<=w2n arr+128 ->
G s ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros builder G D start Sys At U P Work WS Live Reader Lay Sub Away Read ClearCache Sizes Early ((_ & Cat) & Links) Run Time.
pose proof Live as(h & Ptr & _ & _ & Min & WC).
set(tables:=(old++fresh)++warm)in *.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & Gr & _).
assert(Group:reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log builder fence first)tables).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & Sep);split;[exact R|].
intros b len x size O Seg;exact(Sep b len x size (Sub b len O) Seg). }
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
set(X:=fun b len=>read_segments bs tx msg tables b len \/
(directory_read_piece s hp dir parts records zones b len \/instance_segments ix b len)).
assert(Clear:apart_from X item).
{ intros b len x size [R|R] Seg;[exact(Away b len x size R Seg)|].
exact(ClearCache ws item Live b len (proj1(Areas b len R)) x size Seg). }
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(dispatch_nibble_origin input ctxt s0 fuel sys after_storage_mark s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|Selected];try solve[lia].
2:{ destruct(Areas b len Selected)as(Pick & Lo & Hi);specialize(Sizes b len Pick);lia. }
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n sponge_frontier)with 2701132496 in Sponge;lia. }
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & AwayPost & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qz1aa1.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold heap_ptr_at in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Frame:forall b len a,X b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold contained_word in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
assert(Cells:forall a,lookup_layout_cell bs tx msg tables a ->memory t a=memory s a).
{ intros a [C|[C|[C|(r & b & len & I & Sg & C)]]].
+ apply(Frame bs 80 a);[left;left;auto|exact C].
+ apply(Frame tx 72 a);[left;right;left;auto|exact C].
+ apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+ apply(Frame b len a);[left;do 3 right;exists r;auto|exact C]. }
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;unfold storage_witness_keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;unfold storage_witness_keys;cbn;tauto).
split.
- split.
+ refine(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Lay t stop Top Al Span BG TG Dom Byte _).
exact Cells.
+ refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp stop old fresh warm
(w2n tx) parts records zones ix Ms Cat Lay Cold Top (proj1 Span) (Names _ _) (Names _ _) Dom Byte Frozen _).
* unfold storage_witness_keys;cbn;tauto.
* unfold storage_witness_keys;cbn;tauto.
* intros b len Pick a C;exact(Frame b len a (or_intror Pick) C).
- exact(payment_cold_growth s t bs tx msg fence first hp stop old fresh warm owns Lay Cold Top (proj1 Span)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
Qed.
End Qz33f3.

Module Qz33f4.
Import Qz45b Qz31f.
Import List.
Import Qz4b.
Import Qzd68 Qz1757.
Import ListNotations.
Import Qz67b Qz7e Qz45f Qz50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz972 Qz973 Qz6b5 Qz3 Qz1 Qz18ed Qz12c7 Qz17 Qz2ff Qz67e Qz945 Qz30d5 Qz1a7a Qz5 Qz6b0 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd6b Qz1ef5 Qz1ef6 Qz1a78 Qz1a77 Qzd62 Qzdb Qz46 Qzc30 Qz3342 Qz18a4 Qzd6c Qzf0b Qz9fd Qz162 Qzd66 Qz889 Qze1d Qz189c Qze55 Qzefa Qz1a5b.

Import Qz994 Qz248f Qz333a.

Theorem registered_storage_block_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop key result (owns:word 64->N->Prop):
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped s ->readable_block s bs key ->
has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
G s ->G t.
Proof.
intros G Sub M Ready K Run Init.
pose proof(proj1(proj1 Init))as Tables.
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

destruct(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s en Entry Init)as(Live & Links).
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin t Exit).
split.
- exact(proj1(registered_mark_set en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop tab key (n2w 1) ret owns
Sub Me Live (or_introl SlotE) (linked_mark_support en owns tab key TargetE) T Key V Body)).
- assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
exact(payment_runtime_set_by en fin bs tx msg fence first owns true account_index_table
tab key (n2w 1) ret (proj1 Live) B T0 Links (fun _=>eq_refl) ltac:(apply in_or_app;right;left;reflexivity)
SlotE Me T Key V (or_introl TargetE) Body).
Qed.
End Qz33f4.

Module Qz33f5.
Import Qz3265 Qz30fd Qz13e7 Qz2a5 Qz390 Qz20fd Qz1f40.
Import Qz2640.
Import Qz6b0 Qz315a Qz314f Qz3151.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz993 Qzd6b Qzdf9 Qz1f1b Qz1ef2 Qz1cc4 Qz1f40 Qz2293 Qz20fd Qz248f Qz1f0f Qz1cc2 Qz1f42 Qz1cc0 Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1710 Qz1a85 Qz1688 Qzd57 Qz17 Qzdfe Qza4 Qz50 Qz2eba Qz2ebb Qz5 Qz67b Qz100d Qz9ec Qz6b7 Qz170f Qz1ad8 Qz162 Qz8c.
Import Qz1a59 Qz18bb Qz2485.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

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
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.

Import Qz3336 Qz3350 Qz333a Qz18f8 Qz18a4 Qz189c.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Theorem registered_storage_prefix (c t:state 64 F) addr v:
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->G c ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\G mid /\(readable_block c bs addr ->readable_block mid bs addr) /\
(forall w item kb sel,
88<=w2n w ->cache_prefix c w item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_placed c w bs ->covered_reads dir (w2n arr+128) (w2n tx) sel c ->
(forall b len,sel b len ->owns b len) ->
cache_prefix mid w item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_placed mid w bs /\covered_reads dir (w2n arr+128) (w2n tx) sel mid).
Proof.
intros M Addr Sk Order Early Inv Run.
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
pose proof(proj1 M)as C.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
- pose proof(registered_key_area c x1 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M G1 D1 B1 (fun ptr W=>U1 ptr W) Sub Early Bounds Inv)as Iu.
assert(Mu:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(K:has_word x1(strlit "k")(block_key_address bs))by apply bind_same.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member x1 tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read x1 mid 24 "k" tx (table_address q) (block_key_address bs) (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x1 en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 24=Word(table_address q));rewrite Entry;exact(proj2 Slot). }

pose proof(transient_query bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(owned_transaction_mark en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (table_address q) (block_key_address bs) (n2w 1) r owns spec
Cover Me (proj1 Ie)(proj2 Ie) Member ltac:(cbn;tauto) Bound Query Tab Key Val Ev)as(Done & _).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as EndReg.
split;[exact EndReg|].
set(builder:=BuilderKeyBuffer buf).
assert(Rc0:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first)
by exact(runtime_subset c bs tx msg fence first _ owns (proj1(proj1 Inv)) Sub).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
split.
{ intro Original.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Original))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
Rx (readable_block_frame z1 x1 bs addr eq_refl Kz) Mu K Mark). }
intros w item kb sel Low Cache Placed Read Inc.
pose proof(proj1 Iu)as(Tables & _).
pose proof Tables as(hp & os0 & fs0 & wa0 & H & Al & Lim & _ & _ & _ & _ & _ & Bsg & Tsg & _).
destruct(proj2 Iu bs tx Bsg Tsg)as(_ & Fields & _).
destruct(linked_storage_mark x1 mid bs tx msg fence first owns
ltac:(apply Sub;left;left;left;auto) ltac:(apply Sub;left;right;auto) ltac:(apply Sub;right;auto)
Mu Tables ltac:(apply Sub;left;apply active_key_region)
(Fields (Build_record_table 24 52 56 32) ltac:(cbn;tauto)) Order K Mark)as(_ & Hold & Preserve).
split;[exact(Preserve w item kb pl rows n bo arr log builder
(cache_code_key_frame c x1 w item kb bs pl rows n bo arr tx log builder msg fence first Cache Order G1 D1 B1 U1))|].
split.
+ refine(cache_placed_slab c mid w bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros a LowA HighA;transitivity(memory x1 a).
* apply(Hold (n2w 88)(w2n bs+80-88));[apply Sub;left;left;do 5 right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
* apply U1;left;destruct Order;lia.
+ destruct(checked_success_heap_growth (mark_read_call 24 "k") x1 mid hp None ltac:(vm_compute;reflexivity) Mu H Al Lim Mark Logic.I)as(top & Ptr & _ & Grow & _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Byte & _).
assert(Gx:globals x1=globals c)by exact G1.
refine(covered_band dir tx (w2n arr+128) sel c mid M Read _ (eq_trans Dom D1) (eq_trans Byte B1) _ _ _).
* intros h1 E;unfold heap_ptr_at in E,H;rewrite Gx,E in H;injection H as <-;exists top;auto.
* transitivity(FLOOKUP(globals x1)(strlit "bal_accounts"));[|now rewrite Gx].
exact(full_globals_sound _ _ (@checked_keys_sound F (strlit "bal_accounts")) (mark_read_call 24 "k")
ltac:(vm_compute;reflexivity) x1 mid _ (proj1 Mu) Mark).
* transitivity(FLOOKUP(globals x1)(builder_index_name false));[|now rewrite Gx].
exact(full_globals_sound _ _ (@checked_keys_sound F (builder_index_name false)) (mark_read_call 24 "k")
ltac:(vm_compute;reflexivity) x1 mid _ (proj1 Mu) Mark).
* intros b0 len O Lo _ a Cell;rewrite(Hold b0 len a (Inc b0 len O) Cell).
apply U1;right;unfold contained_word in Cell;lia.
Qed.
End Lookup.
End Qz33f5.

Module Qz33f6.
Import Qzd68.
Import Qz315c Qz314f Qzf17.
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
Import Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz20dd Qz2192 Qz248f Qz2495 Qz2490 Qz1d6e Qz1cc2 Qz1f2c Qz3 Qz1 Qz1a85 Qz1bf Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz19d Qz7e Qz9ff Qz12f9 Qz50 Qz2e71 Qz2eab Qz2eac Qz3195 Qz30f3 Qzc77 Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz162.
Import Qz1a59 Qz18bb Qzd6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2ea0.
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
Import Qz1cc3 Qz1cba Qz1f39 Qz1aa1 Qz1a93 Qz20f5 Qz319 Qz2f5 Qz2e60 Qz437 Qz1a88 Qz1bf Qz22 Qz43d Qz11fa Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz2e85 Qz2eae Qzc77 Qz1a3 Qzdea Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162.
Import Qz2e71 Qz21b1.
Import Qz436 Qz20b9 Qz1a85 Qzd57 Qz260 Qz2eaf Qz2eb4 Qz2eb2 Qz4b.
Import Qz21e4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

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
Import Qz3268 Qz3260 Qz2b72.
Import Qz33f3 Qz33f4 Qz3265 Qz333a Qz1553 Qz2a5 Qz390 Qz1ad8 Qzd62.
Theorem registered_placed_reader body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
reached Qz1d.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->cache_placed c ws bs ->
cache_record_gaps bs tx msg item ->storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
covered_reads dir (w2n arr+128) (w2n tx) sel c ->cache_clear_of sel c ->
(forall b len,sel b len ->owns b len) ->w2n bs<=w2n arr+128 ->
G c ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->G t.
Proof.
intros builder G D start Choice Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Early Init Run Cut.
assert(Frame:forall u z,state_frame z=state_frame u ->G u ->G z)
by(intros u z;apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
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
- exact(Frame c t E Init).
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
pose proof(Frame c mark Entry Init)as Rm.
pose proof(Frame marked before Next
(registered_storage_block_mark mark marked bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr val owns Sub Mm Rk A Write Rm))as Rb.
assert(Cov:covered_reads dir (w2n arr+128)(w2n tx) sel marked).
{ pose proof(proj1(proj1 Rm))as(hp & os & fs & wa & H & Al & Lim & _).
destruct(checked_success_heap_growth (function_body guestFn_record_pre_state_read) mark marked hp (Some(panSem.Return val)) ltac:(vm_compute;reflexivity) Mm H Al Lim Write Logic.I)as(top & Ptr & _ & Grow & _).
destruct(evaluate_invariants _ _ _ _ Write)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel mark marked Mm (covered_same _ _ _ _ c mark Entry Cover) _ Dom Byte _ _ _).
- intros h E;unfold heap_ptr_at in E,H;rewrite H in E;injection E as <-;exists top;auto.
- exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory (strlit "bal_accounts")) (function_body guestFn_record_pre_state_read)
ltac:(vm_compute;reflexivity) mark marked _ (proj1 Mm) Write).
- exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory (builder_index_name false)) (function_body guestFn_record_pre_state_read)
ltac:(vm_compute;reflexivity) mark marked _ (proj1 Mm) Write).
- intros b len O _ _ a Cell.
exact(proj2(readable_storage_mark_owned mark marked bs tx msg fence first addr val owns Mm Rk A Write (proj1(proj1 Rm))
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) ltac:(apply Sub;left;right;auto)) b len a (Incl b len O) Cell). }
pose proof(proj1 Cache)as Live.
destruct Cb as(Lb & _ & _ & hq & old2 & fresh2 & warm2 & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl2 & Tr2 & Wa2 & G2 & _) & Sep).
pose proof(proj1(proj1 Rb))as(hp & old & fresh & warm & Lay).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BlT & TrT & WaT & GT & _ & Bounds).
assert(Eo:old2=old).
{ apply(reusable_bound_rows_agree before hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(reusable_bound_rows_agree before hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(reusable_bound_rows_agree before hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.

apply(Frame done_ t Exit).
refine(registered_storage_witness input ctxt s0 k sys before done_ lower ws item bs pl rows n bo arr tx log buf msg fence first v
cell dir floor packet _ owns sel hp old fresh warm D Sys Path U P Work WS Lb Ready Lay (fun b len O=>Sub b len(or_introl O)) _
(covered_same _ _ _ _ marked before Next Cov) _ (fun b len O=>proj1(proj2(Bounds b len(Incl b len O)))) Early Rb Read Time).
+ intros b len d size I Seg.
destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & In & Part)]]].
* destruct(proj1(Loc d size Seg));destruct Order;unfold segment_apart;lia.
* exact(proj1(proj2(Loc d size Seg))).
* exact(proj2(proj2(Loc d size Seg))).
* destruct(Sep r In d size b len (or_intror Seg) Part);[right|left];assumption.
+ intros w q L;destruct(live_cache_unique before ws item w q Lb L)as(-> & ->);exact(Clear ws item Live).
Qed.
End Qz33f6.

Module Qz33f7.
Import Qzd68.
Import Qz315c Qz314f Qzf17.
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
Import Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz20dd Qz2192 Qz248f Qz2495 Qz2490 Qz1d6e Qz1cc2 Qz1f2c Qz3 Qz1 Qz1a85 Qz1bf Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz19d Qz7e Qz9ff Qz12f9 Qz50 Qz2e71 Qz2eab Qz2eac Qz3195 Qz30f3 Qzc77 Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz162.
Import Qz1a59 Qz18bb Qzd6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2ea0.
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
Import Qz1cc3 Qz1cba Qz1f39 Qz1aa1 Qz1a93 Qz20f5 Qz319 Qz2f5 Qz2e60 Qz437 Qz1a88 Qz1bf Qz22 Qz43d Qz11fa Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz2e85 Qz2eae Qzc77 Qz1a3 Qzdea Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162.
Import Qz2e71 Qz21b1.
Import Qz436 Qz20b9 Qz1a85 Qzd57 Qz260 Qz2eaf Qz2eb4 Qz2eb2 Qz4b.
Import Qz21e4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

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
Import Qz3268 Qz3260 Qz2b72.
Import Qz33f3 Qz33f4 Qz3265 Qz333a Qz1553 Qz2a5 Qz390 Qz1ad8 Qzd62.
Import Qz33f5 Qz33f6 Qz18f8 Qz100d Qz6b7.

Theorem registered_current_storage input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->88<=w2n ws ->
reached Qz1d.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->cache_placed c ws bs ->
cache_record_gaps bs tx msg item ->storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
covered_reads dir (w2n arr+128) (w2n tx) sel c ->cache_clear_of sel c ->
(forall b len,sel b len ->owns b len) ->
G c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->G t.
Proof.
intros builder G D start Sk Early Bounds Room Low Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Mc.
destruct(registered_storage_prefix bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns
Sub Room Bounds c t addr v Mc Addr Sk Order Early Init Run)as(mid & last & Path & Tail & Exit & Name & I & Keep & Carry).
destruct(Carry ws item kb sel Low Cache Placed Cover Incl)as(Cm & Pm & Rm).
apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last t Exit).
refine(registered_placed_reader read_storage_suffix input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D (or_intror eq_refl) Sys (reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Path))
U P Work WS Cm Pm Loc Order (Keep Key) Name Sub Rm _ Incl ltac:(destruct Order;lia) I Tail Cut).
intros w q L;destruct(live_cache_unique mid ws item w q (proj1 Cm) L)as(-> & ->).
exact(Clear ws item (proj1 Cache)).
Qed.
End Qz33f7.

Module Qz33f8.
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
Import Qz2192 Qz248f Qz1a59 Qz1cc2 Qz1f42 Qz2157 Qzd62 Qz3 Qz1 Qz1a85 Qz1bf Qzd57 Qzdfe Qz60f Qz7e Qz12f9 Qz313d Qz2e71 Qz3197 Qz30f3 Qz3196 Qz3115 Qz313b Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz6b7 Qz162.
Import Qz31b6 Qz33f2 Qz2e7c Qz2e7a Qz1b90 Qz1cc4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=function_body guestFn_get_storage_original \/
(body=read_storage_body /\w2n(block_key_address bs)+64<=w2n log /\remaining_links c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion c t /\
forall base len watch,X base len ->w2n(block_key_address bs)+64<=w2n base ->
contained_word base len watch ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
destruct(store_read_motion_bundle body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next & Move).
split;[exact Next|split;[exact Move|]].
intros base len watch Own High Cell.
destruct Init as(RT & item & address & inner & (Place & Cache) & _ & _ & Clear & _).
pose proof(cache_slot_below_block c ws bs item (proj1 Cache) Place)as(_ & Bound).
assert(Low:w2n ws<=w2n base)by(destruct Order;lia).
assert(Sep:apart_from(watched_region base len)item).
{ intros u m d size (-> & ->);exact(Clear base len Own d size). }
destruct Choice as[->|(-> & _ & _ & Sk)].
- exact(original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
addr v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- exact(history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache Sk Order ltac:(lia) RT Own High Cell Run).
Qed.
End Qz33f8.

Module Qz33f9.
Import Qz2f5 Qz13e5.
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
Import Qz2192 Qz248f Qz1a59 Qz1cc2 Qz1f42 Qz2157 Qzd62 Qz3 Qz1 Qz1a85 Qz1bf Qzd57 Qzdfe Qz60f Qz7e Qz12f9 Qz313d Qz2e71 Qz3197 Qz30f3 Qz3196 Qz3115 Qz313b Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz6b7 Qz162.
Import Qz31b6 Qz33f2 Qz2e7c Qz2e7a Qz1b90 Qz1cc4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzd68.
Import Qz315c Qz314f Qzf17.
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
Import Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz20dd Qz2192 Qz248f Qz2495 Qz2490 Qz1d6e Qz1cc2 Qz1f2c Qz3 Qz1 Qz1a85 Qz1bf Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz19d Qz7e Qz9ff Qz12f9 Qz50 Qz2e71 Qz2eab Qz2eac Qz3195 Qz30f3 Qzc77 Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz162.
Import Qz1a59 Qz18bb Qzd6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2ea0.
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
Import Qz1cc3 Qz1cba Qz1f39 Qz1aa1 Qz1a93 Qz20f5 Qz319 Qz2f5 Qz2e60 Qz437 Qz1a88 Qz1bf Qz22 Qz43d Qz11fa Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz2e85 Qz2eae Qzc77 Qz1a3 Qzdea Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162.
Import Qz2e71 Qz21b1.
Import Qz436 Qz20b9 Qz1a85 Qzd57 Qz260 Qz2eaf Qz2eb4 Qz2eb2 Qz4b.
Import Qz21e4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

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
Import Qz3268 Qz3260 Qz2b72.
Import Qz33f3 Qz33f4 Qz3265 Qz333a Qz1553 Qz2a5 Qz390 Qz1ad8 Qzd62.
Import Qz33f5 Qz33f6 Qz18f8 Qz100d Qz6b7.

Import Qz33f7 Qz33f8.

Theorem registered_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v
cell dir floor packet stop (owns sel:word 64->N->Prop):
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
88<=w2n ws ->w2n ws<=w2n bs ->G c ->R c ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=function_body guestFn_get_storage_original \/
(body=read_storage_body /\w2n(block_key_address bs)+64<=w2n log /\remaining_links c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\cache_motion c t /\
G t /\R t /\
forall base len watch,sel base len ->w2n(block_key_address bs)+64<=w2n base ->
contained_word base len watch ->memory t watch=memory c watch.
Proof.
intros G R Sub Incl Room Bounds Buffer Low WS Reg Reads D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
pose proof Bounds as(_ & JB & BA & _).
assert(Early:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
destruct(history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next & Move & Hold).
refine(conj Next(conj Move(conj _(conj _ Hold)))).
- destruct Init as(_ & item & address & inner & (Place & Cache) & Loc & _ & Clear & _).
assert(Safe:cache_clear_of sel c).
{ intros w q Lq;destruct(live_cache_unique c ws item w q (proj1 Cache) Lq)as(-> & ->);exact Clear. }
destruct Choice as[->|(-> & _ & _ & Sk)].
+ exact(registered_placed_reader _ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D (or_introl eq_refl) Sys At U P Work WS Cache Place Loc Order Key Addr Sub
Reads Safe Incl ltac:(lia) Reg Run Cut).
+ exact(registered_current_storage input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D Sk Early Bounds Room Low Sys At U P Work WS Cache Place Loc Order Key Addr Sub Reads Safe Incl Reg Run Cut).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Mc.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel c t Mc Reads _ Dom Byte _ _ _).
+ intros h H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(returning_marked_heap_floor body c t(w2n hp)v (proj1 Mc)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (body,c)(proj1 Mc) _ _ _ Run);destruct Choice as[->|(-> & _)];vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (body,c)(proj1 Mc) _ _ _ Run);destruct Choice as[->|(-> & _)];vm_compute;reflexivity.
+ intros b len O Lo _ a Cell;exact(Hold b len a O ltac:(lia) Cell).
Qed.
End Qz33f9.

Module Qz33fa.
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
Import Qz3115 Qz3260.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_store_bundle_region (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb (sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b /\w2n b+len<=w2n first))) ->
w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder ((w0 & i0 & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Own Clean Ends Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
set(X:=fun b len=>sel b len \/cache_regions ws item b len).
assert(Clear:forall q,List.In q inner ->apart_from X q).
{ intros q I.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ destruct(Ends b len W)as[Old|[From To]].
2:{ pose proof(proj2(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)
fence (w2n first-w2n fence) d size (or_introl(or_intror(conj eq_refl eq_refl))) Seg)as Sep.
unfold segment_apart in *;lia. }
left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
destruct(N.lt_ge_cases lo (w2n b+len))as[Large|Small].
- apply(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+ pose proof(cache_slot_below_block s ws bs item Cache Place);lia.
+ right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
assert(Base:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner).
{ destruct Prev as(pr & Data & Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low (Floor p RegP))]. }
split;[exact Own|].
exists item,address,inner.
exact(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj(Clean ws item Cache)(conj Base Clear))))).
Qed.

Theorem history_store_bundle (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb (sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
runtime_tables_owning s bs tx msg fence first sel ->
cache_clear_of sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->
w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder Storage Own Clean Ends.
exact(history_store_bundle_region s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Own Clean (fun b len W=>or_introl(Ends b len W))).
Qed.
End Qz33fa.

Module Qz33fb.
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
Import Qzd6b Qzdf9 Qz2485 Qz1a59 Qz1d93 Qz1d99 Qz1d94 Qz1d95 Qz1f16 Qz170d Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qzf16 Qz17e Qz16f6 Qz1710 Qz16f8 Qze5 Qz1f29 Qz1688 Qz45b Qz1017 Qzf1d Qz1f25 Qz1f28 Qz2e59 Qzf1e Qz17 Qzdfe Qzded Qza4 Qz944 Qz63 Qz17c6 Qz1aab Qz2ff Qz3c Qz945 Qz31f Qz7e Qz50 Qz2e5c Qz843 Qz18bb Qzd6c Qz1a51 Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz13e9 Qz9ec Qz6b7 Qz170f Qz6b0 Qz162 Qz8c Qz4b.
Import Qz16ea.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* Only words in the selected intervals must stay fixed. All registered
   intervals must remain separated, including those outside the selection. *)
Definition history_buffer_reservations {F}(x y:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):Prop:=
forall X,runtime_tables_owning x bs tx msg fence first X ->
runtime_tables_owning y bs tx msg fence first X /\
forall b len a,X b len ->sel b len ->w2n(block_key_address bs)+64<=w2n b ->contained_word b len a ->memory y a=memory x a.

Lemma history_buffer_reservations_frame {F}(x y:state 64 F)bs tx msg fence first sel:
state_frame y=state_frame x ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(preserve_reservations_frame x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal (@memory _ _) E:memory y=memory x).
Qed.

Lemma history_buffer_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first sel:
history_buffer_reservations x y bs tx msg fence first sel ->
history_buffer_reservations y z bs tx msg fence first sel ->
history_buffer_reservations x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry & I);destruct(B X Ry)as(Rz & J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.

Lemma history_buffer_reservations_low {F}(x y:state 64 F)bs tx msg fence first sel:
preserves_reservations x y bs tx msg fence first ->
(forall a,w2n(block_key_address bs)+64<=w2n a ->w2n a+8<=w2n heap_limit ->memory y a=memory x a) ->
history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b len a O S L (Lo & Hi);destruct(Fit b len O)as(_ & _ & Bound);apply K;lia.
Qed.
(* The storage key already belongs to the message layout.  Use that
   separation to admit a resident query without ordering the warm tables. *)
Lemma history_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
history_buffer_reservations c t bs tx msg fence first (fun _ _=>True).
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
refine(history_buffer_reservations_trans c e _ bs tx msg fence first (fun _ _=>True) (history_buffer_reservations_low c e _ _ _ _ _ _ Pre _) _).
{ intros ptr LoP _;apply U1;right;lia. }
refine(history_buffer_reservations_trans e u2 _ bs tx msg fence first (fun _ _=>True) _ (history_buffer_reservations_frame u2 _ bs tx msg fence first (fun _ _=>True) Final)).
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
Theorem history_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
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
{ intros G W;refine(history_buffer_reservations_low x z _ _ _ _ _ _ (buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _) _).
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
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
refine(history_buffer_reservations_trans x c z bs tx msg fence first _ (history_buffer_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
pose proof(history_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia) Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order (rt_same x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl) Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post & Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+ exact(Get eq_refl v eq_refl).
Qed.
Definition history_load_words {F}(x z:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):=
forall X,runtime_tables_owning x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->w2n(block_key_address bs)+64<=w2n b ->contained_word b len addr ->
memory z addr=memory x addr.

Theorem history_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->history_load_words x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->
qbb h ev rec t /\history_load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
(* Once get_storage returns, the suffix is stack-only. The second
    disjunct therefore records the final result without re-establishing
    a table invariant at the end of the storage lookup. *)
set(Done:=history_load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:qbb h ev rec t /\I t).
2:{ destruct End as(Stack & End);split;[exact Stack|]. destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (or_introl(history_buffer_reservations_frame h h _ _ _ _ _ _ eq_refl)) Q Run Good).
- intros x z E D B [Prior|Result];[left|now right].
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior (history_buffer_reservations_low x z _ _ _ _ _ _ _ _)).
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
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior (history_buffer_reservations_low x z _ _ _ _ _ _ _ (fun u _ H=>LowW u H))).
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
left;refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior
(history_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qz33fb.

Module Qz33fc.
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
Import Qz1cc4 Qzd62 Qz3 Qzf16 Qz1710 Qze5 Qz1688 Qzd57 Qzf1e Qz17 Qzdfe Qz2ff Qz31f Qz7e Qz2e6f Qz3115 Qz313b Qz31aa Qz5 Qz100d Qz9ec Qz6b7.
Import Qz313d Qz31a6.
Import Qz33fb Qz67b Qz9fd Qzd6c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_warm_site (h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz7e.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall base len watch,X base len ->w2n log+journal_bytes<=w2n base ->contained_word base len watch ->
memory z watch=memory x watch.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(store_operand x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre)as Init.
destruct Init as(RT & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(history_warm_storage e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
ltac:(lia) Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order RM Run X RT)as Pass.
intros base len watch Own High Cell.
exact(proj2 Pass base len watch Own I ltac:(lia) Cell).
Qed.
End Qz33fc.

Module Qz33fd.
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
Import Qz2485 Qz1f13 Qz20fd Qz2492 Qz2132 Qz2135 Qz214a Qz2136 Qz1f0f Qz2157 Qzd62 Qz3 Qz352 Qze5 Qzd57 Qz45b Qz1c2b Qz17 Qzdfe Qz31f Qz7e Qz3115 Qz313b Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Import Qz313d Qz31a6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_store_flow (h t:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r watch:
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory x watch=memory h watch in
w2n watch+8<=scratchStart ->w2n log<=w2n watch ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t.
Proof.
intros I Below Upper M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(sstore_flow h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op (Pre & Same).
split;[exact(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
exact(eq_trans(proj2(proj2(proj2 Op))watch Below)Same).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as(Pre & Motion).
destruct Pre as(RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(cache_slot_below_block x ws bs item (proj1 Prefix) Place)as(_ & Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
2:{ transitivity(memory x watch);[|exact Motion].
destruct Eff as[S|[Early|Block]].
- apply S;intro Bad;pose proof(stack_cells_high ev watch Fr Bad);change(w2n watch+8<=w2n heap_limit)in Below;lia.
- apply Early;right;lia.
- apply Block;right;lia. }
destruct Eff as[S|W].
+ refine(store_operand x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj G(conj D(conj B _))) (conj RT _)).
* intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);change(w2n a+8<=w2n heap_limit)in EndA;lia.
* exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+ destruct(readable_storage_buffer_records_keep x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B (or_intror W))as(_ & _ & _ & _ & Post).

split.
* refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
* exists item,address,inner;refine(conj (conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++ exact(evm_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner kb
K88 ltac:(lia) Before After G D B Early Rows).
++ exact(key_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner
(proj1 Order) Gap After G D B Block Rows).
Qed.
End Qz33fd.

Module Qz33fe.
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
Import Qz1cb6 Qz1ef1 Qz20fd Qz1ef3 Qz1d6e Qzd62 Qz3 Qz2f5 Qz1 Qz1bf Qze5 Qzd57 Qz45b Qz2e7e Qz17 Qz90 Qz10 Qzef9 Qz7e Qz50 Qz51 Qz3115 Qz13e8 Qz1919 Qz1a51 Qz5 Qz1cd2 Qzc.
Import Qz313d Qz1cc4 Qz31a6.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_store_return (s t:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X watch:
let builder:=BuilderKeyBuffer buf in
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory x watch=memory s watch in
w2n watch+8<=scratchStart ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached frame_dispatch_call s (function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
(forall ret,r=Some(panSem.Return ret) ->state_frame t=state_frame y) ->
I y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros builder I Below Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=dispatch_entry s(n2w 85)).
pose proof(reached_dispatch_entry frame_dispatch_call s s t _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\finish_or_error r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
assert(Found:exists y,state_frame z=state_frame y /\I y /\startup_stack y ev rec).
{ assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv & R & -> & _)|(exn & hd & R & _)].
+ exact Fin.
+ fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(handler_exception_gen frame_dispatch_call s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl (fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y & SF & ((RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep) & Same) & Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y /\be x=be y /\
(forall name,List.In name catalog_opcode_keys ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\
(forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,dispatch_return_frame u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write (Dom & Byte & Keys & Words).
assert(Data:memaddrs v=memaddrs u /\be v=be u /\
(forall name,List.In name catalog_opcode_keys ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_ & D & B & K & _)];[|exact(conj D(conj B K))].
split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]].
intros;now rewrite(f_equal (@globals 64 _) E:globals v=globals u). }
destruct Data as(D & B & K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(rows_dispatch_call bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;
split;[exact(rows_frame_step y z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner Before After SF Rows)|];
split;[refine(Keep y z (or_introl SF) _ _);[intros;now rewrite(f_equal (@memory 64 _) SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|
exact(startup_stack_data y z ev rec (f_equal (@memory_globals _) SF) Stack)]) Call)
as(Next & (Dm & Byte & Keys & Words) & _).
now rewrite(Words watch Below).
Qed.
End Qz33fe.

Module Qz33ff.
Import Qz2f3f.
Import Qz33af Qz33c6 Qz2fd1 Qz235d.
Import Qz33c7 Qz33c8.
Import Qz473.
Import Qz33c9 Qz313e Qz333d Qz1197 Qz2081 Qz1d59 Qz90 Qz1911.
Import Qz33d9 Qz1a59 Qz18bb Qz3313.
Import Qz1d6c Qz242d Qz1f4f Qzd62 Qzf0a Qz2e5e Qz13d6 Qz1b19 Qz1bf Qz2e3 Qz113c Qz22 Qzd57 Qz2ecf Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz2e71 Qz3260 Qz33da Qz33db Qz33ca Qz2ea6 Qz2ea3 Qz30ef Qz30f1 Qz3115 Qz313b Qz1b90 Qzf0b Qz5 Qz67b Qz1181 Qz1d Qz162.
Import Qz33de.
Import Qz437.
Import Qz33dc Qz210f.
Import Qz1f23 Qz2e6f Qz216a Qzef9.
Import Qz33ed Qz30d3 Qz1830.
Import Qz12f9.
Import Qz45b Qz2292 Qz1f25.
Import Qz33f0 Qz33f1 Qz33f9 Qz333a Qz30fd Qz2e8f Qz18a4 Qzd6b Qz18f8 Qzd68 Qz2640 Qzd6c.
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
Import Qzd6b Qz1ace Qz21c2 Qz1ef2 Qz21e4 Qz21b1 Qz20fd Qz248f Qz242d Qz1a59 Qz2640 Qz2161 Qz1d6e Qz1cc2 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2e5e Qz2e62 Qz13d6 Qz1b19 Qz436 Qz1f52 Qz1bf Qze5 Qzd8a Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1bed Qz1f28 Qzf1e Qz17 Qz946 Qz2ff Qz2ea9 Qz60f Qz31f Qz7e Qz115a Qz50 Qz51 Qz2eb5 Qz2e71 Qz31ae Qz3060 Qz2eb0 Qz2eb2 Qz2ea0 Qz30ef Qz30f1 Qz3115 Qz31a8 Qz313b Qz31b6 Qz31b7 Qz31bd Qz31ab Qz31bf Qz2ec3 Qz1b90 Qz1a3 Qzd6c Qzf0b Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz6b0 Qz189c.
Import Qz313d Qz31c0.
Import Qz33fa Qz33f8 Qz33e1 Qz33fc Qz33fd Qz33fe Qz3260 Qz67b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Theorem registered_creation_dispatch op input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
placed_frame_buffer s ev ->readable_target bs tx msg fence first s ev ->(op=240 \/op=245) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
creation_journal_names s log ->handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=function_body(opcode_decl op) in forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\driver_stack_placed z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal (Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia) Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(cut_dispatch_arenas start s lower M (Qz437.declaration_base _ _ _ D) U Pair Site ltac:(lia))as Arena.

set(d:=(op=?245)%N).
assert(Which:op=(if d then 245 else 240))by(unfold d;destruct Kind as[->| ->];reflexivity).
assert(Decl:opcode=creation_handler d)by(unfold opcode;rewrite Which;destruct d;reflexivity).
rewrite Decl in At,Body.
destruct(registered_creation_entry input ctxt s0 k lower s t h z d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first
D U Pair Site Run Time (proj1 X) Fr Gap Buf Arena (proj1 Handles) Target (proj1(proj1 Gs)) (proj2 Gs) Rows Child (proj1 Journal)
At E Body Flow)as(Ctx & Sender & _).
destruct(covered_creation_handler tag O ws kb root stack tail l input ctxt s0 k lower s t h z ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet stop owns sel
D Work (proj1 Work) Before After Pin Buffer Journal U Pair Site At Run Time E Nest X Arena Buf
(conj Floor(conj Order Handles)) Target C Ctx Body Flow Sender Under Nib Sp Pl Bounds Room Sub Incl
(conj Gh(covered_same _ _ _ _ s h E Rs)))as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End Qz33ff.
