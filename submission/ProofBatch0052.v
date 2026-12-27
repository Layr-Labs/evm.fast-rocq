From Candidate Require Import ProofBatch0051 ProofBatch0034 ProofBatch0013 ProofBatch0044 ProofBatch0004 ProofBatch0046 ProofBatch0038 ProofBatch0033 ProofBatch0039 ProofBatch0014 ProofBatch0000 ProofBatch0022 ProofBatch0043 ProofBatch0018 ProofBatch0005 ProofBatch0023 ProofBatch0012 ProofBatch0001 ProofBatch0006 ProofBatch0015 ProofBatch0009 ProofBatch0037 ProofBatch0011 ProofBatch0003 ProofBatch0026 ProofBatch0016 ProofBatch0040 ProofBatch0045 ProofBatch0050 ProofBatch0035 ProofBatch0007 ProofBatch0024 ProofBatch0036 ProofBatch0030 ProofBatch0028 ProofBatch0029 ProofBatch0019 ProofBatch0025 ProofBatch0031 ProofBatch0047 ProofBatch0049 ProofBatch0042 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0032 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.

Module Qatd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaNQ QaN Qad.

Open Scope N_scope.

Definition protected_witness_forest {F}(s:state 64 F)(ws hp:word 64)lo hi:Prop:=
forall t:state 64 F,allocated_through(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
published_witness_forest t ws lo hi.




Lemma protected_witness_forest_frame {F}(s t:state 64 F)(ws hp:word 64)lo hi:
protected_witness_forest s ws hp lo hi ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
protected_witness_forest t ws hp lo hi.
Proof.
intros Forest Key Keep u Alloc UKey UKeep.
apply(Forest u Alloc (eq_trans UKey Key)).
intros a Lo Hi;rewrite UKeep,Keep by assumption;reflexivity.
Qed.
End Qatd.

Module QamJ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qatd QaNQ QbFL QarZ Qln Qawe QaN Qad QZ.

Open Scope N_scope.

Definition block_witness_forest {F}(s:state 64 F) ws bs lo hi:Prop:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
allocated_through(w2n bs)(globals s) /\
protected_witness_forest s ws bs lo hi /\hi<=w2n ws.

Theorem protect_block_witness_forest {F}(s:state 64 F) ws bs bound kinds live child lo hi:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
allocated_through(w2n bs)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
memory s(ws+n2w 24)%w=panSem.Word child ->
N.max(w2n ws+40)(w2n bound)<=w2n bs ->
witness_forest s bound lo hi kinds live ->
witness_range_separated 0 (w2n ws+40)kinds live ->
live_child live child ->hi<=w2n ws ->
block_witness_forest s ws bs lo hi.
Proof.
intros Bs Backed Ws Cell Extent Forest Sep Live InputEnd.
split;[exact Bs|split;[exact Backed|split;[|exact InputEnd]]].
intros t (hp & Hp & Grow & Limit) Key Keep.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
- split;[exists hp;split;[exact Hp|lia]|split;[|exact(conj Sep Live)]].
apply(preserve_witness_forest_in_region s t bound (w2n ws+40) lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.

Lemma block_witness_forest_at_state {F}(s:state 64 F) ws bs lo hi:
block_witness_forest s ws bs lo hi ->published_witness_forest s ws lo hi.
Proof. intros(_ & Alloc & Forest & _);exact(Forest s Alloc eq_refl(fun _ _ _=>eq_refl)). Qed.

Theorem block_witness_forest_frame {F}(s t:state 64 F) ws bs hp lo hi:
block_witness_forest s ws bs lo hi ->heap_ptr_at s hp ->
allocated_through(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
block_witness_forest t ws bs lo hi.
Proof.
intros(Bs & (base & Base & Older & _) & Forest & InputEnd) Ptr (next & Next & Grow & Limit) Key Ws Keep.
unfold heap_ptr_at in Ptr;rewrite Ptr in Base;injection Base as <-.
split;[now rewrite Key|split].
- exists next;split;[exact Next|lia].
- split;[|exact InputEnd].
apply(protected_witness_forest_frame s t ws bs lo hi Forest Ws).
intros a Low High;apply Keep;lia.
Qed.
End QamJ.

Module QbOY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaFq Qdn QjB QaN QbU QAw Qbn QU QaA QaI QiS QdF Qah QQ QN QT Qad QJ.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma allocated_block_frontier {F}(s t:state 64 F) low ret:
mapped s ->allocated_through low(globals s) ->
evaluate(block_creation,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs /\
allocated_through(w2n bs)(globals t).
Proof.
intros M (bs & Heap & Low & Ceiling) Run.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields
s t ret eq_refl Run)as(mid & Alloc & Fields).
destruct(allocate_global_layout s mid (strlit "bs")80 bs (proj1 M)Heap Ceiling eq_refl Alloc)
as(_ & _ & _ & Globals).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Map.
exists bs;split;[|split;[exact Low|]].
2:exact(table_run_floor s t block_creation _ _ ltac:(vm_compute;reflexivity) M
(ex_intro _ bs(conj Heap(conj(N.le_refl _)Ceiling))) Run (or_intror(ex_intro _ ret eq_refl))).
rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,mid)(proj1 Map)
ltac:(vm_compute;reflexivity) _ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem world_fields_back_allocation_before_block {F}(s t:state 64 F) low ret:
mapped s ->allocated_through low(globals s) ->
evaluate(world_state_fields,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs /\
allocated_through(w2n bs)(globals t).
Proof.
intros M Floor Run.
rewrite witness_cache_initializer_shape in Run.
destruct(returning_sequence (Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
witness_cache_initializer s t ret eq_refl Run)as(cache & Install & Cache).
destruct(store_keeps_bindings _ _ _ _ Install)as(_ & RootGlobals).
pose proof(mapped_preserved _ _ _ _ Install M)as MapCache.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ cache)Cache)
as(args & body & ls & shape & val & z & last & _ & Lookup & _ & Call & Scalar & _ & Tail & ->).
destruct(shaped_one val Scalar)as(tab & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 MapCache),Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
set(continued:=set_var (strlit "t")(ValWord tab)(set_locals(locals cache)z))in Tail.
assert(Alloc:allocated_through low(globals continued)).
{ exact(table_run_floor callee z (function_body guestFn_htab_new) _ low
eq_refl MapCache ltac:(change(allocated_through low(globals cache));now rewrite RootGlobals)
Call (or_intror(ex_intro _ _ eq_refl))). }
destruct(returning_sequence install_witness_cache block_creation continued last ret eq_refl Tail)
as(block & Store & RunBlock).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & CacheGlobals).
assert(Mb:mapped block)by exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Call MapCache)).
exact(allocated_block_frontier block last low ret Mb ltac:(rewrite CacheGlobals;exact Alloc) RunBlock).
Qed.
End QbOY.

Module QbUI.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbKk Qlf QbBI QbKj QaFq Qbdf Qa9Z QaN QaFt Qax Qae Qad QT QU QQ Qs4 Qln QarZ Qawe Qah QamJ QbOY QZ.

Open Scope N_scope.

Theorem state_init_places_witness_forest_before_block {F}(s t:state 64 F)
(ws fp sp db hash descriptors:word 64)n lo hi ret:
mapped s ->arena_pointers s ws fp sp ->ordered_arenas ws fp sp ->
owned_witness_database s db descriptors n lo hi ->
w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->
has_word s(strlit "nodedb")db ->has_word s(strlit "state_root")hash ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,block_witness_forest t ws bs lo hi /\memory t ws=panSem.Word db.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(state_init_witness_entry s t ws db hash descriptors n lo hi ret
M (proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)
as(en & decoded & value & post & closed & _ & DB & H & Owned & Decode & Map & Frame &
Room & Ws & DbCell & LocalRoot & MapPost & Mem & G & Finish & FinalMem & FinalG).
set(base:=heap_next ws(n2w 40))in *.
destruct(Frame fp sp Arena Order)as(Old & Ord).
destruct(decoded_witness_root_returns_forest en decoded base fp sp db hash descriptors n lo hi value
Map Old Ord Owned ltac:(lia) ltac:(lia) DB H Decode)
as(bound & kinds & live & root & -> & Alloc & Forest & Sep & In).
assert(W:allocated_through(w2n ws+40)(globals post)).
{ rewrite G.
destruct(public_decoder_heap_floor en decoded base fp sp _ Map Old Ord Decode)as(top & Ptr & Grow & Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:allocated_through(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:has_word post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed & Check).
rewrite(run_keeps_key _ _ Closed (function_body guestFn_decode_witness_to_mpt,en)
(proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:witness_forest post bound lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct(world_fields_install_witness_forest post closed bound ws root (w2n base) lo hi kinds live ret
MapPost A W Where Post Room Graph Sep Finish)as(Stored & FinalForest & Keeps).
assert(Floor:allocated_through(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h & Heap & WH & Limit);destruct A as(h' & OldHeap & Bound & _).
rewrite Heap in OldHeap;injection OldHeap as <-.
exists h;split;[exact Heap|lia]. }
destruct(world_fields_back_allocation_before_block post closed _ ret MapPost Floor Finish)
as(bs & Bs & Older & Backed).
assert(DbCellFinal:memory t ws=panSem.Word db).
{ assert(Apart:forall off,0<off<40 ->ws<>(ws+n2w off)%w).
{ intros off SeparatedRanges E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by(pose proof(w2n_lt base);lia);lia. }
assert(BackedWs:allocated_through(w2n ws+8)(globals post)).
{ destruct W as(front & HeapFront & Fit & CapTop);exists front;split;[exact HeapFront|lia]. }
assert(NonNull:ws<>(n2w 0+n2w 24)%w).
{ intro E;apply(f_equal w2n)in E;change(w2n ws=24)in E.
pose proof(proj1 Order)as Base;change(2701131776<=w2n ws)in Base;lia. }
rewrite FinalMem,(Keeps ws BackedWs (Apart 24 ltac:(lia))(Apart 32 ltac:(lia))),Mem.
rewrite(public_decoder_old_heap en decoded base fp sp(ValWord root)ws Map Old Ord Decode
ltac:(lia) NonNull);exact DbCell. }
exists bs;split;[|exact DbCellFinal].
apply(protect_block_witness_forest t ws bs bound kinds live root lo hi).
- rewrite FinalG;exact Bs.
- rewrite FinalG;exact Backed.
- rewrite FinalG.
rewrite(run_keeps_key (strlit "ws") _ world_state_unchanged_by_tables
(world_state_fields,post)(proj1 MapPost)ltac:(vm_compute;reflexivity) _ _ Finish);exact Where.
- rewrite FinalMem;exact Stored.
- exact Older.
- unfold witness_forest;rewrite FinalMem;exact FinalForest.
- intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
- exact In.
- exact Cap.
Qed.
End QbUI.

Module Qcuw.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbKk QaFt QaSz QeG Qab Qad Qae QQ QN QT QU Qba QaZ QZ Qcy QaI QbQ Qat Qag Qci QJ Qau Qa1 QbUG QJI Qo7 Qcz Qaa QbUI QaN Qax Qln QarZ Qs4 Qawe QamJ.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition witness_root_body:=function_body guestFn_decode_witness_to_mpt.

Theorem returning_setup_witness_decoder {F}(s t:state 64 F)
(hp db descriptors:word 64)n lo hi:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->hi<=w2n hp ->
w2n descriptors+16*n<=w2n hp ->has_word s(strlit "nodedb")db ->
owned_witness_database s db descriptors n lo hi ->
evaluate(discard "state_init"state_setup_args,s)=(None,t) ->
exists en last hash root,
reached(discard "state_init"state_setup_args)s witness_root_body en /\
code en=guest_table /\has_word en(strlit "db")db /\has_word en(strlit "root_hash")hash /\
owned_witness_database en db descriptors n lo hi /\
evaluate(witness_root_body,en)=(Some(panSem.Return root),last) /\
exists bs,block_witness_forest t hp bs lo hi /\memory t hp=panSem.Word db.
Proof.
intros M (base & fp & sp & Arena & Ord) Hp Top Hi Descs Db Owner Run.
assert(base=hp) by (pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
pose proof Args as ActualArgs.
cbn [state_setup_args extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn [option.OPTION_BIND]in Args.
destruct(eval s(header_load(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ H)as(hash & ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as <-.
pose proof Look as EntryLook.
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(state_init_witness_entry entry u hp db hash descriptors n lo hi val
M Hp Top Descs eq_refl eq_refl Owner Call)as(en & last & root & post & closed & At & D & Hash & Owned & Decode & _).
assert(First:reached(discard "state_init"state_setup_args)s (function_body guestFn_state_init)entry).
{ eapply reached_child;[apply reached_root|eapply called_run].
exists[ValWord db;ValWord hash;c];split.
- exact ActualArgs.
- split;[exact EntryLook|exact(returned_discard_has_clock _ _ _ _ Run)]. }
assert(Visit:reached(discard "state_init"state_setup_args)s witness_root_body en)
by(exact(reached_trans _ _ _ _ _ _ First At)).
exists en,last,hash,root.
split;[exact Visit|split;[exact(proj1(path_mapped _ _ _ _ M Visit))|]].
split;[exact D|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]].
destruct(state_init_places_witness_forest_before_block entry u hp fp sp db hash descriptors n lo hi val
M Arena Ord Owner Descs Hi eq_refl eq_refl Call)as(bs & Forest & Pointer).
exists bs;exact(conj Forest Pointer).
Qed.
End Qcuw.

Module Qbhc.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QaFt Qa90 QaN Qad.

Open Scope N_scope.

Definition protected_registered_database {F}(s:state 64 F)
(floor db arr:word 64)(low count lo hi:N):Prop:=
forall t:state 64 F,
allocated_through(w2n floor)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
owned_witness_database t db arr count lo hi.

Theorem protect_registered_database {F}(s:state 64 F) floor db arr low count lo hi:
heap_ptr_at s floor ->low<=w2n db ->
(0<count ->low<=w2n arr) ->w2n arr+16*count<=w2n floor ->
owned_witness_database s db arr count lo hi ->
protected_registered_database s floor db arr low count lo hi.
Proof.
intros Heap TableBase RowsBase RowsEnd Owner t Allocated Dom Endian Keep.
pose proof(owned_witness_database_lookup s db arr count lo hi Owner)as(_ & Rows).
refine(owned_witness_database_keeps s t db arr count lo hi floor Owner Heap Allocated Dom Endian _ _).
- intros a Above Below;apply Keep;lia.
- destruct(N.eq_dec count 0)as[->|Positive];[intros i Below;lia|].
apply(descriptor_rows_stay s t arr floor count lo hi RowsEnd Rows).
specialize(RowsBase ltac:(lia));intros a Above Below;apply Keep;lia.
Qed.

Theorem protected_registered_database_frame {F}(s t:state 64 F) floor db arr low count lo hi:
protected_registered_database s floor db arr low count lo hi ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
protected_registered_database t floor db arr low count lo hi.
Proof.
intros Registry Dom Byte Keep u Alloc EqDom EqByte Words.
refine(Registry u Alloc (eq_trans EqDom Dom)(eq_trans EqByte Byte) _).
intros a Low High;rewrite Words,Keep by assumption;reflexivity.
Qed.
End Qbhc.

Module QcLH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qlf Qwq QaFt Qbhc Qax Qae QaN Qad QQ QN QT Qau Qao Qa1 QeG.

Open Scope N_scope.

Lemma state_init_keeps_earlier_words {F}(s t:state 64 F) hp ret:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp)(globals t) /\memaddrs t=memaddrs s /\be t=be s /\
forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Arena Heap Limit Run.
assert(Allocated:allocated_through(w2n hp)(globals s)).
{ exists hp;split;[exact Heap|lia]. }
destruct(state_init_allocation_floor s t (w2n hp) ret Map Arena Allocated Run)as(_ & Backed).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Keep:forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;refine(state_init_preserves_input s t a ret Map Arena Low _ Run).
exists hp;split;[exact Heap|lia]. }
exact(conj Backed(conj Domain(conj Byte Keep))).
Qed.




Local Opaque evaluate guest_table.

Theorem returned_state_setup_protects_registered_database {F}(s t:state 64 F)
hp db arr low n lo hi:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
sourceBase<=low ->low<=w2n db ->(0<n ->low<=w2n arr) ->w2n arr+16*n<=w2n hp ->
owned_witness_database s db arr n lo hi ->
evaluate(discard "state_init"state_setup_args,s)=(None,t) ->
owned_witness_database t db arr n lo hi /\protected_registered_database t hp db arr low n lo hi.
Proof.
intros Map Arena Heap Limit Base DbLow RowsLow RowsEnd Owner Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & u & Args & Lookup & Call & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock s))in Call.
destruct(state_init_keeps_earlier_words entry u hp ret Map Arena Heap Limit Call)
as(Backed & Domain & Byte & Keep).
pose proof(protect_registered_database s hp db arr low n lo hi Heap DbLow RowsLow RowsEnd Owner)as Registry.
assert(Scoped:forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)
by(intros a Above Below;apply Keep;lia).
change(owned_witness_database u db arr n lo hi /\protected_registered_database u hp db arr low n lo hi).
exact(conj(Registry u Backed Domain Byte Scoped)
(protected_registered_database_frame s u hp db arr low n lo hi Registry Domain Byte Scoped)).
Qed.
End QcLH.

Module Qb0T.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcus QaFt Qcut Qcuw QcLH Qbhc Qfl Qbha QbKh Qbr QeG Qa2M QbKc Qa2L QaSz QaN Qad Qax Qae QQ QN QT QU Qba QaZ QZ Qcy QY Qci QbQ Qo7 QJ Qa1 QarZ Qln Qawe QamJ.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma witness_workspace_frontier {F}(s:state 64 F) low st pad out:
database_workspace s low st pad out ->
exists hp,heap_ptr_at s hp /\sourceBase<=w2n hp<=w2n heap_limit /\low<=w2n hp /\w2n hp mod 8=0.
Proof.
intros((hp & fp & sp & (Hp & _) & Base & _ & _ & _ & _ & Al & _) & (q & Q & Floor & Top) & _).
rewrite Hp in Q;injection Q as <-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj (conj Base Top)(conj Floor Al))).
Qed.

Theorem setup_decodes_registered_witness {F}(s u:state 64 F)
(si descriptors st pad out:word 64)n m lo hi high p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 40=panSem.Word descriptors ->gas_cell s si 48=panSem.Word(n2w n) ->
gas_cell s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->
bounded_witness_rows s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high ->
(0<n ->w2n si+96<=w2n descriptors) ->
aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists tab z finish en last hash root,
evaluate(discard "state_init"state_setup_args,z)=(None,finish) /\
reached after_state_setup finish p u /\code finish=guest_table /\
reached(discard "state_init"state_setup_args)z(function_body guestFn_decode_witness_to_mpt)en /\
code en=guest_table /\has_word en(strlit "db")tab /\has_word en(strlit "root_hash")hash /\
owned_witness_database en tab descriptors n lo hi /\
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\
exists ws bs,block_witness_forest finish ws bs lo hi /\memory finish ws=panSem.Word tab /\
owned_witness_database finish tab descriptors n lo hi /\ w2n descriptors+16*n<=w2n ws /\
sourceBase<=w2n tab /\(0<n ->sourceBase<=w2n descriptors) /\
protected_registered_database finish ws tab descriptors (w2n si)n lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab & Tab & TabRange & High & Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG & PadG & OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u (strlit "nodedb")40 _ p (proj1 M)Marker At)
as(pc & ls & rt & val & t & Entry & Run & R1).
destruct(returned_registered_database_call s t si descriptors tab st pad out 40 n lo hi pc ls rt val
M Si Ptr N SmallN ltac:(lia) Rows Tab TabRange Al StG PadG OutG As Ap
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia) Entry Run)as(-> & Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v) in * end.
destruct(database_record_frame s t si 40 n (w2n si) high st pad out(strlit "nodedb")
pc ls rt (ValWord tab) M W Si N SmallN As Ap St Pad Out Entry Run)
as(Mb & Wb & Frame & Locals).
assert(Sib:has_word b(strlit "si")si)by(unfold has_word;rewrite Locals by discriminate;exact Si).
assert(Count:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Frame;[exact Code| |];rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase & Base & CodeRange & CodeHigh & CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB & PadB & OutB).
destruct(setup_database_binding b u (strlit "codedb")56 _ p (proj1 Mb)Marker R1)
as(pc2 & ls2 & rt2 & codevalue & t2 & Entry2 & Run2 & R2).
pose proof(code_database_retains_witness_owner b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2
codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap
ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v) in * end.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Run2 Mb).
pose proof(database_workspace_return b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")
Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp & Hp & HpRange & HpHigh & _).
assert(DbZ:has_word z(strlit "nodedb")tab).
{ apply bind_other;[discriminate|].
unfold has_word;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply bind_same. }
rewrite state_setup_shape in R2.
destruct(setup_suffix (discard "state_init"state_setup_args) after_state_setup z p u
eq_refl (proj1 Mz) eq_refl R2 Marker)as(finish & Init & Rest).
destruct(returning_setup_witness_decoder z finish hp tab descriptors n lo hi Mz (proj1 Wz) Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en & last & hash & root & Visit & C & Db & Hash & Owned & Decode & bs & Forest & Pointer).
exists tab,z,finish,en,last,hash,root.
split;[exact Init|split;[exact Rest|split]].
- exact(proj1(mapped_preserved _ _ _ _ Init Mz)).
- split;[exact Visit|split;[exact C|split;[exact Db|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]]]].
assert(DbLow:sourceBase<=w2n tab)by exact(proj1 TabRange).
assert(RowsLow:0<n ->sourceBase<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
assert(RowsFit:w2n descriptors+16*n<=w2n hp)by lia.
assert(SiTab:w2n si<=w2n tab)by lia.
assert(SiRows:0<n ->w2n si<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
destruct(returned_state_setup_protects_registered_database z finish hp tab descriptors(w2n si)n lo hi
Mz (proj1 Wz) Hp (proj2 HpRange) InputBase SiTab SiRows RowsFit Owner2 Init)as(Registry & Protect).
exists hp,bs;exact(conj Forest(conj Pointer(conj Registry(conj RowsFit(conj DbLow(conj RowsLow Protect)))))).
Qed.
End Qb0T.

Module QaUr.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qa30 Qa1q QaNK QaSv Qa31 QaK5.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahw Qafz QlN Qabm Qaf9 QAw Qo7.
Import QaEf QaiS QahO QahN QafM Qahv Qlm Qly Qm3 Qnt.
Import Qbdj Qamv Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc QasE Qata Qah QaW QaZ.
Import Qbfc Qbfd Qatn QBt QaK5 Qato Qaqu QauM QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg6 Qand QanC QamX.
Import Qbg7 QbU Qap Qax.
Import Qbjf QhY Qah QaA.
Import Qbg8 QaY1 QaWk Qbg9 Qbr QcJ QaKo.
Import QbFJ Qbox Qbl6 Qbrn Qbha Qboy QeG Qbb Qa2M QbBF Qb0T QaFt Qbhc QarZ Qln Qawe QamJ.
Theorem initialized_setup_descriptors_with_registry input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists si pl fin key,has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_through(w2n fin)(globals u) /\decoded_tx_descriptors u pl fin /\
(exists lo ws bs,sourceBase<=lo /\block_witness_forest u ws bs lo(w2n si) /\
exists tab arr count,memory u ws=panSem.Word tab /\owned_witness_database u tab arr count lo(w2n si) /\
w2n arr+16*count<=w2n ws /\sourceBase<=w2n tab /\(0<count ->sourceBase<=w2n arr) /\
protected_registered_database u ws tab arr (w2n si)count lo(w2n si) /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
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
exists si,pl,fin,key;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(transport_decoded_descriptors b u pl fin fin Desc (N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros hash_ptr Binding.
change(FLOOKUP(globals(startup_mpt_state(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord hash_ptr))in Binding.
rewrite OutStart in Binding;injection Binding as <-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.

Theorem initialized_setup_descriptors_with_witness input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists si pl fin key,has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_through(w2n fin)(globals u) /\decoded_tx_descriptors u pl fin /\
(exists lo ws bs,sourceBase<=lo /\block_witness_forest u ws bs lo(w2n si)).
Proof.
intros D start At.
destruct(initialized_setup_descriptors_with_registry input ctxt s0 k u D At)
as(si & pl & fin & key & Si & Pl & Obj & Span & Key & Front & Room & Alloc & Desc & lo & ws & bs & Base & Forest & Registry).
exists si,pl,fin,key;repeat first[assumption|split].
exists lo,ws,bs;exact(conj Base Forest).
Qed.

Import Qd5.
Definition initialized_descriptor_geometry {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\raw_descriptor_values s arr hp n.

Theorem initialized_setup_descriptors input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists si pl fin key,has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_through(w2n fin)(globals u) /\initialized_descriptor_geometry u pl fin.
Proof.
intros D start At.
destruct(initialized_setup_descriptors_with_witness input ctxt s0 k u D At)
as(si & pl & fin & key & Si & Pl & Obj & Span & Key & Front & Room & Alloc & Desc & _).
destruct Desc as(Size & arr & n & Pa & Nu & N & Order & Fit & [Raw Bounds]).
exists si,pl,fin,key;repeat first[assumption|split];exists arr,n;repeat first[assumption|split].
Qed.
End QaUr.

Module QaRw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q6r QQM Qhf QgY.
Import Q4C Q7O Q9q.
Import QaiC.
Import Q9c Qadm.
Import Q79.
Import QaiR.
Import Q9e Q9d.
Import Qaaf.
Import Qabo Q3c.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb Qafz QlN Qabm Q45.
Import QanB Qabp Qaf9 QAw.
Import Qahw QahO QahN QafM.
Import QaiS Qahv Qlm Qly Qm3 Qnt.
Import QapC Qajr QajQ Qaif Qahc Qak Qav QNZ Qxl QMu Qbc.
Import Qamv Qand Qex QamX QanC Qjr Qcl QgV Qgh Qcx Qjl Qjs QbR.
Import Qata Qad1 Qaj7.
Import QaAF QgZ Qce QcU QauM.
Import Qatn.
Import QaBz Qalv.
Import QaDE QaAE QasE.
Import Qlx QaxL QayC Qayb.
Import QaG7 Qaqa QarB QaA7 QaEW.
Import Qaw2 QaG8.
Import QaIs.
Import QaI6.
Import Qazd Qgu Qjh.
Import Qaze QaB2 Qyi Qd0.
Import QaMl QaMm QayD Qaqu.
Import QaM1.
Import QaNL QQM.
Import QawA Q3c QaMj QaMk.

Import QaPz Qg7 Qau.
Import QaEd QaC9.
Import QiY QaC QaLN.
Import QaBA QaSu.
Import QaTs.
Import QaUk.
Import QaI7 QaVg QaM0.
Import QaVh QaOH.
Import QaXz.
Import QaYT Qaqu QaYU.
Import Qa0e.
Import Qa1r Qa1s.
Import Qa2H.
Import Qa2I QayD.
Import Qa3W.
Import Qaw2.
Import Qa7Z Qa70.
Import Qa9W.
Import Qa9V Qaze QcG QaF QaO.
Import Q5J Qazd.
Import QeV Qci QY QbQ Qa5p QeR.
Definition nonempty_tx_guard:exp 64:=Cmp Less (Var Local(strlit "i"))(Var Local(strlit "ntx")).
Definition reject_empty_tx:prog 64:=If(Cmp Equal (panLang.Load One tx_len_addr)(panLang.Const(n2w 0)))
(Raise(strlit "BlockErr")(panLang.Const(n2w 4)))panLang.Skip.
Definition nonempty_tx_step:prog 64:=Seq reject_empty_tx (Assign Local(strlit "i")(Op Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition nonempty_tx_scan:prog 64:=While nonempty_tx_guard nonempty_tx_step.
Definition positive_tx_lengths {F}(s:state 64 F)arr n:=
forall j,j<n ->exists w,memory s(tx_length_cell arr j)=Word w /\ w<>n2w 0.
Lemma nonempty_tx_guard_value {F}(s:state 64 F)i n:i<=n ->n<9223372036854775808 ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "ntx")(n2w n) ->
eval s nonempty_tx_guard=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I K;cbn [nonempty_tx_guard eval];rewrite I,K;cbn [word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia || reflexivity.
Qed.
Lemma nonempty_tx_row {F}(s t:state 64 F)arr i:
has_word s(strlit "txs")arr ->has_word s(strlit "i")(n2w i) ->evaluate(nonempty_tx_step,s)=(None,t) ->
exists w,memory s(tx_length_cell arr i)=Word w /\w<>n2w 0 /\t=set_var(strlit "i")(ValWord(n2w(i+1)))s.
Proof.
intros A I E;destruct(seq_done _ _ _ _ E)as(u & Check & Inc).
unfold reject_empty_tx in Check;rewrite evaluate_eqn in Check;cbn [evaluate_body] in Check.
assert(U:forall e:exp 64,eval s(Cmp Equal e (panLang.Const(n2w 0)))=
match eval s e with Some(Val(Word w))=>Some(ValWord(if bool_decide(w=n2w 0)then n2w 1 else n2w 0))|_=>None end).
{ intro e;cbn [eval];destruct(eval s e)as[[[w]| |]|];reflexivity. }
rewrite U in Check.
destruct(eval s(panLang.Load One tx_len_addr))as[v|]eqn:R;[|discriminate Check].
destruct(scalar_load_word _ _ _ R)as(w & ->);cbn [ValWord word_cmp]in Check.
destruct(bool_decide(w=n2w 0))eqn:Z.
- change(evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 4)),s)=(None,u))in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval]in Check;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));repeat match type of Check with context[if ?b then _ else _]=>destruct b eqn:? end;discriminate Check.
- change(evaluate(panLang.Skip,s)=(None,u))in Check;rewrite evaluate_eqn in Check;injection Check as <-.
exists w;split;[exact(read_cell_word _ _ _ _ (tx_len_address s arr i A I) R)|split;[intro Eq;subst w;discriminate Z|]].
destruct(assignment_state _ _ _ _ Inc)as(val & Read & ->);cbn [eval extra.OPT_MMAP]in Read;rewrite I in Read;injection Read as <-;rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Theorem normal_nonempty_tx_scan {F}(s t:state 64 F)arr n:
n<9223372036854775808 ->has_word s(strlit "txs")arr ->has_word s(strlit "ntx")(n2w n) ->has_word s(strlit "i")(n2w 0) ->
evaluate(nonempty_tx_scan,s)=(None,t) ->positive_tx_lengths t arr n /\memory t=memory s.
Proof.
intros Cap;assert(All:forall fuel st i,clock st=fuel ->i<=n ->has_word st(strlit "txs")arr ->has_word st(strlit "ntx")(n2w n) ->has_word st(strlit "i")(n2w i) ->
positive_tx_lengths st arr i ->evaluate(nonempty_tx_scan,st)=(None,t) ->positive_tx_lengths t arr n /\memory t=memory st).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i <- Le A K I Prior E.
unfold nonempty_tx_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(nonempty_tx_guard_value st i n Le Cap I K)in E.
destruct(N.ltb_spec i n)as[Less|Done].
- cbn [ValWord bool_decide]in E;destruct(clock st=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(nonempty_tx_step,dec_clock st))as[[o|]u]eqn:Row;[pose proof(byte_flow_sound nonempty_tx_step eq_refl _ _ _ Row)as Fw;destruct o;try contradiction;discriminate E|].
destruct(nonempty_tx_row (dec_clock st)u arr i A I Row)as(w & Cell & Nz & ->).
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock st))in *.
apply(IH (clock next) ltac:(change(clock st-1<clock st);lia) next (i+1) eq_refl ltac:(lia)).
+ unfold has_word,next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
+ unfold has_word,next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
+ reflexivity.
+ intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists w;auto|exact(Prior j ltac:(lia))].
+ exact E.
- assert(i=n)by lia;subst i;injection E as <-;auto. }
intros A K I E;exact(All(clock s)s 0 eq_refl (N.le_0_l _) A K I ltac:(intros j J;lia) E).
Qed.
End QaRw.

Module QbuJ.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import Qcuj Qcuk QaYV QaXy Qa3X QbUs QeV Qad QaN QblJ.
Import QaRw QfA Qd5.
Theorem validate_scanned_descriptors {F}(before after:state 64 F)arr h next n:
raw_descriptor_values before arr h n ->positive_tx_lengths after arr n ->
w2n h<=w2n next ->w2n arr+16*n<=w2n next ->
(forall j,j<n ->memory after(arr+n2w(16*j))%w=memory before(arr+n2w(16*j))%w /\memory after(tx_length_cell arr j)=memory before(tx_length_cell arr j)) ->
indexed_descriptor_values after arr next n.
Proof.
intros Raw Positive Grow Room Words j J;destruct(Raw j J)as(ptr & len & P & L & V);destruct(Positive j J)as(w & Cell & Nz);destruct(Words j J)as(Pj & Lj).
rewrite Lj,L in Cell;injection Cell as <-;exists ptr,len;rewrite Pj,Lj;exact(conj P(conj L(conj(indexed_values_raise h next ptr len Grow V)Nz))).
Qed.
End QbuJ.

Module Qek.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdV QaV QcC Qcb Qdi.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QeK QdA QaM QcI Qcc Qa2L Qcp Qfl Qew Qac Qag QeG Qjl Qd0 Qaf.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import QaRw QU Qme Qci QY.
Definition checked_header_scan:=Seq panLang.Skip
(Dec(strlit "txs")One(panLang.Load One(increment(strlit "pl")(n2w 32)))
(Dec(strlit "ntx")One(panLang.Load One(increment(strlit "pl")(n2w 40)))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq nonempty_tx_scan(Seq panLang.Skip header_binding))))).
Example checked_header_scan_shape:initialized_attempt_tail=checked_header_scan.
Proof. reflexivity. Qed.
Lemma system_scan_sequence {F} p q (s sys:state 64 F):
system_body_marker(Seq p q)=false ->excludes_site system_body_marker(fun _=>false)p=true ->
code s=guest_table ->reached(Seq p q)s system_body sys ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t system_body sys.
Proof.
intros Off Ex C Visit;destruct(reach_first _ _ _ _ Visit)as[(Eq & _)|(r & st & Edge & Sub)].
{ assert(Bad:system_body_marker system_body=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach system_body_marker(fun _=>false) ltac:(vm_compute;reflexivity) _ _ _ _ C Ex Sub);discriminate|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma system_scan_binding {F} k e p (s sys:state 64 F):
system_body_marker(Dec k One e p)=false ->reached(Dec k One e p)s system_body sys ->
exists v,eval s e=Some v /\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)system_body sys.
Proof.
intros Off Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(r & st & Edge & Sub)].
{ assert(Bad:system_body_marker system_body=true)by reflexivity;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem system_scan_validates_header_layout {F}(s sys:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached initialized_attempt_tail s system_body sys ->
exists h,reached initialized_attempt_tail s header_binding h /\reached header_binding h system_body sys /\positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl C Path)as(s1 & Skip & R1 & P1)end;rewrite evaluate_eqn in Skip;injection Skip as <-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P1)as(v & Read & R2 & P2)end.
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P2)as(v & ReadN & R3 & P3)end.
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P3)as(v & [= <-] & R4 & P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in * end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl C P4)as(mid & Scan & R5 & Suffix)end.
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) Suffix)as(h & Final & R6 & End)end;rewrite evaluate_eqn in Final;injection Final as <-.
exists mid;split;[rewrite checked_header_scan_shape;unfold checked_header_scan;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qek.

Module Qf8.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaUr QaY1 QbuJ Qek Qbb QaRw.
Theorem initialized_header_descriptor_binding input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr si pl arr n,reached QG.entry_call start header_binding h /\
reached header_binding h (function_body guestFn_process_unchecked_system_transaction) sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(system_scan_validates_header_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
exists h,hdr,si,pl,arr,n;split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]]]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qf8.

Module QdaL.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Theorem returning_header_tries_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists u last,reached payload_header_body en after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\sponge_block_table u hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(returning_header_transaction_table input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)as(b & end_ & wd & To & Phase & W & Low & Fit & Floor & Tab).
pose proof(reached_return_time _ _ _ _ To)as Cut;rewrite Run,Phase in Cut;cbn[snd]in Cut.
destruct(returning_withdrawals_table input ctxt s0 k b end_ hdr wd ret lower D (reached_trans _ _ _ _ _ _ Site To)Floor W Low ltac:(pose proof(w2n_lt heap_limit);lia) Tab Prior Saved Phase ltac:(lia))as(u & last & Next & End & Credit & Final).
exists u,last;split;[exact(reached_trans _ _ _ _ _ _ To Next)|auto].
Qed.
End QdaL.

Module QbOZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import Qc9.
Import Qbx2 Qtp Qs8.
Definition hash_suffix_mark(p:prog 64):=match p with
| Seq(panLang.Call(Some(None,None)) f _) _=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Example early_hash_suffix_exclusion:forallb(excluded_entry hash_suffix_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_hash_suffix {F} a b(s u:state 64 F):code s=guest_table ->hash_suffix_mark(Seq a b)=false ->excludes_site hash_suffix_mark early_calls a=true ->
reached(Seq a b)s after_request_encoding u ->exists t,evaluate(a,s)=(None,t) /\reached b t after_request_encoding u.
Proof.
intros C NotHere Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)].
{ rewrite Eq in NotHere;discriminate NotHere. }
inversion Edge;subst;[pose proof(excluded_reach _ _ early_hash_suffix_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem request_hash_sha_globals {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s after_request_encoding u ->
sha_globals u sha_state_address sha_pad_address.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(before_hash_suffix first_initializer _ entry u (proj1 M) eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(before_hash_suffix sha_start _ a u (eq_trans Ca(proj1 M)) eq_refl eq_refl T1)as(b & Sha & T2).
exact(fixed_sha_runtime entry a b M Base Mem Sha _ u T2).
Qed.
End QbOZ.

Module QbUJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qie QcH.
Import QBt Qao QaN Qjr Qcl.
Import Qc9.
Import Qbx2 Qtp Qs8.
Import QbOZ QbU Qap.
Theorem request_hash_keccak_layout {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s after_request_encoding u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(before_hash_suffix first_initializer _ entry u (proj1 M) eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(before_hash_suffix sha_start _ a u (eq_trans Ca(proj1 M)) eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(before_hash_suffix sponge_start _ b u (eq_trans Cb(proj1 M)) eq_refl eq_refl T2)as(c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End QbUJ.

Module Qb0U.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import QLW Qb0P Qbx2 QfK QfD Qc9 QaL QeY Qay QJ.
Definition header_hash_marker(p:prog 64):=match p with
|Seq(Call(Some(None,None))f(RField 0 _::_))_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Definition digest_keys:=map strlit ["rh";"bh";"h"].
Example header_hash_spine:
forallb(excluded_entry header_hash_marker header_trie_leaf)(functions guestAst)=true /\
checked_spine header_hash_marker header_trie_leaf payload_header_body=true /\
checked_spine header_hash_marker header_trie_leaf indexed_transactions=true /\
forallb(fun key=>spine_slot header_hash_marker key indexed_transactions)digest_keys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem header_hash_caller_slots {F}(pre u:state 64 F):
mapped pre ->reached indexed_transactions pre after_request_encoding u ->same_slots digest_keys pre u.
Proof.
intros M P;destruct header_hash_spine as(Closed & _ & Spine & Keys).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed indexed_transactions Spine pre u after_request_encoding (proj1 M) P eq_refl)as Path.
intros key In;apply(spine_slot_sound _ _ _ _ _ _ Path);rewrite forallb_forall in Keys;exact(Keys key In).
Qed.
End Qb0U.

Module Qch8.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import QcN QbU QadT QaL ProtectedGlobal QaW QJI Qau.
Definition header_keccak_args:list(exp 64):=[header_load(strlit "pl")64;header_load(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).
Theorem header_final_keccak_table {F}(s t:state 64 F) hdr dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\sponge_block_table t hdr.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Low Fit Table E.
destruct(returning_sequence (discard "keccak256" header_keccak_args) _ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(header_load(strlit "pl")72)=Some(ValWord n)).
{ destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(header_load(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(header_load(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(scalar_load_word s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[exact H|change(sponge_block_table u hdr);apply(sponge_block_table_frame s u hdr hdr Table(N.le_refl _))].
- exact(full_globals_sound (strlit "bs") _ (@preserves_key_sound F _ 6) (discard "keccak256" header_keccak_args) eq_refl s u None (proj1 M) Hash).
- exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a Above Before;eapply(keccak_preserves_low_cell s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n a (proj1 M) St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
End Qch8.

Module Qb8v.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import Qb0P Qch8 Qbx2 QbU QcN Qad.
Theorem header_hash_suffix {F}(s t:state 64 F) base hp n rh bh hdr ret:
mapped s ->sha_globals s sha_state_address sha_pad_address ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->sponge_block_table s hdr ->
evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\sponge_block_table t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Table E.
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak _ _ _ eq_refl E)as(u & Hash & End).
destruct(header_request_hash_call s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Table Hash)as(G & Tu).
pose proof(discard_call_locals _ _ _ _ Hash)as L.
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite L;exact B).
assert(LayoutU:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
destruct(header_final_keccak_table u t hdr bh ret (mapped_preserved _ _ _ _ Hash M) LayoutU Bu Blow Bfit Tu End)as(K & T);rewrite L in K;auto.
Qed.
End Qb8v.

Module QbO0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import QgV QdF.

Import Qfh Qlx.
Import QfD Qbi8 QaL Qfq Qfo Qc9 Qab.
Import QeY QfZ QfK.
Definition digest_key(which:bool):=if which then strlit "rh" else strlit "bh".
Definition digest_binding which (p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=digest_key which /\ f=strlit "alloc")|_=>false end.
Definition digest_body which:=match prefix_target (digest_binding which) [] byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition digest_allocation which:=DecCall(digest_key which)One(strlit "alloc")[panLang.Const(n2w 32)](digest_body which).
Example digest_steps which:prefix_target (digest_binding which) [] byte_tail=Some (digest_allocation which) /\
prefix_target at_tx_trie [digest_key which] (digest_body which)=Some indexed_transactions /\
forallb(excluded_entry (digest_binding which) writer_family)(functions guestAst)=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem header_late_digest_buffer {F} which(s t:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached payload_header_body s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\has_word pre(digest_key which)dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M H Cap Run;destruct(digest_steps which) as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ (digest_binding which) Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (digest_key which) (digest_body which) 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity.
Qed.
Theorem late_digest_at_transaction_trie {F} which(s t pre:state 64 F)hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->reached payload_header_body s indexed_transactions pre ->
exists dst,has_word pre(digest_key which)dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M Hp Cap E Site.
destruct(header_late_digest_buffer which s t hdr ret M Hp Cap E)as(p & last & dst & At & Tail & Facts).
assert(U:p=pre)by(eapply(spine_site_unique at_tx_trie header_trie_leaf (proj1 header_trie_single_site) payload_header_body s p pre indexed_transactions (proj2 header_trie_single_site)(proj1 M) eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End QbO0.

Module QdaM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO QfD Qap Qfh.
Import QfZ.
Import Qf2 QfK.
Import Qfq Qai QJI QfV QbOJ QbuE Qbx2 QbOZ QbUJ Qb0U Qb8v QbO0 QeY Qem QaY QFt QaL.
Theorem returning_header_with_request_table input ctxt s0 k en fin hdr ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre post,reached payload_header_body en indexed_transactions pre /\reached indexed_transactions pre after_header_trie post /\
((exists u,reached payload_header_body en after_request_encoding u /\sponge_block_table u hdr) \/ ((eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w 0)) /\eval post(header_load(strlit "pl")56)=Some(ValWord(n2w 0))) \/
(unpaired_releases_from QG.entry_call start lower /\saved_pair_words QG.entry_call start lower /\
(forall h,w2n hdr<=w2n h ->indexed_finish_inputs start h hdr lower))) ->sponge_block_table fin hdr).
Proof.
intros D start Site Ptr Upper Table Run Clock;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(payload_header_scratch_layout start en M (declaration_base _ _ _ D) Site)as Layout.
destruct(payload_copy_block_table en fin ret hdr _ _ Me Ptr Upper Table Layout Run)as(p & z & At & Tail & Key & Row).
pose proof(header_copy_heap_floor en p (w2n hdr) (proj1 Me) ltac:(exists hdr;split;[exact Ptr|lia]) At)as Floor.
destruct(block_table_at_indexed_transactions p z hdr ret (path_mapped _ _ _ _ Me At) Key Upper Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To.
destruct(transaction_digest_at_reached_call en fin pre hdr ret Me Ptr Upper Run To)as(dst & Dest & Low & End32).
destruct(withdrawal_digest_at_reached_transaction_trie en fin pre hdr ret Me Ptr Upper Run To)as(wd & W & WL & WF).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Pre.
pose proof(reached_return_time _ _ _ _ To)as Ct;rewrite Run,End in Ct;cbn[snd]in Ct.
destruct(header_transaction_phase input ctxt s0 k pre last hdr dst wd ret lower D Pre End Credit T Dest Low End32 W ltac:(lia))
as(post & A & B & Wpost & Fpost & Empty & Filled).
pose proof(reached_trans _ _ _ _ _ _ Pre A)as Post.
destruct(returning_withdrawals_trie input ctxt s0 k post last hdr wd ret D Post Fpost Wpost WL ltac:(pose proof(w2n_lt heap_limit);lia) B)
as(b & lastb & Hit & Phase & Fb & Transfer).
pose proof(reached_trans _ _ _ _ _ _ Post Hit)as Bs.
destruct(reached_request_hash b lastb hdr ret (path_mapped _ _ _ _ M Bs) Fb Phase)
as(base & hp & n & u & lastu & HitU & U & SmallN & Reqs & Hp & LowBase & Space & Prefix & _ & Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ A Hit)HitU)as PU.
pose proof(header_hash_caller_slots pre u (path_mapped _ _ _ _ M Pre) PU)as Slots.
destruct(late_digest_at_transaction_trie true en fin pre hdr ret Me Ptr Upper Run To)as(rh & R & RL & RF).
destruct(late_digest_at_transaction_trie false en fin pre hdr ret Me Ptr Upper Run To)as(bh & BH & BL & BF).
assert(Ru:has_word u(strlit "rh")rh)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact R).
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact BH).
exists pre,post;split;[exact To|split;[exact A|]];intro Cases.
assert(Tu:sponge_block_table u hdr).
{ destruct Cases as[(v & AtV & Tv)|Cases].
- destruct header_hash_spine as(Closed & Spine & _).
assert(Eq:v=u) by(eapply(spine_site_unique header_hash_marker header_trie_leaf Closed payload_header_body en v u after_request_encoding Spine (proj1 Me) eq_refl);[exact AtV|exact(reached_trans _ _ _ _ _ _ To PU)]).
subst v;exact Tv.
- apply Keep;destruct Cases as[(X & Y)|(Prior & Saved & Inputs)].
+ exact(proj1(Transfer(Empty X))Y).
+ pose proof(Filled Prior Saved(fun h L=>timed_fill_from_finish_inputs start h hdr lower M(declaration_base _ _ _ D) L Prior Saved(Inputs h L)))as Tp.
exact(proj2(Transfer Tp) lower ltac:(lia) Prior Saved Inputs). }
destruct(header_hash_suffix u lastu base hp n rh bh hdr ret (path_mapped _ _ _ _ M Us)
(request_hash_sha_globals start u M (declaration_base _ _ _ D) Us)(request_hash_keccak_layout start u M (declaration_base _ _ _ D) Us)
Hp (proj2 Space) Reqs Ru Bu SmallN LowBase (proj1 Space) RL ltac:(pose proof(w2n_lt heap_limit);lia) BL ltac:(pose proof(w2n_lt heap_limit);lia) Prefix Tu U)as(_ & Out).
destruct header_hash_spine as(Closed & Spine & _).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed payload_header_body Spine en u after_request_encoding (proj1 Me) (reached_trans _ _ _ _ _ _ To PU) eq_refl)as Path.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold memory_globals in Data;injection Data as Mem G.
apply(sponge_block_table_frame lastu fin hdr hdr Out(N.le_refl _));[rewrite G;reflexivity|rewrite(proj2(mapped_preserved _ _ _ _ Run Me)),(proj2(mapped_preserved _ _ _ _ U(path_mapped _ _ _ _ M Us)));reflexivity|intros;rewrite Mem;reflexivity].
Qed.
End QdaM.

Module Qgg.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QdaL QdaM Qbx2.
Theorem returning_validated_header_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
sponge_block_table fin hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(returning_header_tries_table input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)
as(b & last & To & Phase & Floor & Tb).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Bs.
destruct(reached_request_hash b last hdr ret (path_mapped _ _ _ _ M Bs) Floor Phase)
as(base & hp & count & u & lastu & Hit & U & Small & Requests & H & Low & Space & Prefix & _ & Keep).
destruct(returning_header_with_request_table input ctxt s0 k en fin hdr ret lower D Site Hp Cap Table Run Time)as(pre & post & _ & _ & Out).
apply Out;left;exists u;split;[exact(reached_trans _ _ _ _ _ _ To Hit)|exact(Keep Tb)].
Qed.
End Qgg.

Module Qcg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import QgV QdF.

Import Qfh Qc9 Qlx.
Import Qce QcK QhL Qfo.
Theorem returning_marked_heap_floor {F} p(s t:state 64 F) low ret:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->allocated_through low(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Logic.I (N.le_0_l _) Init).
Qed.
Corollary returning_payload_header_floor {F}(s t:state 64 F)low ret:code s=guest_table ->allocated_through low(globals s) ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof. intros C Floor Run;destruct payload_floor_checks as(_ & Marks & Pure & No);exact(returning_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run). Qed.
End Qcg.

Module Qgn.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Theorem initialized_validated_header_return input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr ret fin,reached QG.entry_call start header_binding h /\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin) in
reached QG.entry_call start constructor_tail out /\reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals out) /\
(forall lower,lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
sponge_block_table out hdr).
Proof.
intros D start Root;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_header_descriptor_binding input ctxt s0 k sys D Root)
as(h & hp & si & pl & arr & n & Site & Path & H & Hi & Table & Si & Obj & PlLo & PlHi & Arr & Count & Bound & Ord & Room & V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h (function_body guestFn_process_unchecked_system_transaction) sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body (set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction) sys (proj1 Mh) (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en) in *;exists h,hp,rv,last;
assert(At:reached QG.entry_call start payload_header_body entry) by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]);
assert(S:has_word entry(strlit "si")si)by reflexivity;
split;[exact Site|];split;[eapply reached_child;[exact Site|exact Edge]|];split;[exact Tail|split;[exact(returning_payload_header_floor entry last (w2n hp) rv (proj1 Mh) ltac:(exists hp;split;[exact H|lia]) E)|]];
intros lower Cut Prior Saved;pose proof(path_clock_bound _ _ _ _ Tail) as Cl;change(clock sys<=clock last) in Cl;
exact(returning_validated_header_table input ctxt s0 k entry last hp si pl arr n rv lower D At H Hi Table S Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved E ltac:(lia)) end.
Qed.
End Qgn.

Module QUc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb4 QbX Qay QaV Qck Qbm QaP Qaf QbM QfG QbB.
Definition decode_binding(p:prog 64):=match p with DecCall k _ f _ (Seq panLang.Skip(Seq(panLang.Call _ g _) _))=>bool_decide(k=strlit "tx")&&bool_decide(f=strlit "decode_transaction")&&bool_decide(g=strlit "process_transaction")|_=>false end.
Definition installed_tx_loop(p:prog 64):=match p with While _ b=>decode_binding b|_=>false end.
Example transaction_loop_origins:
sole_parent decode_binding tx_loop /\
origins_checked installed_tx_loop (immediate_mark installed_tx_loop) no_origin /\
guest_sites(immediate_mark installed_tx_loop) QG.entry_call=[Seq tx_loop tx_loop_tail;tx_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.

Inductive earlier_transactions {F}:state 64 F ->state 64 F ->nat ->Prop:=
| first_transaction s:earlier_transactions s s O
| next_transaction initial prior s j:earlier_transactions initial prior j ->
enters_loop tx_guard prior=true ->evaluate(tx_iteration,dec_clock prior)=(None,s) ->
earlier_transactions initial s (S j).

Theorem reached_loop_prefix {F}(start s:state 64 F):mapped start ->reached QG.entry_call start tx_loop s ->
exists initial j,reached QG.entry_call start (Seq tx_loop tx_loop_tail) initial /\earlier_transactions initial s j.
Proof.
intros M Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct transaction_loop_origins as(_ & (Decl & Parents) & Listed).
destruct(reached_incoming installed_tx_loop (immediate_mark installed_tx_loop) no_origin Decl Parents QG.entry_call start s tx_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Listed in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity).
subst s;exists before,O;split;[exact At|constructor].
- inversion Edge;subst.
assert(Eval:evaluate(tx_iteration,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (tx_iteration_flow _ _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Eval) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Cap.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as(initial & j & First & Prior).
exists initial,(S j);split;[exact First|eapply next_transaction;[exact Prior| |exact Eval]].
unfold enters_loop;match goal with G:eval before tx_guard=Some _ |- _=>rewrite G end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption].
Qed.
End QUc.

Module QGE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb4 QkP Qa0 Qbq.
Definition tx_dispatch_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Example iteration_dispatch_route:unique_route[binding_tail;seq_second;seq_first]tx_dispatch_mark tx_iteration tx_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem decoder_before_dispatch_path {F}(start u:state 64 F):mapped start ->reached QG.entry_call start tx_call u ->
exists iter ls rv last,reached QG.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
QJ.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
globals u=globals last /\memory u=memory last /\memaddrs u=memaddrs last /\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(recover_route _ _ _ _ start u iteration_dispatch_route (proj1 M) Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid)) by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont) by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At) as Mi.
destruct(installed_binding_edge [seq_second;seq_first] tx_dispatch_mark _ _ _ _ _ tx_call iter cont iteration_dispatch_route (proj1 Mi) Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QGE.

Module Qbrp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qaa Qe8 QnX Qiy QiC QlR Qtt QlA Qih QbP QnS Qah.
Import Qoa Qsa Qsr QiJ QaP QgZ.
Import Qaf Qbf QbM.
Import QsZ Qai Qsl QbN.
Import Qdy Qfb Qdk Qao Qkp.
Definition transaction_init_observer(p:prog 64):=match p with Seq(panLang.Call _ f []) _=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example tx_init_external:forallb(excluded_entry transaction_init_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tx_init_after_entry:forallb(excluded_entry transaction_init_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached QG.entry_call start tx_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena transaction_init_observer start u tx_body 0 tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qbrp.

Module QSw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qan QbX Qay Qb4 Qbrp Qck Qcy.
Definition process_body_mark(p:prog 64):=match p with Seq(panLang.Call _ f [])(Seq(Assign Global k _) _)=>bool_decide(f=strlit "state_fresh_tx") && bool_decide(k=strlit "bal_index")|_=>false end.
Definition process_name(f:mlstring):=bool_decide(f=strlit "process_transaction").
Definition bad_process_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>process_name f &&negb(bool_decide(p=tx_call))|_=>false end.
Example process_entry_origins:
forallb(declaration_origin process_body_mark process_name)(functions guestAst)=true /\
forallb(excluded_entry (disallowed_parent process_body_mark no_origin)(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry bad_process_call(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with |-context[?d (?left = ?right)] => let P := constr:(left = right) in destruct (d P);[reflexivity|congruence] end. Qed.
Lemma only_process_call p args:calls_here p (strlit "process_transaction") args ->
bad_process_call p=false ->p=tx_call /\args=[loc "tx";loc "i"].
Proof.
destruct p;cbn [calls_here];try contradiction;intros [-> <-] Check;
unfold bad_process_call,process_name in Check;change(bool_decide(strlit "process_transaction"=strlit "process_transaction")) with true in Check;rewrite Bool.andb_true_l in Check;
apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first [discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
Theorem reached_transaction_caller_edge {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start tx_body en ->
exists u,reached QG.entry_call start tx_call u /\child_run tx_call u tx_body en /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "index")=FLOOKUP(locals u)(strlit "i").
Proof.
intros M Site;destruct process_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming process_body_mark no_origin process_name Decl Parents QG.entry_call start en tx_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach bad_process_call (fun _=>true) Calls QG.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_process_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[exact Edge|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "tx")) as[tx|] in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "i")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Ix;reflexivity.
Qed.
End QSw.

Module QwU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qb4 Qbs Qd0 QdQ QU QbB QN QT Qae Qcy.
Open Scope N_scope.

Lemma tx_guard_value {F} (s:state 64 F) i n :
has_word s (strlit "i") i -> has_word s (strlit "ntx") n ->
eval s tx_guard=Some(ValWord(if Z.ltb (Zs i) (Zs n) then n2w 1 else n2w 0)).
Proof.
intros I Ntx;unfold tx_guard,loc;cbn [eval];rewrite I,Ntx;cbn [word_cmp ValWord];rewrite word_lt_Zs;
destruct (Z.ltb _ _);reflexivity.
Qed.
Theorem trace_count_exact {F} (s t:state 64 F) ds js i n :
block_transactions s t ds js -> has_word s (strlit "i") i -> has_word s (strlit "ntx") n ->
N.of_nat(List.length ds)=signed_index n-signed_index i.
Proof.
intro Trace;revert i;induction Trace;intros i I Ntx;
pose proof(tx_guard_value _ _ _ I Ntx) as G;
pose proof(signed_index_Z i);pose proof(signed_index_Z n).
- rewrite G in H;destruct (Z.ltb_spec (Zs i) (Zs n));[discriminate H|cbn;lia].
- unfold enters_loop in H;rewrite G in H;destruct (Z.ltb_spec (Zs i) (Zs n));[|discriminate H].
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock s) i I) as A.
pose proof(nested_stride_sound (strlit "ntx") tx_iteration 0 eq_refl (dec_clock s) n Ntx) as B.
rewrite H0 in A,B;rewrite (proj1 WORD_ADD_0) in B.
specialize(IHTrace _ A B).
assert (Cap:signed_index n<dimword 64) by (apply N.mod_lt;discriminate).
rewrite (signed_index_step i 1 (signed_index n)) in IHTrace by lia.
cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.

Definition array_bytes (n:word 64) := (n*n2w 16+n2w 16)%w.





 
End QwU.

Module QkI.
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
Import SourceSemantics.
Import QwU Qb4 Qbs Qcp QaL QJ Qa5 Qaj QaI Qae Qad QfY Qat QT QU QN Qcy Qaa QaF QaO QQ.
Open Scope N_scope.
Local Opaque guest_table evaluate.
 
Definition count_bytes:exp 64:=Op Add [Panop Mul [loc "ntx";Const(n2w 16)];Const(n2w 16)].
Definition receipt_tail:=match find_binding (strlit "rcs") block_body with
| Some(DecCall _ _ _ _ q)=>q | _=>Skip end.
Definition receipt_alloc:=DecCall(strlit "rcs") One (strlit "alloc") [count_bytes] receipt_tail.
Definition tx_store:=Store (Op Add [Var Global(strlit "bo");Const(n2w 24)]) (loc "txs").


Definition bind_key key (p:prog 64):=match p with DecCall k _ _ _ _ =>bool_decide(k=key)|_=>false end.


Definition index_site:=Dec(strlit "i") One (Const(n2w 0)) (Seq tx_loop tx_loop_tail).




Lemma count_bytes_read {F} (s:state 64 F) vs :
extra.OPT_MMAP (eval s) [count_bytes]=Some vs ->
exists n,has_word s (strlit "ntx") n /\ vs=[ValWord(array_bytes n)].
Proof.
cbn [extra.OPT_MMAP count_bytes eval loc];destruct(FLOOKUP (locals s) (strlit "ntx")) as [[[w]|fs|nm fs]|] eqn:L;try discriminate.
intros [= <-];exists w;split;[exact L|].
change ([ValWord((w*n2w 16)+(n2w 16+n2w 0))%w]=[ValWord(array_bytes w)]).
unfold array_bytes;rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.



Import QaT.
End QkI.

Module QnA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP Qaa.
Open Scope N_scope.
Definition block_tx_spine(p:prog 64):=match p with Seq loop _=>installed_tx_loop loop|_=>false end.
Example txn_zero_origin:sole_parent block_tx_spine index_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_first_ordinal {F}(start s:state 64 F):mapped start ->
reached QG.entry_call start (Seq tx_loop tx_loop_tail)s ->has_word s(strlit "i")(n2w 0).
Proof.
intros M At;destruct(recover_sole_parent _ _ _ _ _ txn_zero_origin (proj1 M) At eq_refl) as(x & _ & Edge).
unfold index_site in Edge;inversion Edge;subst.
match goal with C:eval _ (Const _) = Some _ |- _=>injection C as <- end.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma prefix_ordinal {F}(s t:state 64 F) j:earlier_transactions s t j ->
has_word s(strlit "i")(n2w 0) ->has_word t(strlit "i")(n2w(N.of_nat j)).
Proof.
intro P;induction P;intro I;[exact I|].
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock prior)(n2w(N.of_nat j)) (IHP I)) as A.
rewrite H0,word_add_n2w in A;rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat j)) with (N.of_nat j+1) by lia;exact A.
Qed.
Lemma prefix_rank {F}(s t:state 64 F) j:earlier_transactions s t j ->memaddrs s=ordinaryDomain ->
memaddrs t=ordinaryDomain /\N.of_nat j+transaction_rank t<=transaction_rank s.
Proof.
intro P;induction P;intro D;[split;[exact D|lia]|].
destruct(IHP D) as(Dp & Bound);pose proof(transaction_rank_step prior s Dp H0) as Step.
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ H0)) Dp)|rewrite Nat2N.inj_succ;lia].
Qed.
Lemma prefix_loop_path {F}(s t:state 64 F) j:earlier_transactions s t j ->reached tx_loop s tx_loop t.
Proof.
intro P;induction P as[st|initial prior finish j Past IH H H0];[apply reached_root|].
unfold enters_loop in H;destruct(eval prior tx_guard)as[[[w]| | ]|]eqn:E;try discriminate H.
apply andb_true_iff in H as(Nz & Tick);apply negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
eapply reached_child;[exact IH|eapply while_next_run;[exact E|exact W|exact Tick|exact H0|now left]].
Qed.
Theorem reached_transaction_history_path {F}(start en:state 64 F):mapped start ->reached QG.entry_call start tx_body en ->
exists initial head j ls rv last,
reached QG.entry_call start (Seq tx_loop tx_loop_tail) initial /\reached (Seq tx_loop tx_loop_tail)initial tx_body en /\earlier_transactions initial head j /\
enters_loop tx_guard head=true /\
has_word en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=transaction_capacity /\
QJ.entry_call (dec_clock head)(strlit "decode_transaction")decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M Site;destruct(reached_transaction_caller_edge start en M Site) as(u & Dispatch & CallEdge & G & Mem & Dom & Index).
destruct(decoder_before_dispatch_path start u M Dispatch) as(iter & ls & rv & last & At & DispatchPath & Call & Run & G2 & Mem2 & Dom2 & I).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl) as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop) as(initial & j & Init & Earlier).
pose proof(prefix_ordinal _ _ _ Earlier (reached_first_ordinal _ _ M Init)) as Ordinal.
destruct(prefix_rank _ _ _ Earlier (proj2(path_mapped _ _ _ _ M Init))) as(_ & Rank).
exists initial,head,j,ls,rv,last;split;[exact Init|split;[|split;[exact Earlier|]]].
{ eapply reached_child;[|exact CallEdge]. eapply reached_trans;[|exact DispatchPath].
eapply reached_child;[|exact Edge]. eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Earlier)]. }
assert(Guard:enters_loop tx_guard head=true).
{ unfold enters_loop;match goal with E:eval head tx_guard=Some _ |- _=>rewrite E end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption]. }
split;[exact Guard|split;[unfold has_word;rewrite Index,I;exact Ordinal|split;[pose proof(transaction_rank_cap initial);lia|]]].
repeat split;try assumption;congruence.
Qed.

Theorem reached_transaction_history {F}(start en:state 64 F):mapped start ->reached QG.entry_call start tx_body en ->
exists initial head j ls rv last,
reached QG.entry_call start (Seq tx_loop tx_loop_tail) initial /\earlier_transactions initial head j /\
enters_loop tx_guard head=true /\
has_word en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=transaction_capacity /\
QJ.entry_call (dec_clock head)(strlit "decode_transaction")decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M R;destruct(reached_transaction_history_path start en M R)as(initial & head & j & ls & rv & last & At & _ & Fields).
exists initial,head,j,ls,rv,last;exact(conj At Fields).
Qed.
End QnA.

Module QayU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Definition publication_to_loop:=spine_route block_tx_spine receipt_alloc.
Example array_loop_path:unique_route publication_to_loop block_tx_spine receipt_alloc (Seq tx_loop tx_loop_tail) /\slot_route(strlit "ntx")publication_to_loop receipt_alloc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma iterations_keep_count {F}(s t:state 64 F) j n:earlier_transactions s t j ->has_word s(strlit "ntx")n ->has_word t(strlit "ntx")n.
Proof.
intro P;induction P;intro Ntx;[exact Ntx|].
pose proof(nested_stride_sound (strlit "ntx") tx_iteration 0 eq_refl (dec_clock prior)n (IHP Ntx)) as Next.
rewrite H0,(proj1 WORD_ADD_0) in Next;exact Next.
Qed.
Lemma active_prefix_ordinal {F}(start init head:state 64 F) j n:mapped start ->
reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->earlier_transactions init head j ->
has_word init(strlit "ntx")n ->enters_loop tx_guard head=true ->N.of_nat j<w2n n.
Proof.
intros M At Prefix Ntx Guard.
destruct(prefix_rank _ _ _ Prefix (proj2(path_mapped _ _ _ _ M At))) as(_ & Rank);pose proof(transaction_rank_cap init) as Cap;rewrite transaction_capacity_value in Cap.
pose proof(tx_guard_value head _ _ (prefix_ordinal _ _ _ Prefix (reached_first_ordinal _ _ M At)) (iterations_keep_count _ _ _ _ Prefix Ntx)) as G.
unfold enters_loop in Guard;rewrite G in Guard;destruct(Z.ltb_spec(Zs(n2w(N.of_nat j):word 64))(Zs n)) as[L|L];[|discriminate Guard].
unfold Zs in L;rewrite w2n_n2w,N.mod_small in L by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808 in L;change(dimword 64) with 18446744073709551616 in L.
assert(Small:(9223372036854775808<=?N.of_nat j)=false) by(apply N.leb_gt;lia).
rewrite Small in L;destruct(9223372036854775808<=?w2n n) in L;lia.
Qed.
Theorem count_publication_origin {F}(start init:state 64 F):mapped start ->
reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->
exists pub,reached QG.entry_call start receipt_alloc pub /\
follows_route publication_to_loop receipt_alloc pub (Seq tx_loop tx_loop_tail)init /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals pub)(strlit "ntx").
Proof.
intros M At;destruct array_loop_path as(Route & Slot).
destruct(recover_route _ _ _ _ start init Route (proj1 M) At) as(pub & Site & Steps).
exists pub;split;[exact Site|split;[exact Steps|exact(lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Site)) Steps)]].
Qed.
End QayU.

Module Qal4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qawd QazI QgO Qax QT QN QQ Qau Qdj QJj QU QY QJ QaL Qao Qb4 Qcs Qa5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QbF QkI Qae Qjb QwU QaC Qaj Qcy QZ QaI Qcs QaA QaW.
Import lemmas.
Lemma allocated_block_frontier {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(allocate_output,s)=(None,t) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\
arena_pointers t (heap_next hp(n2w 88)) fp sp /\ordered_arenas (heap_next hp(n2w 88)) fp sp /\
w2n hp+88<=w2n(heap_next hp(n2w 88)).
Proof.
intros M P O E;unfold allocate_output in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) P O L B) as (-> & Room & Ptr & Ok & _).
split;[cbn [set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(independent_global_arenas (set_locals(locals s) z) (strlit "bo") (ValWord hp) _ _ _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ptr).
- split;[exact Ok|exact Room].
Qed.
Lemma clearing_block_globals {F} (s t:state 64 F) bo:
code s=guest_table ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(clear_output,s)=(None,t) ->globals t=globals s.
Proof.
intros C Ptr A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
exact(proj1(clear_word_call s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look A Room Body)).
Qed.







Import QaF QaO QbB Qd0 QdQ Qbs Qqx QfG QaT.
Import Parameters SourceSemantics.
End Qal4.

Module QFi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qaa Qe8 QnX Qiy QiC QlR Qtt QlA Qih QbP QnS Qah.
Import Qoa Qsa Qsr QiJ QaP QgZ.
Import Qaf Qbf QbM.
Import QsZ Qai Qsl QbN.
Import Qdy Qfb Qdk Qao Qkp.
Import Qad QbF QkI Qb4 Qal4 Qab Qa0 Qbq QwU QaC QaI QU Qaj QaW QY Qcy QgO.
Definition at_receipt_array(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "rcs")&&bool_decide(f=strlit "alloc")|_=>false end.
Definition allocation_route:=[seq_second;seq_second;binding_tail;seq_second].
Example block_array_path:unique_route allocation_route at_receipt_array output_init receipt_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_observer_external:forallb(excluded_entry alloc_output_mark arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_observer_init:forallb(excluded_entry alloc_output_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reached_array_publication_locals {F}(start u:state 64 F):mapped start -> base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached QG.entry_call start receipt_alloc u ->
exists bo array n top,(exists init,reached QG.entry_call start output_init init /\heap_ptr_at init bo) /\has_word u(strlit "txs")array /\has_word u(strlit "ntx")n /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 24)%w /\gas_cell u bo 24=panSem.Word array /\
w2n bo+88<=w2n array /\w2n array+w2n(array_bytes n)<=w2n top /\heap_ptr_at u top /\w2n top<=w2n heap_limit.
Proof.
intros M B Saved Site.
destruct(recover_route _ _ _ _ start u block_array_path (proj1 M) Site) as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Stand & Pair).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O);pose proof(path_mapped _ _ _ _ M Begin) as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a)) by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b)) by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc) as(Bo & Pa & Oa & Gap).
assert(G:globals b=globals a) by(apply(clearing_block_globals a b bo (proj1(mapped_preserved _ _ _ _ Alloc Ms)) Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(heap_next bo(n2w 88)));lia|exact Clear]).
set(array:=heap_next bo(n2w 88)) in *.
assert(Pb:arena_pointers b array fp sp) by(unfold arena_pointers;rewrite G;exact Pa).
assert(Mb:mapped b) by(exact(mapped_preserved _ _ _ _ Clear (mapped_preserved _ _ _ _ Alloc Ms))).
destruct(installed_binding_edge [seq_second] at_receipt_array _ _ _ _ _ receipt_alloc b c (proj2(proj2 block_array_path)) (proj1 Mb) Ec) as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(count_bytes_read b vs Args) as(n & Ntx & ->);set(top:=heap_next array(array_bytes n)).
rewrite(proj1 Mb) in L;destruct(alloc_array_call _ _ _ _ (dec_clock b) mid array fp sp val (proj1 Mb) Pb Oa L Run) as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(QaW.preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);change(globals(set_locals ls(dec_clock b))) with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid)) in *.
assert(Wrote:evaluate(tx_store,bound)=(None,d)) by(inversion Ed;subst;assumption).
assert(V:has_word bound(strlit "txs")array) by(unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(stored_word bound d _ (loc "txs") _ array (gas_address_eval bound _ _ 24 Gb) V Wrote) as(D & Value & _).
destruct(store_keeps_bindings _ _ _ _ Wrote) as(Ld & Gd).
exists bo,array,n,top;split;[exists s;exact(conj Begin(proj1 P))|];split;[unfold has_word;rewrite Ld;exact V|];split;[unfold has_word;rewrite Ld;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold heap_ptr_at;rewrite Gd;exact(proj1 Pm)|exact(proj1(proj2 Om))]]]]]].
Qed.
End QFi.

Module QfJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae Qa0.
Import QbF Qc9 Qci.
Import extra.
Import option.
Import asm.
Import QaA Qal4 QgO QJj Qcs QcD Q6q Qb7 Qbu Qdz QaI QaZ.
Lemma environment_block_frontier {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(env_alloc,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\
arena_pointers t (heap_next hp(n2w 120)) fp sp /\ordered_arenas (heap_next hp(n2w 120)) fp sp /\
w2n hp+120<=w2n(heap_next hp(n2w 120)) /\memory t=memory s.
Proof.
intros M P O E;unfold env_alloc in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) P O L B) as (-> & Room & Ptr & Ok & Mem).
split;[cbn [set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(independent_global_arenas (set_locals(locals s) z) (strlit "be") (ValWord hp) _ _ _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ptr).
- split;[exact Ok|split;[exact Room|exact Mem]].
Qed.

Definition environment_stores:=match setup_after_alloc with Seq _ q=>q|_=>panLang.Skip end.
Definition clear_environment:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Var Global(strlit "be");panLang.Const(n2w 120)].
Definition earlier_environment_words(p:prog 64):=forall F(s t:state 64 F) be,mapped s ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Lemma environment_store_words off e:off<120 ->earlier_environment_words(panLang.Store(be_address off)e).
Proof. intros K F s t be M B Fit Run;split;[exact(proj2(store_keeps_bindings _ _ _ _ Run))|].
intros a Low;apply(store_above s t (be_address off) e (be+n2w off)%w (w2n be) M (eval_be_address s be off B));[rewrite frame_slot_offset by lia;lia|exact Run|lia]. Qed.
Lemma environment_seq_words p q:earlier_environment_words p ->earlier_environment_words q ->earlier_environment_words(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(seq_done _ _ _ _ Run) as(u & X & Y).
destruct(P F s u be M B Fit X) as(G & W);destruct(Q F u t be (mapped_preserved _ _ _ _ X M) ltac:(rewrite G;exact B) Fit Y) as(G' & W').
split;[congruence|intros a Low;rewrite W',W by exact Low;reflexivity]. Qed.
Definition environment_prefix:=before_mark(before_call "execute_block")environment_stores.
Lemma environment_prefix_words:earlier_environment_words environment_prefix.
Proof. repeat first[apply environment_seq_words|apply environment_store_words;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto]]. Qed.
Theorem before_execute_words {F}(s t:state 64 F) be fp sp:mapped s ->arena_pointers s be fp sp ->ordered_arenas be fp sp ->
evaluate(before_mark(before_call "execute_block")environment_setup,s)=(None,t) ->
forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Proof.
intros M P O Run a Low.
change(evaluate(Seq panLang.Skip(Seq env_alloc(Seq clear_environment environment_prefix)),s)=(None,t)) in Run.
destruct(seq_done _ _ _ _ Run) as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(seq_done _ _ _ _ R) as(b & Alloc & Rest).
destruct(seq_done _ _ _ _ Rest) as(c & Clear & Writes).
destruct(environment_block_frontier s b be fp sp M P O Alloc) as(B & _ & _ & Fit & Mem).
assert(Mb:=mapped_preserved _ _ _ _ Alloc M).
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call b mid 120 be pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 Mb) Look (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next be(n2w 120)));lia) Body) as(G & W).
destruct(environment_prefix_words F (set_locals(locals b)mid)t be (mapped_preserved _ _ _ _ Clear Mb) ltac:(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord be));rewrite G;exact B) ltac:(pose proof(w2n_lt(heap_next be(n2w 120)));lia) Writes) as(_ & Win).
rewrite Win by exact Low;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia].
Qed.
End QfJ.

Module QaG9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qan QbX Qay Qb4 Qbrp Qck Qcy.
Import QaA QFi Qa0 QkI.
Definition execute_body_mark:=path_mark [declaration_tail;declaration_tail](path_mark allocation_route at_receipt_array).
Definition execute_name(f:mlstring):=bool_decide(f=strlit "execute_block").
Definition other_execute_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>execute_name f &&negb(bool_decide(p=exec_call))|_=>false end.
Example execute_entry_origins:
forallb(declaration_origin execute_body_mark execute_name)(functions guestAst)=true /\
forallb(excluded_entry (disallowed_parent execute_body_mark no_origin)(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry other_execute_call(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with |-context[?d (?left = ?right)] => let P := constr:(left = right) in destruct (d P);[reflexivity|congruence] end. Qed.
Lemma only_execute_call p args:calls_here p (strlit "execute_block") args ->
other_execute_call p=false ->p=exec_call /\args=[loc "si";loc "hdr"].
Proof.
destruct p;cbn [calls_here];try contradiction;intros [-> <-] Check;
unfold other_execute_call,execute_name in Check;change(bool_decide(strlit "execute_block"=strlit "execute_block")) with true in Check;rewrite Bool.andb_true_l in Check;
apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first [discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
End QaG9.

Module Qazs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae Qa0.
Import QbF Qc9 Qci.
Example count_read_path:unique_route [declaration_tail;declaration_tail] (path_mark allocation_route at_receipt_array) block_body output_init /\
slot_route(strlit "ntx")[seq_second;binding_tail;seq_second](Seq clear_output output_tail)=true.
Proof. split.
- vm_compute;repeat split;reflexivity.
- reflexivity.
Qed.
End Qazs.

Module QfI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae Qa0.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Definition execute_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Definition execute_suffix:=Seq exec_call exec_tail.
Definition to_execute:=spine_route(before_call "execute_block")environment_setup.
Definition after_alloc_to_execute:=spine_route(before_call "execute_block")setup_after_alloc.
Example execute_from_setup:
unique_route [seq_first] execute_mark execute_suffix exec_call /\
unique_route to_execute (before_call "execute_block") environment_setup execute_suffix /\
spine_check to_execute (before_call "execute_block")(before_call "execute_block")environment_setup=true /\
slot_route(strlit "si")after_alloc_to_execute setup_after_alloc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QfI.

Module QaGG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae Qa0.












Lemma active_loop_edges {F}(start head:state 64 F):reached QG.entry_call start tx_loop head ->
enters_loop tx_guard head=true ->reached QG.entry_call start tx_iteration (dec_clock head) /\
forall u,evaluate(tx_iteration,dec_clock head)=(None,u) ->reached QG.entry_call start tx_loop u.
Proof.
intros Site G;unfold enters_loop in G;destruct(eval head tx_guard) as [[[w]| | ]|] eqn:E;try discriminate G.
apply Bool.andb_true_iff in G as(Nz & Tick);apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0) by(intro Eq;subst;discriminate Nz).
split;[eapply reached_child;[exact Site|eapply while_body_run;eassumption]|intros u Run;eapply reached_child;[exact Site|eapply while_next_run;[exact E|exact W|exact Tick|exact Run|now left]]].
Qed.
End QaGG.

Module QJH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qaa Qe8 QnX Qiy QiC QlR Qtt QlA Qih QbP QnS Qah.
Import Qoa Qsa Qsr QiJ QaP QgZ.
Import Qaf Qbf QbM.
Import QsZ Qai Qsl QbN.
Import Qdy Qfb Qdk Qao Qkp.
Import QkP.
Definition decoder_entry_observer(p:prog 64):=match p with Dec k _ _ (Dec r _ _ _) =>bool_decide(k=strlit "tx") && bool_decide(r=strlit "rc")|_=>false end.
Example decoder_entry_external:forallb(excluded_entry decoder_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_entry_after_entry:forallb(excluded_entry decoder_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached QG.entry_call start tx_decoder_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena decoder_entry_observer start u tx_decoder_body 0 decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QJH.

Module Qb8w.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QaG QV6.
Lemma before_tx_offset (tx a:word 64) d:
w2n tx+400<=dimword 64 ->w2n a+8<=w2n tx ->d<400 ->a<>(tx+n2w d)%w.
Proof. intros Fit Low Small Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.

Lemma installed_access_frame {F} (s t:state 64 F) tx hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(access_binding,s)=(None,t) ->
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(decoded_access_frame (set_locals ls(dec_clock s)) mid _ hp fp sp M P O Call) as (Frame & p & n & ws & -> & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result _ _ _ _ _ Tb Pair Body) as (_ & _ & _ & Clean).
change(memory last a=memory s a);rewrite(Clean a);try (apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|lia]).
apply(Frame (word_points_to a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
End Qb8w.

Module QbUK.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qae Qat Qcp QgC QaW QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG.
Import QbgS QcP Qfi QlC Qa8 Qgu ProtectedGlobal QaM QU Qd0.
Definition blob_row:=list_decoder_body guestFn_decode_blob_hashes.
Definition blob_count:exp 64:=RField 1(loc "lst").
Definition blob_loop:=While(Cmp asm.Lower(loc "i")blob_count)blob_row.
Lemma blob_row_frame {F} (s t:state 64 F) buf i a:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "i")i ->
w2n buf+32*w2n i+32<=dimword 64 ->w2n a+8<=w2n buf ->
evaluate(blob_row,s)=(None,t) -> globals t=globals s /\memory t a=memory s a.
Proof.
intros C Buf Idx Room Below E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->.
pose proof(fixed_bytes_frame (set_locals ls(dec_clock s)) _ _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Copy & Advance);destruct(assignment_state _ _ _ _ Advance) as (x & _ & ->).
assert(B:has_word start(strlit "buf")buf) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(I:has_word start(strlit "i")i) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Idx).
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
assert(Addr:w2n(indexed_word buf i 32)=w2n buf+32*w2n i).
{ unfold indexed_word,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64)) with 32;rewrite (N.mod_small(w2n i*32)) by lia;rewrite N.mod_small by lia;lia. }
pose proof(Qfi.copy_call_range start u (indexed_address(strlit "buf")(strlit "i")32) (loc "h") (Const(n2w 32))
(indexed_word buf i 32) 32 Cs (indexed_eval _ _ _ _ _ _ B I) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Addr;lia) Copy) as [_ Clean].
lazymatch type of Copy with evaluate(?pr,_)=_=>pose proof(Qha.globals_check_sound _ copy_globals_env pr eq_refl start u _ Cs Copy) as G end.
split;[exact(eq_trans G (f_equal snd Data))|exact(eq_trans(Clean a ltac:(left;rewrite Addr;lia)) (f_equal(fun mg=>fst mg a)Data))].
Qed.

Lemma blob_loop_frame {F} (s t:state 64 F) buf i count a:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "i")i ->
eval s blob_count=Some(ValWord count) ->w2n buf+32*w2n count<=dimword 64 ->
w2n a+8<=w2n buf ->evaluate(blob_loop,s)=(None,t) ->globals t=globals s /\ memory t a=memory s a.
Proof.
remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> C Buf I Count Room Below E;unfold blob_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body loc eval] in E;rewrite I in E;fold(eval s blob_count) in E;rewrite Count in E.
cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n count)) as [Lt|Ge];[|injection E as <-;auto].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(blob_row,dec_clock s)) as [[res|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound blob_row eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
destruct(blob_row_frame (dec_clock s) u buf i a C Buf I ltac:(lia) Below Step) as [G Mem].
pose proof(nested_stride_sound (strlit "i") blob_row 1 eq_refl (dec_clock s) i I) as Next;rewrite Step in Next.
assert(Bu:has_word u(strlit "buf")buf) by (unfold has_word;rewrite(QaM.framed_sound (strlit "buf") blob_row eq_refl _ _ _ Step Logic.I);exact Buf).
assert(Cu:eval u blob_count=Some(ValWord count)).
{ change(eval (dec_clock s) blob_count=Some(ValWord count)) in Count;cbn [blob_count loc eval] in Count|-*.
rewrite(QaM.framed_sound (strlit "lst") blob_row eq_refl _ _ _ Step Logic.I);exact Count. }
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock set_clock dec_clock] in Used.
destruct(IH(clock u) ltac:(lia) u t _ eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Bu Next Cu Room Below E) as [G' Mem'].
exact(conj(eq_trans G' G)(eq_trans Mem' Mem)).
Qed.

Definition blob_return:prog 64:=panLang.Return(panLang.RStruct[loc "buf";blob_count]).
Theorem blob_decoder_frame {F} (s t:state 64 F) ret hp fp sp a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n a+8<=w2n hp ->
evaluate(function_body guestFn_decode_blob_hashes,s)=(Some(panSem.Return ret),t) ->
exists p count next,ret=panSem.RStruct[ValWord p;ValWord count] /\w2n hp<=w2n p /\
w2n p+32*w2n count<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\memory t a=memory s a.
Proof.
intros M P0 O0 Low E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(bounded_slices_frame (set_locals ls(dec_clock s)) mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[blob_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval bound blob_count) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound blob_count=Some(ValWord n)) by (unfold bound,blob_count,loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq blob_loop blob_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) blob_loop) by (intros st fin val Q;exact(ordinary_or_raise_sound blob_loop eq_refl _ _ _ Q)).
destruct(seq_return_after blob_loop blob_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "buf")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(MapB:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry blob_count=Some(ValWord count)) by (unfold blob_count,loc in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Pf:has_word finish(strlit "buf")p) by (unfold has_word;rewrite(QaM.framed_sound (strlit "buf") blob_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish blob_count=Some(ValWord count)).
{ unfold blob_count,loc in *;cbn [eval] in Cnt |- *;rewrite(QaM.framed_sound (strlit "lst") blob_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(returned_expression _ _ _ _ Done) as V;cbn [blob_return eval OPT_MMAP loc] in V;fold(eval finish blob_count) in V;rewrite Pf,Nf in V;injection V as <-.
assert(Size:w2n(count*n2w 32)%w=w2n count*32).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*32<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room.
pose proof(w2n_lt (heap_next p(count*n2w 32)%w)) as Max.
destruct(blob_loop_frame entry finish p (n2w 0) count a (proj1 Map) P I Ne ltac:(lia) ltac:(lia) Loop) as (G & Stable).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [blob_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
exists p,count,(heap_next p(count*n2w 32)%w);split;[reflexivity|split;[lia|split;[lia|split;[|split;[exact Ok|]]]]].
- change(arena_pointers end_ (heap_next p(count*n2w 32)%w) fp sp);unfold arena_pointers;rewrite(f_equal snd Mem : globals end_=globals finish),G;exact Ptr.
- change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish),Stable.
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia.
Qed.
End QbUK.

Module QbFO.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG.
Theorem nonzero_access_arm {F} (s t:state 64 F) hp fp sp tx tag:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
has_word s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(optional_access,s)=(None,t) ->
installed_table t tx hp fp sp.
Proof.
intros M P O Tx Tag Nonzero Before E;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Tag in E.
cbn [ValWord asm.word_cmp] in E;rewrite (bool_decide_eq_false_2 _ Nonzero) in E.
change(evaluate(access_list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L.
assert(Pre:QpE.framed (set_locals ls(dec_clock s)) (set_locals ls(dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call) as (_ & _ & Pm & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
exact(access_binding_table bound last _ _ _ _ (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Pm O Tb Before Body).
Qed.





Import QV6 QaM.
Lemma other_tag_skips {F} (s:state 64 F) tag value arm:
has_word s(strlit "t")tag ->tag<>value ->
evaluate(If (Cmp asm.Equal(Var Local(strlit "t"))(Const value)) arm Skip,s)=(None,s).
Proof.
intros T Other;rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite T;cbn [ValWord asm.word_cmp].
rewrite (bool_decide_eq_false_2 _ Other);change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
End QbFO.

Module QbKp.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qae Qat Qcp QgC QaW QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t.
Import QYG.
Import QbgS QcP Qfi QlC Qa8 Qgu ProtectedGlobal QaM QU Qd0.
Import QbUK QV6 Q7b QbG.
Definition blob_fields:prog 64:=Seq(Store(tx_slot 256)(RField 0(loc "bh")))
(Seq(Store(tx_slot 264)(RField 1(loc "bh")))(Assign Local(strlit "k")(increment(strlit "k")(n2w 2)))).
Lemma blob_fields_frame {F} (s t:state 64 F) tx p n a:
has_word s(strlit "tx")tx ->FLOOKUP(locals s)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]) ->
a<>(tx+n2w 256)%w ->a<>(tx+n2w 264)%w ->evaluate(blob_fields,s)=(None,t) ->
globals t=globals s /\memory t a=memory s a.
Proof.
intros Tx Pair N1 N2 E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & End).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
destruct(store_keeps_bindings _ _ _ _ A) as (Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B) as (_ & Gv).
assert(V:eval s (RField 0(loc "bh"))=Some(ValWord p)) by (cbn [eval loc];rewrite Pair;reflexivity).
assert(Tu:has_word u(strlit "tx")tx) by (unfold has_word;rewrite Lu;exact Tx).
assert(W:eval u (RField 1(loc "bh"))=Some(ValWord n)) by (cbn [eval loc];rewrite Lu,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tx) V A) as (_ & _ & Af).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tu) W B) as (_ & _ & Bf).
exact(conj(eq_trans Gv Gu)(eq_trans(Bf a N2)(Af a N1))).
Qed.
Theorem blob_arm_preserves {F} (s t:state 64 F) cell tx:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 3) ->
(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) -> evaluate(blob_arm,s)=(None,t) ->
protected_transition s t cell.
Proof.
intros M Tx Tag Outside E hp fp sp Ptr O Low.
change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match blob_arm with If _ a _=>a|_=>Skip end) Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval loc] in E;rewrite Tag in E.
change(evaluate(match blob_arm with If _ a _=>a|_=>Skip end,s)=(None,t)) in E.
destruct(seq_done _ _ _ _ E) as (a & Scalar & Tail).
destruct(seq_done _ _ _ _ Tail) as (b & Put & Rest).
destruct(signature_value _ _ _ _ (proj1 M) Tx Scalar) as (Ta & MG & val & V & Len).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact Ta).
assert(Gb:globals b=globals s) by exact(eq_trans(proj2(store_keeps_bindings _ _ _ _ Put))(f_equal snd MG)).
assert(Mb:mapped b) by exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Scalar M)).
assert(CleanB:memory b cell=memory s cell).
{ change(evaluate(signature_write 224,a)=(None,b)) in Put;unfold signature_write,tx_slot in Put;rewrite evaluate_eqn in Put;cbn [evaluate_body] in Put;rewrite(increment_eval _ _ _ _ Ta),V in Put.
cbn [ValWord] in Put;destruct(mem_stores (tx+n2w 224)%w (flatten val) (memaddrs a) (memory a)) as [m|] eqn:Write;[injection Put as <-|discriminate Put].
cbn [set_memory memory];rewrite(misses_words_sound _ _ _ _ _ _ (outside_words_miss tx 224 (flatten val) cell ltac:(rewrite Len;intros;apply Outside;lia)) Write);exact(f_equal(fun mg=>fst mg cell) MG). }
destruct(normal_bind _ _ _ _ _ _ _ Rest) as (vs & pc & ls & rt & val' & mid & last & _ & L & Call & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(bl:=st) in * end.
assert(Mbl:mapped bl) by exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Call Mb).
assert(Pb:arena_pointers b hp fp sp) by (unfold arena_pointers;rewrite Gb;exact Ptr).
rewrite(proj1 Mb) in L;destruct(protected_callee (strlit "tx_list_item") _ _ _ _ (set_locals ls(dec_clock b)) mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto) L Mb Call hp fp sp Pb O Low)
as (q & Pq & Oq & Grow & CleanL).
destruct(normal_bind _ _ _ _ _ _ _ Body) as (args & fn & ls' & sh & pair & z & u & _ & Look & Decode & Writes & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_blob_hashes")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_blob_hashes,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mbl) Fn Look) as ->.
destruct(blob_decoder_frame (set_locals ls'(dec_clock bl)) z pair q fp sp cell Mbl Pq Oq ltac:(lia) Decode)
as (p & n & next & -> & Mid & End & Pz & Oz & CleanD).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bh:=st) in * end.
assert(TxH:has_word bh(strlit "tx")tx) by (unfold bh,bl,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Pair:FLOOKUP(locals bh)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bh;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(blob_fields_frame bh u tx p n cell TxH Pair (Outside 256 ltac:(lia))(Outside 264 ltac:(lia)) Writes) as [Gu Cu].
exists next;split;[change(arena_pointers u next fp sp);unfold arena_pointers;rewrite Gu;exact Pz|split;[exact Oz|split;[lia|]]].
exact(eq_trans Cu(eq_trans CleanD(eq_trans CleanL CleanB))).
Qed.

Import QbFO.
Lemma installed_after_blob {F} (s t:state 64 F) tx hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 3) ->w2n tx+400<=w2n hp ->
installed_table s tx hp fp sp ->evaluate(blob_arm,s)=(None,t) ->installed_table t tx hp fp sp.
Proof.
intros M Tx Tag Before (p & n & ws & B & Nn & Len & Size & Stored & next & Ptr & Ord & Start & Region) E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) ->
exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory t cell=memory s cell).
{ intros cell Low Outside;exact(blob_arm_preserves s t cell tx M Tx Tag Outside E next fp sp Ptr Ord Low). }
assert(Field:forall k,k<224 ->exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\gas_cell t tx k=gas_cell s tx k).
{ intros k K;apply Preserve.
- rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia.
- intros d Hd Eq;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia))) in Eq;lia. }
destruct(Field 208 ltac:(lia)) as (q & Q & Ok & Grow & F1);destruct(Field 216 ltac:(lia)) as (_ & _ & _ & _ & F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(transport_widths(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;lia)) as (Lo & Hi).
assert(Ne:forall d,224<=d<=264 ->row_field p(n2w j)<>(tx+n2w d)%w) by (intros d D Eq;rewrite Eq in Lo;rewrite frame_slot_offset in Lo by (pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi Ne) as (_ & _ & _ & _ & Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.
End QbKp.

Module QaCC.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qae Qat Qcp QgC QaW QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t.
Import QYG.
Import QbgS QcP Qfi QlC Qa8 Qgu ProtectedGlobal QaM QU Qd0.
Import QbUK QV6 Q7b QbG.
Import QbKp QbFO.
Definition located_widths {F} (s:state 64 F) tx:=exists p n ws,
gas_cell s tx 208=panSem.Word p /\gas_cell s tx 216=panSem.Word n /\
list.LENGTH ws=w2n n /\slots ws<=92274688 /\stored_widths(memory s)p 0 ws /\table_heap_location s tx p n /\
(forall j,w2n j<w2n n ->w2n tx+400<=w2n(row_field p j)).


Lemma same_located_widths {F} (s t:state 64 F) tx:memory_globals t=memory_globals s ->
located_widths s tx ->located_widths t tx.
Proof. intro MG;unfold located_widths,table_heap_location,arena_pointers,gas_cell;
rewrite(f_equal fst MG:memory t=memory s),(f_equal snd MG:globals t=globals s);auto. Qed.

Lemma typed_exit_located {F} (pre post last:state 64 F) ret hp fp sp tx tag:
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->
ret=ValWord tx /\located_widths last tx.
Proof.
intros M P O Tx Tag Typed Size Arm Run.
pose proof(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm) as Table.
pose proof(mapped_preserved _ _ _ _ Arm M) as Mp.
assert(Tp:has_word post(strlit "tx")tx) by (unfold has_word;rewrite(QaM.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by (unfold has_word;rewrite(QaM.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in Run;destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run) as (b & Blob & Tail).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(QaM.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:has_word b(strlit "t")tag) by (unfold has_word;rewrite(QaM.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tagp).
assert(B:installed_table b tx hp fp sp).
{ destruct(classical_dec(tag=n2w 3)) as [->|Other];[exact(installed_after_blob _ _ _ _ _ _ Mp Tp Tagp Size Table Blob)|].
assert(SkipB:evaluate(blob_arm,post)=(None,post)) by (apply(other_tag_skips post tag (n2w 3));assumption);rewrite SkipB in Blob;injection Blob as <-;exact Table. }
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail) as (z & Auth & Done).
assert(Tz:has_word z(strlit "tx")tx) by (unfold has_word;rewrite(QaM.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
pose proof(mapped_preserved _ _ _ _ Blob Mp) as Mb.
assert(Z:installed_table z tx hp fp sp).
{ destruct(classical_dec(tag=n2w 4)) as [->|Other];[exact(authorized_table _ _ _ _ _ _ Mb Tb Tagb Size B Auth)|].
assert(SkipA:evaluate(tagged_arm,b)=(None,b)) by (apply(other_tag_skips b tag (n2w 4));assumption);rewrite SkipA in Auth;injection Auth as <-;exact B. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb)) as Cz.
destruct(signed_access_table z last tx hp fp sp ret Cz Tz Size Z Done) as (Val & _ & p & n & ws & Base & Count & Len & Bound & Stored).
destruct Z as (p0 & n0 & ws0 & P0 & N0 & _ & _ & _ & next & Ptr & Ord & Start & Region).
assert(Field:forall k,k<288 ->gas_cell last tx k=gas_cell z tx k).
{ intros k K;eapply(proj2(signature_record_outside z last tx ret (tx+n2w k)%w _ Cz Tz Done)).
Unshelve. intros d D Eq;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia))) in Eq;lia. }
rewrite(Field 208 ltac:(lia)),P0 in Base;injection Base as <-.
rewrite(Field 216 ltac:(lia)),N0 in Count;injection Count as <-.
split;[exact Val|exists p0,n0,ws;split;[rewrite Field by lia;exact P0|split;[rewrite Field by lia;exact N0|split;[exact Len|split;[exact Bound|split;[exact Stored|]]]]]].
split;[|intros j J;specialize(Region j J);lia].
exists next,fp,sp;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ Cz Tz Done);exact Ptr|split;[exact Ord|split;[lia|intros;apply Region;assumption]]].
Qed.
End QaCC.

Module Qb0V.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qae Qat Qcp QgC QaW QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t.
Import QYG.
Import QbgS QcP Qfi QlC Qa8 Qgu ProtectedGlobal QaM QU Qd0.
Import QbUK QV6 Q7b QbG.
Import QbKp QbFO QaCC QkP.
Lemma access_dispatch_word {F} (s t:state 64 F):
evaluate(optional_access,s)=(None,t) ->exists tag,has_word s(strlit "t")tag.
Proof.
unfold optional_access;rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(FLOOKUP(locals s)(strlit "t")) as [[[w]| |]|] eqn:T;try discriminate.
intros _;exists w;exact T.
Qed.
End Qb0V.

Module QbKq.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qc8.
Import QaER QiU Qb7 QJj Qawd QcD Qer QaM.
Import alignment.
Definition tx_region_step {F} (pr:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
evaluate(pr,s)=(None,t) ->arena_pointers t hp fp sp /\
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Lemma region_read {F} p:read_only no_reads p=true ->@tx_region_step F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma region_store {F} off e:off<400 ->
@tx_region_step F (Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros a Low;eapply(store_above s t _ _ (tx+n2w off)%w (w2n tx) M (increment_eval _ _ _ _ T));[rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Lemma region_clear {F}:@tx_region_step F (Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]).
Proof.
intros s t tx hp fp sp M P O T A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & mid & Args & L & Run & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
destruct(clear_word_call s mid 400 tx pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 M) L A ltac:(pose proof(w2n_lt hp);lia) Run) as (G & Cells).
split;[change(arena_pointers mid hp fp sp);unfold arena_pointers;rewrite G;exact P|].
intros a Low;apply Cells;left;lia.
Qed.
Lemma region_seq {F} p q:QaM.framed tx_key p=true ->
@tx_region_step F p ->@tx_region_step F q ->@tx_region_step F (Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(framed_sound _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Pu O Tu A Room End) as (Pt & Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Lemma region_decl {F} key sh e p:key<>tx_key ->@tx_region_step F p ->@tx_region_step F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
apply(IH (set_var key v s) u tx hp fp sp M P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact A|exact Room|exact Run].
Qed.
Lemma region_if {F} e p q:@tx_region_step F p ->@tx_region_step F q ->@tx_region_step F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Lemma region_framed_call {F} key f args:@frame_call F f ->
@tx_region_step F(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:QpE.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Theorem checked_transaction_header {F}:@tx_region_step F (before_mark(binding_name "lst") after_tx_alloc).
Proof.
cbv [after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|apply region_clear|
apply region_seq;[reflexivity| |]|apply region_if|apply region_decl;[discriminate|]|apply region_framed_call;exact(@full_framed F)].
Qed.

Lemma field_read_frame {F} f args body rt:
FLOOKUP guest_table f=Some(args,(body,rt)) ->
(forall(s t:state 64 F) v,code s=guest_table ->evaluate(body,s)=(Some(panSem.Return v),t) ->memory_globals t=memory_globals s) ->
@frame_call F f.
Proof.
intros Fn Pure vs pc ls sh L orig s t hp fp sp v (M & O & P & Low & High) E.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(evaluate_invariants _ _ _ _ E) as (Dom & _ & Be & _).
pose proof(Pure _ _ _ (proj1 M) E) as Same;unfold memory_globals in Same;injection Same as Mem G.
split;[exact(mapped_preserved _ _ _ _ E M)|split;[exact O|split;[unfold arena_pointers;rewrite G;exact P|split]]].
- apply(region_chain _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a H;rewrite Mem;exact(High a H).
Qed.
Import QaRp.
Lemma scalar_value_frame {F}:@frame_call F(strlit "tx_scalar_u256").
Proof. eapply(field_read_frame _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_tx_scalar_u256)(Comb[One;One;One;One]));[vm_compute;reflexivity|exact signature_scalar_preserves]. Qed.
Lemma scalar_word_frame {F}:@frame_call F(strlit "tx_scalar_word").
Proof.
assert(S:@frame_call F(strlit "tx_scalar_item")).
{ eapply(field_read_frame _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_tx_scalar_item)(Comb[One;One]));[vm_compute;reflexivity|exact scalar_decoder_preserves]. }
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (function_body guestFn_tx_scalar_word) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_scalar_word body];rlp_frame_effect S.
Qed.
Lemma to_item_frame {F}:@frame_call F(strlit "tx_to_item").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_tx_to_item) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_to_item body];rlp_frame_effect (@item_framed F).
Qed.
Lemma bytes_item_frame {F}:@frame_call F(strlit "tx_bytes_item").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_tx_bytes_item) (Comb[One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_bytes_item body];rlp_frame_effect (@item_framed F).
Qed.
Lemma region_bind {F} key shape f args q:key<>tx_key ->@frame_call F f ->@tx_region_step F q ->
@tx_region_step F(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:QpE.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call) as (Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid)) in *.
assert(Tb:has_word bound tx_key tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body) as (Pt & Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as (_ & H & H' & _);lia].
Qed.
Theorem checked_transaction_fields {F}:@tx_region_step F (before_mark mark_access after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name mark_access rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|
apply region_seq;[reflexivity| |]|apply region_if|apply region_decl;[discriminate|]|
apply region_framed_call;first [exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]|
apply region_bind;[discriminate|exact(@bytes_item_frame F)|]].
Qed.
End QbKq.

Module Qb0W.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qc8.
Import QaER QiU Qb7 QJj Qawd QcD Qer QaM.
Import alignment.
Import QbKq QaG.
Lemma region_at_mark {F} mark q (u:state 64 F) p s tx hp fp sp:
caller_path mark q u p s ->@tx_region_step F(before_mark mark p) ->
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
arena_pointers u hp fp sp /\forall a,w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx A Room;destruct(before_mark_state _ _ _ _ _ Path) as (t & E & Mg).
destruct(Check _ _ _ _ _ _ M P O Tx A Room E) as (Pt & Cells).
unfold arena_pointers in *;rewrite <-(f_equal snd Mg:globals t=globals u),<-(f_equal fst Mg:memory t=memory u);auto.
Qed.
Theorem rlp_fields_frame {F} (s t:state 64 F) tx fp sp ret:
mapped s ->arena_pointers s tx fp sp ->ordered_arenas tx fp sp ->
evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists pre last hp,reached rlp_decoder s (Seq optional_access after_access) pre /\
evaluate(Seq optional_access after_access,pre)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\has_word pre tx_key tx /\arena_pointers pre hp fp sp /\
ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
forall frame,owned_below frame tx ->holds frame(memory s) ->holds frame(memory pre).
Proof.
intros M P O E.
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & _ & Bind1).
destruct(before_mark_state _ _ _ _ _ Path1) as (at_alloc & Cut & MG).
assert(Pure:read_only no_reads(before_mark(binding_name "tx")rlp_decoder)=true) by reflexivity.
pose proof(eq_trans(eq_sym MG)(read_only_sound _ (@no_reads_sound F) _ Pure _ _ _ (proj1 M) Cut)) as Ma0.
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
assert(Pa:arena_pointers a tx fp sp) by (unfold arena_pointers;rewrite(f_equal snd Ma0:globals a=globals s);exact P).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated tx fp sp v (proj1 Ma) Pa O L Alloc) as (-> & Room & P1 & O1 & AllocMem).
change(w2n tx+400<=w2n(heap_next tx(n2w 400))) in Room.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 O)))))) as Align.
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first tx_key tx) by (unfold first,has_word,tx_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
destruct(region_at_mark _ _ _ _ _ _ _ _ _ Path2 checked_transaction_header M1 P1 O1 T1 Align Room) as (Pb & Low1).
assert(Tb:has_word b tx_key tx) by (unfold has_word,tx_key;rewrite(Slots _ (or_introl eq_refl));exact T1).
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(bounded_slices_frame (set_locals params(dec_clock b)) mid _ _ _ out Mb Pb O1 Slices) as (n & -> & _ & SliceRoom & P2 & O2 & (_ & _ & Low2) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ (set_locals params(dec_clock b)) _ _ Slices Mb).
assert(T2:has_word second tx_key tx) by (unfold second,has_word,tx_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(checked_prefix_path _ _ _ _ after_slices_path _ _ _ _ _ R3 Body) as (pre & last & Path3 & R & Slots3 & End).
destruct(region_at_mark _ _ _ _ _ _ _ _ _ Path3 checked_transaction_fields M2 P2 O2 T2 Align ltac:(lia)) as (P3 & Low3).
assert(Tp:has_word pre tx_key tx) by (unfold has_word,tx_key;rewrite(Slots3 _ (or_introl eq_refl));exact T2).
exists pre,last,(heap_next (heap_next tx(n2w 400))(n2w(w2n n*16)));split;[exact R|split;[exact End|split]].
- destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (end2 & End2 & Mem2);rewrite Tail in End2;injection End2 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (end3 & End3 & Mem3);rewrite Body in End3;injection End3 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
rewrite SliceArgs in A';injection A' as <-.
assert(fn'=function_body guestFn_rlp_list_to_slices) by congruence;assert(params'=params) by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in Tail';rewrite Body in Tail';injection Tail' as <-.
exact(eq_trans Mem1(eq_trans Mem2 Mem3)).
- split;[exact Tp|split;[exact P3|split;[exact O2|split;[lia|]]]].
intros frame Fitted;apply(frame_below frame tx);[|exact Fitted];intros addr Low.
rewrite(Low3 addr Low);change(memory mid addr=memory s addr);rewrite(Low2 addr ltac:(lia)).
change(memory b addr=memory s addr);rewrite(Low1 addr Low);change(memory allocated addr=memory s addr).
rewrite AllocMem;exact(f_equal(fun mg=>fst mg addr)Ma0).
Qed.
End Qb0W.

Module Qch9.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QaG QV6.
Import Qb8w QbKp QbFO Qb0V Qb0W.
Lemma nonzero_access_frame {F} (s t:state 64 F) hp fp sp tx tag:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
has_word s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(optional_access,s)=(None,t) ->
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Tag Nz Fit E a Low;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Tag in E.
cbn [ValWord asm.word_cmp] in E;rewrite (bool_decide_eq_false_2 _ Nz) in E.
change(evaluate(access_list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L.
assert(Pre:QpE.framed (set_locals ls(dec_clock s)) (set_locals ls(dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call) as (_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
change(memory last a=memory s a);rewrite(installed_access_frame bound last _ _ _ _ (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Pm O Tb Fit Body a Low).
apply Below;destruct O as (_ & H & H' & _);lia.
Qed.

Theorem decoder_suffix_cell {F} (s t:state 64 F) tx hp fp sp ret a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate(Seq optional_access after_access,s)=(Some(panSem.Return ret),t) ->
exists final,arena_pointers t final fp sp /\ordered_arenas final fp sp /\w2n hp<=w2n final /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;destruct(returning_sequence optional_access after_access s t ret eq_refl E) as(post & Arm & End).
destruct(access_dispatch_word _ _ Arm) as(tag & Tag).
assert(Pass:exists next,arena_pointers post next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory post a=memory s a).
{ destruct(classical_dec(tag=n2w 0)) as[->|Nz].
- unfold optional_access in Arm;rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Tag in Arm.
change(evaluate(Skip,s)=(None,post)) in Arm;rewrite evaluate_eqn in Arm;injection Arm as <-;exists hp;split;[assumption|split;[assumption|split;reflexivity]].
- destruct(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm) as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Start & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|exact(nonzero_access_frame _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm a Low)]]]. }
destruct Pass as(next & Ptr & Ord & Grow & A).
assert(Away:forall d,d<400 ->a<>(tx+n2w d)%w) by(intros;apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
assert(Mp:=mapped_preserved _ _ _ _ Arm M).
assert(Tp:has_word post(strlit "tx")tx) by(unfold has_word;rewrite(QaM.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by(unfold has_word;rewrite(QaM.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in End;destruct(returning_sequence blob_arm _ post t ret eq_refl End) as(b & Blob & Tail).
assert(B:exists q,arena_pointers b q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory b a=memory post a).
{ destruct(classical_dec(tag=n2w 3)) as[->|Other].
- exact(blob_arm_preserves _ _ _ _ Mp Tp Tagp ltac:(intros;apply Away;lia) Blob next fp sp Ptr Ord ltac:(lia)).
- change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match blob_arm with If _ arm _=>arm|_=>Skip end) Skip,post)=(None,b)) in Blob;rewrite(other_tag_skips post tag (n2w 3) _ Tagp Other) in Blob;injection Blob as <-;exists next;split;[assumption|split;[assumption|split;reflexivity]]. }
destruct B as(q & Q & Ok & Gq & MemB).
assert(Tb:has_word b(strlit "tx")tx) by(unfold has_word;rewrite(QaM.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:has_word b(strlit "t")tag) by(unfold has_word;rewrite(QaM.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tagp).
destruct(returning_sequence tagged_arm signature_fields b t ret eq_refl Tail) as(u & Auth & Sig).
assert(U:exists final,arena_pointers u final fp sp /\ordered_arenas final fp sp /\w2n q<=w2n final /\memory u a=memory b a).
{ destruct(classical_dec(tag=n2w 4)) as[->|Other].
- exact(authorizations_preserve_cell _ _ _ _ (mapped_preserved _ _ _ _ Blob Mp) Tb Tagb (Away 272 ltac:(lia)) (Away 280 ltac:(lia)) Auth q fp sp Q Ok ltac:(lia)).
- unfold tagged_arm,tag_test in Auth;rewrite(other_tag_skips b tag (n2w 4) _ Tagb Other) in Auth;injection Auth as <-;exists q;split;[assumption|split;[assumption|split;reflexivity]]. }
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(QaM.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mu:=mapped_preserved _ _ _ _ Auth (mapped_preserved _ _ _ _ Blob Mp)).
destruct U as(final & Pf & Ofn & Growth & U);exists final;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ (proj1 Mu) Tu Sig);exact Pf|split;[exact Ofn|split;[lia|]]].
rewrite(proj2(signature_record_outside _ _ _ _ a ltac:(intros;apply Away;lia) (proj1 Mu) Tu Sig)),U,MemB,A;reflexivity.
Qed.
End Qch9.

Module QaNR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae Qa0.
Import QaGG QJH Qch9 Qb0W QYG Qk0 QpE ProtectedGlobal QaW QaM QQ.
Import QaB Qb4 QaF QaO Qaa.


Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
QJ.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End QaNR.

Module QEV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae Qa0.
Import QaGG QJH Qch9 Qb0W QYG Qk0 QpE ProtectedGlobal QaW QaM QQ.
Theorem decoder_prior_word {F}(s t:state 64 F) tx fp sp ret a:
mapped s ->arena_pointers s tx fp sp ->ordered_arenas tx fp sp ->w2n a+8<=w2n tx ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists final,arena_pointers t final fp sp /\ordered_arenas final fp sp /\w2n tx+400<=w2n final /\memory t a=memory s a.
Proof.
intros Ms P O Low Run.
destruct(transaction_decoder_call_frame _ _ _ Ms Run) as(entry & finish & Call & Me & Mi & Mo).
assert(Pe:arena_pointers entry tx fp sp) by(unfold arena_pointers;rewrite(f_equal snd Mi:globals entry=globals s);exact P).
destruct(rlp_fields_frame _ _ _ _ _ _ Me Pe O Call) as(pre & last & hp & At & Tail & Mg & Tx & Pp & Op & Fit & Frame).
pose proof(path_mapped _ _ _ _ Me At) as Mp.
destruct(decoder_suffix_cell _ _ _ _ _ _ _ a Mp Pp Op Tx Fit Low Tail) as(final & Pf & Ofn & Grow & Clean).
assert(Head:holds(word_points_to a(memory s a))(memory pre)).
{ apply Frame;[intros addr ->;exact Low|exact(f_equal(fun x=>fst x a) Mi)]. }
exists final;split;[unfold arena_pointers;rewrite(f_equal snd Mo:globals t=globals finish),(f_equal snd Mg:globals finish=globals last);exact Pf|].
split;[exact Ofn|split;[lia|rewrite(f_equal fst Mo:memory t=memory finish),(f_equal fst Mg:memory finish=memory last),Clean;exact Head]].
Qed.
End QEV.

Module QaMp.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QaG QV6.
Import Qb8w QbKp QbFO Qb0V Qb0W.
Import QEV QkP QiU Qcc.
Definition prior_heap {F}(orig s:state 64 F)(floor fp sp:word 64):=mapped s /\
exists hp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n floor<=w2n hp /\
forall a,w2n a+8<=w2n floor ->memory s a=memory orig a.
Definition prefix_program {F}(p:prog 64):=forall (orig s t:state 64 F) floor fp sp r,
prior_heap orig s floor fp sp ->evaluate(p,s)=(r,t) ->successful r ->prior_heap orig t floor fp sp.
Definition prefix_call {F} f:=forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table f vs=Some(p,(ls,rt)) ->
forall (orig s t:state 64 F) floor fp sp ret,prior_heap orig s floor fp sp ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->prior_heap orig t floor fp sp.
Lemma prefix_read {F} p:@preserves_data F p ->@prefix_program F p.
Proof.
intros Read orig s t floor fp sp r (M & hp & P & O & G & Cells) E _.
pose proof(Read _ _ _ (proj1 M) E) as Mg;split;[exact(mapped_preserved _ _ _ _ E M)|exists hp].
split;[unfold arena_pointers;rewrite(f_equal snd Mg:globals t=globals s);exact P|].
split;[exact O|split;[exact G|intros a Low;rewrite(f_equal fst Mg:memory t=memory s);apply Cells,Low]].
Qed.
Lemma prefix_seq {F} p q : @prefix_program F p -> @prefix_program F q -> @prefix_program F (Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [o u] eqn:A;destruct o;[injection E as <- <-;exact (P _ _ _ _ _ _ _ Pre A ok)|exact (Q _ _ _ _ _ _ _ (P _ _ _ _ _ _ _ Pre A Logic.I) E ok)].
Qed.
Lemma prefix_dec {F} key shape e p : @prefix_program F p -> @prefix_program F (Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Pre A ok) end.
Qed.
Lemma prefix_bind_read {F} key shape fn args p :
@prefix_call F fn -> @prefix_program F p -> @prefix_program F (DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite (proj1 (proj1 Pre)) in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
pose proof (Read _ _ _ _ L orig (set_locals ls (dec_clock s)) z hp fp cap _ Pre B) as Post.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Post A ok) end.
Qed.
Lemma prefix_while {F} g p : @prefix_program F p -> @prefix_program F (While g p).
Proof.
intros P orig s;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[|injection E as <- <-;exact Pre].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [o u] eqn:A;pose proof (evaluate_clock _ _ _ _ A) as spent;cbn [clock dec_clock set_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I)|apply (IH (clock u) ltac:(lia) u eq_refl t hp fp cap r (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I) E ok)].
Qed.
Lemma decoder_prefix_call {F}:@prefix_call F (strlit "decode_transaction").
Proof.
intros vs p ls rt L orig s t floor fp sp ret (M & hp & P & O & G & Cells) D.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn ltac:(rewrite(proj1 M);exact L)) as ->.
assert(Z:w2n(n2w 0:word 64)+8<=w2n hp) by(destruct O as(Low & _);change sourceBase with 2701131776 in Low;change(8<=w2n hp);lia).
destruct(decoder_prior_word s t hp fp sp ret (n2w 0) M P O Z D) as(final & Pf & Ofn & Grow & _).
split;[exact(mapped_preserved _ _ _ _ D M)|exists final;split;[exact Pf|split;[exact Ofn|split;[lia|]]]].
intros a Low;destruct(decoder_prior_word s t hp fp sp ret a M P O ltac:(lia) D) as(_ & _ & _ & _ & W);rewrite W;apply Cells,Low.
Qed.
Definition version_read_env:=grant(strlit "tx_is_blob")(grant(strlit "memeq")no_reads).
Lemma version_read_sound {F}:@read_env F version_read_env.
Proof.
assert(M:@preserves_call F (strlit "memeq")) by(eapply(read_only_entry no_reads (strlit "memeq") [(strlit "a",One);(strlit "b",One);(strlit "n",One)] (function_body guestFn_memeq) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity]).
assert(B:@preserves_call F (strlit "tx_is_blob")) by(eapply(read_only_entry no_reads (strlit "tx_is_blob") [(strlit "tx",One)] (function_body guestFn_tx_is_blob) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity]).
exact(grant_sound _ _ (grant_sound _ _ no_reads_sound M) B).
Qed.
Theorem versioned_prefix {F}:@prefix_program F (function_body guestFn_is_valid_versioned_hashes).
Proof.
do 7 apply prefix_dec;apply prefix_seq.
- apply prefix_while,prefix_bind_read;[apply decoder_prefix_call|apply prefix_read,(read_only_sound version_read_env version_read_sound);vm_compute;reflexivity].
- apply prefix_read,(read_only_sound no_reads no_reads_sound);reflexivity.
Qed.
End QaMp.

Module Q1F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaMp QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Definition input_count_layout {F}(s:state 64 F)(si:word 64):=exists hp fp sp pl,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.




Definition vvh_site:=match find_binding(strlit "vvh")attempt_body with Some b=>b|_=>panLang.Skip end.
Definition env_after_header_mark(p:prog 64):=match p with Seq panLang.Skip (Seq(panLang.Call(Some(Some(Global,k),None)) f _) _)=>bool_decide(k=strlit "be") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition vvh_to_header:=[binding_tail;seq_second;seq_second;seq_second].
Definition vvh_cont:=match vvh_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example count_validation_path:
unique_route [seq_second] env_after_header_mark validation_site environment_setup /\
unique_route vvh_to_header (before_call "validate_header") vvh_site validation_site /\
slot_route(strlit "si")vvh_to_header vvh_site=true /\
spine_check [seq_second;seq_second;seq_second](before_call "validate_header")(before_call "validate_header")vvh_cont=true /\
read_only no_reads (before_mark(before_call "validate_header")vvh_cont)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Q1F.

Module QaM9.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe4 QblV Qbe0 Qkp QV6 QJ Qbs Qa5 QZ Qcs QaZ.
Import QblW QbgU Qbor Qae QaM.
Import Qbrc QarY Qbda Qa9O QjD QaB QbQ QgB QbiQ Qat.
Import Qbuw.
Import QbxO Qj5 QacJ QgY Qau QaT Q2C QaA QlC Qng Qag.
Import Qb4 Qcp QbBw.
Import QGn QUa Qci QaM2.
Import Qb77 QchE Q3b Qad QgO QbP.
Import alignment.
Import Qao Qayp QdD QadT QbU QeE QZE QaG QcX Qj6 QEB Qa1.
Import Qaxo ProtectedGlobal QaW Qax Qaj QT QaM Qau.
Example header_frame_keys key:List.In key [strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key (preserves_key key 12)(function_body guestFn_header_hash)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem hash_header_call_frame {F}(s t:state 64 F) hdr dst hp fp sp st pad frontier out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "header_hash"[hdr;dst],s)=(None,t) ->
arena_pointers t hp fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n out ->memory t a=memory s a.
Proof.
intros M Ptr O Scratch Dest Ro Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Call & _ & ->).
cbn [OPT_MMAP] in Args;destruct(eval s hdr) as[v|] in Args;[|discriminate Args];rewrite Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "header_hash")=Some([(strlit "h",One);(strlit "out",One)],(function_body guestFn_header_hash,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Out:has_word entry(strlit "out")out) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_header_hash entry mid hp st pad frontier out ret M (proj1 Ptr) (proj1(proj2 O)) Scratch Out Ro Call) as(Hp & Frame).
assert(Keys:forall key,List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key)
by(intros key K;exact(full_globals_sound key _ (@preserves_key_sound F key 12) _ (header_frame_keys key K) entry mid _ (proj1 M) Call)).
destruct Ptr as(_ & Fp & Sp);destruct Scratch as(St & Pad & As & Ap & Gap & Room).
split;[split;[exact Hp|change(globals(set_locals(locals s)mid)) with(globals mid);rewrite !Keys by(simpl;auto);auto]|split].
- unfold keccak_scratch_layout;change(globals(set_locals(locals s)mid)) with(globals mid);rewrite !Keys by(simpl;auto);auto 8.
- intros a Above Low OutLow;apply(Frame(word_points_to a(memory s a)));[intros b ->;exact Low| |reflexivity].
unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [cells word_points_to];repeat split;intros b ->;lia.
Qed.
End QaM9.

Module QkX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdV QaV QcC Qcb Qdi.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
End QkX.

Module Qfs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Definition block_hash_allocation:=match find_binding(strlit "bh")attempt_body with Some p=>p|_=>panLang.Skip end.
Definition to_versioned:=[binding_tail;seq_second;binding_tail;seq_second;seq_second].
Definition compare_header_hash:=match block_hash_allocation with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition versioned_binding_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vvh")&&bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Example allocated_hash_route:
unique_route to_versioned versioned_binding_mark block_hash_allocation vvh_site /\
slot_route(strlit "si")to_versioned block_hash_allocation=true /\
spine_check [binding_tail;seq_second;seq_second] versioned_binding_mark versioned_binding_mark compare_header_hash=true /\
read_only version_read_env(before_mark versioned_binding_mark compare_header_hash)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_hash_count {F}(s:state 64 F) si:=exists hp fp sp pl st pad frontier,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\keccak_scratch_layout s st pad frontier /\
w2n frontier<=w2n si /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n frontier<=w2n(pl+n2w 40)%w /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.



Lemma layout_implies_input_count {F}(s:state 64 F) si:pre_hash_count s si ->input_count_layout s si.
Proof. intros(hp & fp & sp & pl & st & pad & fr & P & O & _ & _ & Hi & Obj & _ & Pi & Cell).
exists hp,fp,sp,pl;auto 7. Qed.
End Qfs.

Module QaDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import Qc9.
Import Qfs Qdy Qai QsZ Qiy QlA Qih.
Definition header_buffer_mark(p:prog 64):=match p with
|DecCall k One f _ (Seq (panLang.Call _ h _) _) =>bool_decide(k=strlit "bh" /\f=strlit "alloc" /\h=strlit "header_hash")|_=>false end.
Example early_buffer_exclusion:forallb(excluded_entry header_buffer_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_header_buffer {F} a b(s u:state 64 F):code s=guest_table ->excludes_site header_buffer_mark early_calls a=true ->
reached(Seq a b)s block_hash_allocation u ->exists t,evaluate(a,s)=(None,t) /\reached b t block_hash_allocation u.
Proof.
intros C Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_buffer_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem header_buffer_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached QG.entry_call s block_hash_allocation u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x block_hash_allocation u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_header_buffer first_initializer _ entry u C eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_header_buffer sha_start _ a u Ca eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_header_buffer sponge_start _ b u Cb eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
Theorem header_buffer_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start block_hash_allocation s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B Prior Saved At Cut.
eapply(paired_source_arena header_buffer_mark start s block_hash_allocation lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity].
Qed.
End QaDb.

Module QfP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Definition system_route_through(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=guest_table ->reached from s sysbody sys ->
exists t,follows_route ds from s target t /\reached target t sysbody sys.
Lemma system_route_seq ds a b target:system_body_marker(Seq a b)=false ->excludes_site system_body_marker outside_system a=true ->
system_route_through ds b target ->system_route_through(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:system_body_marker sysbody=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists; eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma system_route_bound ds key sh f args q target:outside_system f=true ->
system_route_through ds q target ->system_route_through(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ C E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ C Edge) No Tail);discriminate.
- destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma system_route_stop p:system_route_through [] p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem system_crosses_versioned:system_route_through to_versioned block_hash_allocation vvh_site.
Proof. unfold to_versioned;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]|apply system_route_bound;[reflexivity|]]. Qed.
Theorem system_crosses_validation:system_route_through vvh_to_header vvh_site validation_site.
Proof. unfold vvh_to_header;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]|apply system_route_bound;[reflexivity|]]. Qed.
End QfP.

Module QbBJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB QdD.
Import Qbx Qj6 QaM Qaj QcX.
Definition validation_buffer:=match find_binding(strlit "tmp")header_body with Some p=>p|_=>panLang.Skip end.
Definition parent_digest_suffix:=match validation_buffer with
|DecCall _ _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>panLang.Skip end.
Definition digest_compare:=match parent_digest_suffix with Seq _ (Seq q _)=>q|_=>panLang.Skip end.
Example validation_digest_checks:
framed(strlit "mark")digest_compare=true.
Proof. vm_compute;auto. Qed.
Theorem parent_digest_exit {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->
evaluate(parent_digest_suffix,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(returning_sequence (discard "header_hash"[loc "parent";loc "tmp"]) _ s t ret eq_refl Run) as(u & Hash & Rest).
destruct(hash_header_call_frame s u (loc "parent")(loc "tmp") hp fp sp st pad frontier tmp M P O Sc Tmp Fit Hash) as(Pu & Su & Words).
destruct(returning_sequence digest_compare _ u t ret eq_refl Rest) as(v & Cmp & After).
destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ v t ret eq_refl After) as(r & Release & Exit).
destruct(after_raise_guard _ _ _ _ _ _ _ Exit) as(_ & End).
apply returned_empty_locals in End;subst t.
assert(C:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(proj1 M))).
destruct(returning_local_call u v (Some(strlit "eq")) (strlit "memeq") _ Cmp) as(pc & ls & sh & val & mid & (vs & _ & L & _) & Eval & Frame & _).
rewrite C in L.
pose proof(version_read_sound (strlit "memeq") eq_refl vs pc ls sh L (set_locals ls(dec_clock u)) mid _ C Eval) as Data.
assert(Same:memory_globals v=memory_globals u) by(exact(eq_trans(f_equal (@memory_globals F) Frame) Data)).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite(framed_sound _ _ validation_digest_checks _ _ _ Cmp Logic.I),(proj1(discard_done _ _ _ _ Hash));exact Mark).
destruct(release_mark_effect _ _ mark (eq_trans(evaluate_code_invariant _ _ _ _ Cmp)C) Mv Release) as(_ & Mem & Gr).
pose proof(f_equal fst Same) as Vm;pose proof(f_equal snd Same) as Vg;change(memory v=memory u) in Vm;change(globals v=globals u) in Vg.
destruct Pu as(_ & Fp & Sp);destruct Su as(St & Pad & Geom).
split;[unfold arena_pointers;change(globals(empty_locals r)) with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto|split].
- unfold keccak_scratch_layout;change(globals(empty_locals r)) with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto.
- intros a A B D;change(memory r a=memory s a);rewrite Mem,Vm;auto.
Qed.
End QbBJ.

Module QdaN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB QdD.
Import Qbx Qj6 QaM Qaj QcX.
Import QbBJ.
Definition empty_digest_suffix:=match validation_buffer with DecCall _ _ _ _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition empty_compare:=match empty_digest_suffix with Seq c _=>c|_=>panLang.Skip end.
Lemma release_raise_guard_skipped {F} g p eid arg (s t:state 64 F):
evaluate(If g (Seq p (Raise eid arg)) panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];destruct(eval s g) as[[[w]| |]|];try discriminate.
destruct(negb _);[intro Run;destruct(seq_done _ _ _ _ Run) as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn [evaluate_body] in Bad;destruct(FLOOKUP _ _),(eval u arg);try discriminate Bad;destruct(_ && _)%bool;discriminate Bad|rewrite (evaluate_eqn panLang.Skip);intro E;injection E as <-;reflexivity].
Qed.
Lemma returning_release_guard {F} g eid arg tail (s t:state 64 F) ret:
evaluate(Seq(If g (Seq(discard "heap_release"[loc "mark"])(Raise eid arg)) panLang.Skip) tail,s)=(Some(panSem.Return ret),t) ->
evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite (evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s)) as[[res|] u] eqn:B.
- injection E as -> ->;rewrite (evaluate_eqn(If _ _ _)) in B;cbn [evaluate_body] in B.
destruct(eval s g) as[[[w]| |]|];try discriminate B.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in B;discriminate B].
destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl B) as(z & _ & Bad).
rewrite evaluate_eqn in Bad;cbn [evaluate_body] in Bad;destruct(FLOOKUP _ _),(eval z arg);try discriminate Bad;destruct(_ && _)%bool;discriminate Bad.
- apply release_raise_guard_skipped in B;subst;exact E.
Qed.
Theorem empty_comparison_exit {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->
evaluate(empty_digest_suffix,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(returning_sequence empty_compare _ s t ret eq_refl Run) as(u & Cmp & Rest).
pose proof(returning_release_guard _ _ _ parent_digest_suffix u t ret Rest) as Tail.
destruct(returning_local_call s u (Some(strlit "eq")) (strlit "memeq") _ Cmp) as(pc & ls & sh & val & mid & (vs & _ & L & _) & Eval & Frame & Loc).
rewrite(proj1 M) in L.
pose proof(version_read_sound (strlit "memeq") eq_refl vs pc ls sh L (set_locals ls(dec_clock s)) mid _ (proj1 M) Eval) as Data.
assert(Same:memory_globals u=memory_globals s) by(exact(eq_trans(f_equal (@memory_globals F) Frame) Data)).
pose proof(f_equal fst Same) as Mem;pose proof(f_equal snd Same) as Gr;change(memory u=memory s) in Mem;change(globals u=globals s) in Gr.
destruct(parent_digest_exit u t hp fp sp st pad frontier tmp mark ret (mapped_preserved _ _ _ _ Cmp M) ltac:(unfold arena_pointers;rewrite Gr;exact P) O ltac:(unfold keccak_scratch_layout;rewrite Gr;exact Sc) ltac:(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Tmp) ltac:(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Mark) Fit Tail) as(A & B & W).
split;[exact A|split;[exact B|intros;rewrite W by assumption;rewrite Mem;reflexivity]].
Qed.
End QdaN.

Module QbKr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB.
Import Qbx Qj6 QaM Qaj QcX.
Import QbBJ QdaN Qa8 QGC QaB QZE QeE QsM QaG QadT QdD QaC.
Definition validation_writes:=match validation_buffer with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition empty_hash_op:prog 64:=discard "keccak256"[loc "tmp";Const(n2w 1);Op asm.Add [loc "tmp";Const(n2w 32)]].
Definition buffer_globals:=List.map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Example empty_hash_keys key:List.In key buffer_globals -> call_global_check key (preserves_key key 8) empty_hash_op=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Theorem validation_buffer_frame {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "tmp")tmp ->has_word s(strlit "mark")mark ->w2n tmp+64<=dimword 64 ->
evaluate(validation_writes,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(seq_return_after _ _ s t ret (fun a b v R=>byte_assign_exit (StoreByte(loc "tmp")(Const(n2w 192))) eq_refl a b _ R) Run) as(u & Store & Rest).
destruct(returning_sequence empty_hash_op empty_digest_suffix u t ret eq_refl Rest) as(v & Hash & Tail).
destruct(byte_write_range (loc "tmp") _ s u tmp (w2n tmp) 1 Tmp ltac:(lia) Store) as(Lu & Gu & Byte).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Store M).
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Hash Mu).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals s)key)
by(intros key K;rewrite(full_globals_sound key _ (@QaW.preserves_key_sound F key 8) empty_hash_op (empty_hash_keys key K) u v _ (proj1 Mu) Hash),Gu;reflexivity).
assert(Pv:arena_pointers v hp fp sp) by(unfold arena_pointers;rewrite !Keys by(simpl;auto);exact P).
assert(Sv:keccak_scratch_layout v st pad frontier) by(unfold keccak_scratch_layout;rewrite !Keys by(simpl;auto 6);exact Sc).
assert(Lv:locals v=locals s) by(exact(eq_trans(discard_call_locals _ _ _ _ Hash) Lu)).
destruct(empty_comparison_exit v t hp fp sp st pad frontier tmp mark ret Mv Pv O Sv ltac:(unfold has_word;rewrite Lv;exact Tmp) ltac:(unfold has_word;rewrite Lv;exact Mark) ltac:(lia) Tail) as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low Old;rewrite W by assumption.
transitivity(memory u a);[|apply Byte;left;exact Old].
destruct Sc as(St & Pad & As & Ap & Gap & Room).
set(out:=(tmp+n2w 32)%w).
assert(Pos:w2n out=w2n tmp+32) by(unfold out;apply frame_slot_offset;lia).
assert(Tu:has_word u(strlit "tmp")tmp) by(unfold has_word;rewrite Lu;exact Tmp).
apply(hash_call_word_length u v (loc "tmp")(Const(n2w 1))(Op asm.Add [loc "tmp";Const(n2w 32)]) st pad out 1 (proj1 Mu) ltac:(rewrite Gu;exact St) ltac:(rewrite Gu;exact Pad) (increment_eval _ _ _ _ Tu) eq_refl ltac:(vm_compute;reflexivity) As Ap ltac:(pose proof(w2n_lt pad);lia) ltac:(pose proof(w2n_lt frontier);lia) ltac:(lia) Hash (word_points_to a(memory u a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [cells word_points_to];repeat split;intros b ->;lia.
- reflexivity.
Qed.
End QbKr.

Module QbO1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB QdD.
Import Qbx Qj6 QaM Qaj QcX.
Import QbBJ QbKr Qes Qao Qat Qad Qayp QaP.
Definition validation_mark:=match find_binding(strlit "mark")header_body with Some p=>p|_=>panLang.Skip end.
Theorem marked_validation_frame {F}(s t:state 64 F) hp fp sp st pad frontier ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->keccak_scratch_layout s st pad frontier ->
evaluate(validation_mark,s)=(Some(panSem.Return ret),t) ->
arena_pointers t hp fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Sc Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark (proj1 P) Read) as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & alloc & ps & sh & val & mid & end_ & Args & Find & Allocate & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;change(code marked) with(code s) in Find;rewrite(proj1 M) in Find.
destruct(alloc_array_call _ _ _ _ (dec_clock marked) mid hp fp sp val (proj1 M) P O Find Allocate) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
assert(Mb:mapped b) by exact(mapped_preserved _ (set_locals ps(dec_clock marked)) _ _ Allocate M).
assert(Tmp:has_word b(strlit "tmp")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mark:has_word b(strlit "mark")hp) by(unfold b,marked,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Sb:keccak_scratch_layout b st pad frontier).
{ destruct Sc as(St & Pad & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(QaW.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ Find (set_locals ps(dec_clock marked)) mid _ (proj1 M) Allocate);exact St
|rewrite(QaW.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ Find (set_locals ps(dec_clock marked)) mid _ (proj1 M) Allocate);exact Pad]. }
set(next:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n next) in Fit.
destruct(validation_buffer_frame b end_ next fp sp st pad frontier hp hp ret Mb Pm Om Sb Tmp Mark ltac:(pose proof(w2n_lt next);lia) Tail) as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low;change(memory end_ a=memory s a);rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbO1.

Module Q2u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB QdD.
Import Qbx Qj6 QaM Qaj QcX.
Import QbBJ QbKr Qes Qao Qat Qad Qayp QaP.
Import QdK QeT Qaf Qac Qjg QbO1.
Definition division_writer f:=bool_decide(f=strlit "u256_to_digits") || bool_decide(f=strlit "digits_divmod").
Definition fee_primitive(p:prog 64):=match p with panLang.Primitive _ _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma primitive_frame_control {F} root(start:state 64 F) P p:fee_primitive p=true ->normal_frame root start P p.
Proof. destruct p;try discriminate;intros _ s t r R E Good Init;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
try solve[injection E as <- <-;exact Init];destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;exact Init. Qed.
Fixpoint fees_checked (depth:nat)(f:mlstring):bool:=
if division_writer f || bool_decide(f=strlit "trap_with") then true else match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>checked_frame_control fee_primitive (fees_checked d)p|None=>false end end.
Definition digest_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "mark") && bool_decide(f=strlit "heap_mark")|_=>false end.


Lemma fees_checked_sound {F} root(start:state 64 F) P d:
code start=guest_table ->returning_frame_calls root start P division_writer ->returning_frame_calls root start P (fees_checked d).
Proof.
intros C Writes;induction d as[|d IH];intros f vs p ls rt Safe L;cbn [fees_checked] in Safe;
destruct(division_writer f || bool_decide(f=strlit "trap_with")) eqn:Leaf.
1,3:apply Bool.orb_true_iff in Leaf as[W|T];[exact(Writes _ _ _ _ _ W L)|apply bool_decide_spec in T;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _ (trap_excludes_return _ _ _ Run))].
- discriminate Safe.
- destruct(FLOOKUP guest_table f) as[[args [b sh]]|] eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(checked_normal_frame_control root start P C fee_primitive (fees_checked d) IH (primitive_frame_control root start P) b Safe s t _ R Run Logic.I).
Qed.
End Q2u.

Module Qb0X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB QdD.
Import Qbx Qj6 QaM Qaj QcX.
Import QbBJ QbKr Qes Qao Qat Qad Qayp QaP.
Import QdK QeT Qaf Qac Qjg QbO1.
Import Q2u.
Lemma fee_prefix_frame {F} (root:prog 64)(start:state 64 F) P:
code start=guest_table ->returning_frame_calls root start P division_writer ->
forall target u p s,caller_path digest_mark target u p s ->
reached root start p s ->checked_frame_control fee_primitive (fees_checked 9)(before_mark digest_mark p)=true ->
P(state_frame s) ->P(state_frame u).
Proof.
intros C Writers target u p s Path;induction Path;intros Reach Safe Initial;[exact Initial| | |].
- apply IHPath;[eapply reached_child;[exact Reach|eapply dec_run;eassumption]| |exact Initial].
cbn [before_mark] in Safe;rewrite H in Safe;exact Safe.
- cbn [before_mark] in Safe;rewrite H in Safe;cbn [checked_frame_control fee_primitive] in Safe;apply andb_true_iff in Safe as(A & B).
apply IHPath;[eapply reached_child;[exact Reach|eapply seq_right_run;eassumption]|exact B|].
eapply(checked_normal_frame_control root start P C fee_primitive (fees_checked 9) (fees_checked_sound root start P 9 C Writers)(primitive_frame_control root start P) a A s mid None);[eapply reached_child;[exact Reach|apply seq_left_run]|exact H0|exact Logic.I|exact Initial].
- cbn [before_mark] in Safe;rewrite H in Safe;cbn [checked_frame_control fee_primitive] in Safe;apply andb_true_iff in Safe as(A & B).
apply IHPath;[eapply reached_child;[exact Reach|eapply continuation_run;eassumption]|exact B|].
destruct H0 as(vs & Args & L & Cl);pose proof(path_code _ _ C _ _ Reach) as Code;rewrite Code in L.
eapply(fees_checked_sound root start P 9 C Writers f vs pc ls rt A L (set_locals ls(dec_clock s)) mid v);[eapply reached_child;[exact Reach|eapply bound_run with (rt:=rt);exists vs;rewrite Code;repeat split;assumption]|exact H1|exact Initial].
Qed.
Example installed_header_fee_prefix:
prefix_target digest_mark [] header_body=Some validation_mark /\
checked_frame_control fee_primitive (fees_checked 9)(before_mark digest_mark header_body)=true.
Proof. vm_compute;auto. Qed.
End Qb0X.

Module Qb0Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB QdD.
Import Qbx Qj6 QaM Qaj QcX.
Import QbBJ QbKr Qes Qao Qat Qad Qayp QaP.
Import QdK QeT Qaf Qac Qjg QbO1.
Import Q2u.
Import Qb0X Qfs.
Import ProtectedGlobal QaW.
Lemma versioned_keccak_slots key:List.In key [strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key (preserves_key key 14)(function_body guestFn_is_valid_versioned_hashes)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
End Qb0Y.

Module Qgl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal Qap Qfs QaDb QfP QcN Qai QsZ QaP Qb0Y.
Theorem system_versioned_table_frame_with_route {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start vvh_site t /\reached block_hash_allocation s vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys (floor & Ptr & Low & Cap) Tab Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(system_crosses_versioned F s sys (proj1 Ms) Sys)as(t & Path & End).
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ Sys);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(QaW.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(QaW.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om].
- split.
+ exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+ split;[exact Si|split;[exact Keep|]].
apply(sponge_block_table_frame s t hdr hdr Tab (N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Ms To));exact(eq_sym(proj2 Ms))|exact Keep].
rewrite Gt;transitivity(FLOOKUP(globals b)(strlit "bs")).
* exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(discard "header_hash"[loc "hdr";loc "bh"],b)(proj1 Mb) eq_refl _ _ Hash).
* change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
exact(QaW.preserves_key_sound (strlit "bs") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run).
Qed.

Theorem system_versioned_table_frame {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(system_versioned_table_frame_with_route start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)
as(t & Reach & _ & Path & Arenas & Credit & Si & Keep & Table).
exists t;exact(conj Reach(conj Path(conj Arenas(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem system_versioned_table {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(system_versioned_table_frame start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qgl.

Module Qgm.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfP QcN.
Theorem system_validation_table_frame_with_route {F}(start b sys:state 64 F)hdr:
mapped start ->reached QG.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached QG.entry_call start validation_site s /\reached vvh_site b validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\sponge_block_table s hdr.
Proof.
intros M V Sys (hp & fp & sp & Ptr & Order) (floor & Hp & Low & High) Table;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(system_crosses_validation F b sys (proj1 Mb) Sys)as(s & Steps & End).
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|split;[intros;rewrite Mem;apply Cells;lia|]].
apply(sponge_block_table_frame b s hdr hdr Table (N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Mb To));exact(eq_sym(proj2 Mb))|intros;rewrite Mem;apply Cells;lia].
rewrite Gl;exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(function_body guestFn_is_valid_versioned_hashes,entry)(proj1 Mb) eq_refl _ _ Run).
Qed.

Theorem system_validation_table_frame {F}(start b sys:state 64 F)hdr:
mapped start ->reached QG.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached QG.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\sponge_block_table s hdr.
Proof.
intros M V Sys Arenas Floor Tab.
destruct(system_validation_table_frame_with_route start b sys hdr M V Sys Arenas Floor Tab)
as(s & Reach & _ & Path & A & Credit & Si & Keep & Table).
exists s;exact(conj Reach(conj Path(conj A(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem system_validation_table {F}(start b sys:state 64 F)hdr:
mapped start ->reached QG.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached QG.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr.
Proof.
intros M V Sys A Floor Tab.
destruct(system_validation_table_frame start b sys hdr M V Sys A Floor Tab)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qgm.

Module Qgp.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Theorem initialized_system_validation_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists s hdr,reached QG.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_validated_header_return input ctxt s0 k sys D Sys)as(h & hdr & ret & fin & Bind & At & End & Floor & Produce).
specialize(Produce lower Cut Prior Saved).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(reached(Seq panLang.Skip block_hash_allocation)out (function_body guestFn_process_unchecked_system_transaction)sys)in End.
destruct(system_scan_sequence panLang.Skip block_hash_allocation out sys eq_refl eq_refl (proj1(path_mapped _ _ _ _ M At)) End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(system_versioned_table start out sys hdr lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit) Next Floor Produce Prior Saved Cut)as(v & Visit & Rest & Av & Fv & Tv).
destruct(system_validation_table start v sys hdr M Visit Rest Av Fv Tv)as(last & Reach & Tail & A & F & T).
exists last,hdr;auto 8.
Qed.
End Qgp.

Module QCu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf Qgt Qag Qcc Qnd Qjg Qlx QU Qgu QbV.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qo7.
Import Qchn Qaa Qvt QZ QalM.






Section Workspace.
Context {F:Type} (root:prog 64) (start:state 64 F) (ws:N).






End Workspace.
End QCu.

Module Qcia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB QdD.
Import Qbx Qj6 QaM Qaj QcX.
Import QbBJ Qes Qao Qat Qad Qayp QaP.
Import QdK QeT Qac Qjg QbO1.
Import Q2u.
Import Qb0X Qfs.
Import QCu Qaf QbKr.


Example digit_writer_keys f key:division_writer f=true ->List.In key buffer_globals ->preserves_key key 9 f=true.
Proof. unfold division_writer;intros A K;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst;
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
End Qcia.

Module QsO.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QwO Qbu Qb7 Qwq Qem QaL QbU Qax QbV.

Import Qwl Qdd QdF Qbb Qap Qab QcI QaN.
Import QdZ QamI QcT.
Theorem state_init_after_digits {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs ws,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals t)workspace_key=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Proof.
intros M Base Zero Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_record_digit_workspace start u block_creation M Base Zero eq_refl Visit)as(ws & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(run_keeps_key _ _ workspace_table_checked (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) eq_refl _ _ Init);cbn [snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
End QsO.

Module Qc2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdd.
Import QcN QsO QhN QcT QdZ Qbr QaV QdV Qbm QaA.
Definition block_after_digits {F}(s:state 64 F):=exists bs ws,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)workspace_key=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Theorem initialized_block_after_digits input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->block_after_digits st.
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
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_digits start _ _ _ M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) E Run).
Qed.
Example validation_after_init_checked:
forallb(cut_entry tail_marker (before_call "validate_header") safe_before_init)(functions guestAst)=true /\
before_cut tail_marker (before_call "validate_header") safe_before_init QG.entry_call=true /\
before_cut tail_marker (before_call "validate_header") safe_before_init validation_site=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_validator_after_digits input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start validation_site s ->block_after_digits s.
Proof.
intros D start Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Reach)as(bs & ws & B & W & Room).
pose proof(path_code _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B|].
split;[rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qc2.

Module QcLI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN.
Lemma sponge_block_table_owner_frame {F}(s t:state 64 F)(bs hp next:word 64):
sponge_block_table s hp ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(owner & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Ptr Grow G Dom Mem;rewrite Ptr in B;injection B as <-.
exists bs,tab;split;[rewrite G;exact Ptr|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcLI.

Module Qgi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qaxo QEB QdD.
Import Qbx Qj6 QaM Qaj QcX.
Import QbBJ Qes Qao Qat Qad Qayp QaP.
Import QdK QeT Qac Qjg QbO1.
Import Q2u.
Import Qfs.
Import Qaf QbKr.
Import Qcia Qc2 QcLI QcN Qap QkX Qah Qb0X QCu.
Definition header_digit_words {F}(s:state 64 F)(ws:word 64):=forall f (vs:list(panSem.v 64)) pc ls sh,division_writer f=true ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->forall u v rv,reached header_body s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->
forall a,w2n ws+640<=w2n a ->memory v a=memory u a.


Theorem returning_validation_words {F}(s t:state 64 F)(hdr:word 64) ws hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
header_digit_words s ws ->evaluate(header_body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hdr)(globals t) /\forall a,w2n ws+640<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Proof.
intros M Ptr Order Floor S Writes Run.
set(I:=fun u:state 64 F=>arena_pointers u hp fp sp /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=w2n hdr ->memory u a=memory s a).
assert(Writers:returning_frame_calls header_body s I division_writer).
{ intros f vs pc ls sh H L u v val R E (P & Sc & Old).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(QaW.preserves_key_sound key 9 f (digit_writer_keys f key H K) vs pc ls sh L u v _ (path_code _ _ (proj1 M) _ _ R) E)).
unfold I,arena_pointers,keccak_scratch_layout in *;change(globals(state_frame v)) with(globals v).
rewrite !Keys by(simpl;auto 6);split;[exact P|split;[exact Sc|]].
intros a Low High;change(memory v a=memory s a);rewrite(Writes _ _ _ _ _ H L _ _ _ R E a ltac:(lia));exact(Old _ Low High). }
destruct installed_header_fee_prefix as(Route & Check).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ (reached_root header_body s) Run)as(u & last & Path & Reach & _ & End).
destruct(fee_prefix_frame header_body s I (proj1 M) Writers _ _ _ _ Path (reached_root _ _) Check ltac:(unfold I;auto 6))as(Pu & Su & Old).
destruct(marked_validation_frame u last hp fp sp _ _ _ ret (path_mapped _ _ _ _ M Reach) Pu Order Su End)as(Pl & Sc & Keep).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End)as(z & Body & Data);rewrite Run in Body;injection Body as <-.
pose proof(f_equal snd Data)as G;change(globals t=globals last)in G.
pose proof(f_equal fst Data)as Mem;change(memory t=memory last)in Mem.
split;[exists hp;rewrite G;split;[exact(proj1 Pl)|split;[exact Floor|exact(proj1(proj2 Order))]]|].
intros a A Above U;rewrite Mem,Keep by lia;exact(Old a A U).
Qed.
Theorem returning_validation_table {F}(s t:state 64 F)hdr bs ws hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n ws+640<=w2n bs ->sponge_block_table s hdr ->
header_digit_words s ws ->evaluate(header_body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros M Ptr Order Floor S B Room Tab Writes Run.
destruct(returning_validation_words s t hdr ws hp fp sp ret M Ptr Order Floor S Writes Run)as(H & Keep).
split;[exact H|apply(sponge_block_table_owner_frame s t bs hdr hdr Tab B (N.le_refl _))].
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(header_body,s)(proj1 M) eq_refl _ _ Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct Tab as(bs' & tab & B' & Slot & Base & _);rewrite B in B';injection B' as <-.
intros a A U;apply Keep;lia.
Qed.
End Qgi.

Module QfX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import Qc9.
Import QaA Qfs Qdy Qai QsZ Qiy QlA Qih.
Definition header_validation_mark:=before_call "validate_header".
Example early_validation_exclusion:forallb(excluded_entry header_validation_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_header_validation {F} a b(s u:state 64 F):code s=guest_table ->header_validation_mark(Seq a b)=false ->excludes_site header_validation_mark early_calls a=true ->
reached(Seq a b)s validation_site u ->exists t,evaluate(a,s)=(None,t) /\reached b t validation_site u.
Proof.
intros C Off Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[rewrite Eq in Off;discriminate Off|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_validation_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem header_validation_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached QG.entry_call s validation_site u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x validation_site u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_header_validation first_initializer _ entry u C eq_refl eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_header_validation sha_start _ a u Ca eq_refl eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_header_validation sponge_start _ b u Cb eq_refl eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End QfX.

Module QdaO.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Import Qgp Qgi Qc2 QfX QcT Qau.
Theorem initialized_block_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists en out hdr ws,reached QG.entry_call start header_body en /\FLOOKUP(globals en)workspace_key=Some(ValWord ws) /\
reached QG.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
(header_digit_words en ws ->allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr).
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_system_validation_table input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & Visit & Next & (hp & fp & sp & P & O) & (floor & Ptr & Low & High) & T).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(initialized_validator_after_digits input ctxt s0 k s D Visit)as(bs & ws & B & W & Room).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
eexists en,_,hdr,ws;split;[exact At|split;[exact W|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
intro Words;exact(returning_validation_table en mid hdr bs ws hp fp sp rv Ms P O Low Sc B Room T Words Body).
Qed.
End QdaO.

Module QAY.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.



















Definition scan_digit_address:=match digits_step with Seq(If(Cmp _ (panLang.Load _ a) _) _ _) _=>a|_=>Const(n2w 0) end.
End QAY.

Module QCp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN QU QaM Qag Qgt Quy QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition lower_frame {F} key limit p:=forall(s t:state 64 F) base r,
mapped s ->has_word s key base ->w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.

Fixpoint lower_check key (leaf:prog 64->bool) (pure:mlstring->bool) (p:prog 64) :=
if leaf p then true else match p with
| Seq h t=>framed key h && lower_check key leaf pure h && lower_check key leaf pure t
| If _ a b=>lower_check key leaf pure a && lower_check key leaf pure b
| Dec k _ _ t=>negb(bool_decide(key=k)) && lower_check key leaf pure t
| DecCall k _ f _ t=>negb(bool_decide(key=k)) && pure f && lower_check key leaf pure t
| _=>false end.

Lemma lower_check_sound {F} key limit leaf pure :
(forall p,leaf p=true ->@lower_frame F key limit p) ->
@read_env F pure -> forall p,lower_check key leaf pure p=true ->@lower_frame F key limit p.
Proof.
intros Leaf Pure p;induction p;intro Q;cbn [lower_check] in Q;
match type of Q with context [if leaf ?x then _ else _] =>
destruct(leaf x) eqn:B;[exact(Leaf _ B)|] end;try discriminate Q.
all:intros st t base r M K Room E a Low;apply andb_true_iff in Q as (First & Last);
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;reflexivity];match type of E with context [if ?b then _ else _]=>destruct b end;[|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:Sub;injection E as <- <-.
apply Bool.negb_true_iff in First;assert(Ne:key<>m) by (intro Eq;assert(Bb:bool_decide(key=m)=true) by (apply bool_decide_spec;exact Eq);congruence).
match type of Sub with evaluate(_,?entry)=_=>eapply(IHp Last entry _ base _ M ltac:(unfold has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K) Room Sub _ Low) end.
- apply andb_true_iff in First as (Slot & Head).
destruct(evaluate(p1,st)) as [o u] eqn:H.
pose proof(IHp1 Head _ _ _ _ M K Room H a Low) as Mem.
destruct o;[injection E as <- <-;exact Mem|].
rewrite(IHp2 Last u t base _ (mapped_preserved _ _ _ _ H M) ltac:(unfold has_word;rewrite(framed_sound _ _ Slot _ _ _ H Logic.I);exact K) Room E a Low);exact Mem.
- destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- apply andb_true_iff in First as (Diff & Ok).
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [o u] eqn:H.
pose proof(Pure _ Ok _ _ _ _ L (set_locals ls(dec_clock st)) _ _ (proj1 M) H) as Data.
assert(Mem:memory u=memory st) by exact(f_equal fst Data).
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;apply equal_f;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;apply equal_f;exact Mem].
destruct(evaluate(p,_)) as [o vstate] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?entry)=_=>set(child:=entry) in * end.
apply Bool.negb_true_iff in Diff;assert(Ne:key<>m) by (intro Eq;assert(Bb:bool_decide(key=m)=true) by (apply bool_decide_spec;exact Eq);congruence).
change(memory vstate a=memory st a);rewrite(IHp Last child vstate base _ (mapped_preserved _ _ _ _ H M) ltac:(unfold child,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K) Room T a Low);apply equal_f;exact Mem.
Qed.
End QCp.

Module QCQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaM Qag Qgt Quy QQ QCp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition pt:=strlit "pt".
Definition infinity_call:prog 64:=Call (Some(None,None)) (strlit "ec_set_infinity") [Var Local pt].
Lemma infinity_call_frame {F}:@lower_frame F pt 95 infinity_call.
Proof.
intros s t base r M K Room E a Low.
unfold infinity_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval] in E.
unfold has_word in K;rewrite K in E;cbn [option.OPTION_BIND] in E.
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
assert(D:FLOOKUP guest_table(strlit "ec_set_infinity")=Some([(pt,One)],(function_body guestFn_ec_set_infinity,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite D in L.
match type of L with (if ?test then _ else _)=_=>destruct test eqn:Shapes end.
2:discriminate L.
injection L as <- <- <-.
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(_, _)) as [o u] eqn:H.
match type of H with evaluate(_,?entry)=_=>set(child:=entry) in * end.
assert(P:has_word child pt base) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(point_initialiser_frame _ child u base o (or_introl eq_refl) M P ltac:(lia) H a Low) as Keep.
destruct o as [res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Definition is_infinity_call (p:prog 64):=match p with
|Call(Some(None,None)) f [Var Local k]=>bool_decide(f=strlit "ec_set_infinity") && bool_decide(k=pt)
|_=>false end.
Lemma is_infinity_call_spec p:is_infinity_call p=true ->p=infinity_call.
Proof.
destruct p;cbn [is_infinity_call];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x [|y ys]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Definition point_leaf (p:prog 64):bool :=
stores_at_offsets pt 95 p || (is_infinity_call p || arithmetic_body(arithmetic_function 5)p).
Lemma point_leaf_sound {F} p:point_leaf p=true ->@lower_frame F pt 95 p.
Proof.
unfold point_leaf;intros H;apply Bool.orb_true_iff in H as [Stores|Other].
- exact(stores_at_offsets_preserve_below pt 95 p Stores).
- apply Bool.orb_true_iff in Other as [I|Pure].
+ apply is_infinity_call_spec in I;subst p;apply infinity_call_frame.
+ intros s t base r M K Room E a Low.
exact(f_equal (fun x=>fst x a) (arithmetic_body_sound _ (@arithmetic_functions_sound F 5) _ Pure _ _ _ (proj1 M) E)).
Qed.
Theorem ec_double_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_double).
Proof.
apply(lower_check_sound pt 95 point_leaf (arithmetic_function 5) (@point_leaf_sound F) (@arithmetic_functions_sound F 5)).
vm_compute;reflexivity.
Qed.
End QCQ.

Module Qtu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaM Qag Qgt Quy QQ QCp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QCQ.
Definition point_call_contract {F} f :=
forall (base:word 64) vs body ls sh,lookup_code guest_table f (ValWord base::vs)=Some(body,(ls,sh)) ->
FLOOKUP ls pt=Some(ValWord base) /\ @lower_frame F pt 95 body.
Lemma forwarded_point {F} key f es : @point_call_contract F f ->
@lower_frame F key 95 (Call(Some(None,None))f (Var Local key::es)).
Proof.
intros Fn s t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval] in E;unfold has_word in K;rewrite K in E.
cbn [option.OPTION_BIND] in E;destruct(OPT_MMAP(eval s) es) as [vs|];[|injection E as <- <-;reflexivity].
cbn [option.OPTION_BIND] in E;rewrite(proj1 M) in E.
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:H;destruct(Fn _ _ _ _ _ L) as (Ptr & Frame).
pose proof(Frame (set_locals ls(dec_clock s)) u base o M Ptr Room H a Low) as Keep.
destruct o as [res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Lemma point_dispatch f params (b:prog 64) rt:
FLOOKUP guest_table f=Some(params,(b,rt)) ->forall (vs:list(v 64)) body ls sh,
lookup_code guest_table f vs=Some(body,(ls,sh)) ->
body=b /\ ls=(FEMPTY |++ list.ZIP (List.map fst params,vs)).
Proof.
intros D vs body ls sh L;unfold lookup_code in L;rewrite D in L.
match type of L with (if ?test then _ else _)=_=>destruct test end;[injection L as <- <- <-;auto|discriminate].
Qed.
Definition second_stage_point f:=bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_set_affine").
Lemma second_stage_contract {F} f:second_stage_point f=true ->@point_call_contract F f.
Proof.
intros Ok base vs body ls sh L;apply Bool.orb_true_iff in Ok as [Double|Affine].
- apply bool_decide_spec in Double;subst f.
assert(D:FLOOKUP guest_table(strlit "ec_double")=Some([(pt,One)],(function_body guestFn_ec_double,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->).
split;[destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|apply ec_double_frame].
- apply bool_decide_spec in Affine;subst f.
set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP guest_table(strlit "ec_set_affine")=Some([(pt,One);(strlit "x",wide);(strlit "y",wide)],(function_body guestFn_ec_set_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->).
split.
+ destruct vs as [|v [|w rest]];cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply (point_initialiser_frame _ _ _ _ _ (or_intror eq_refl));eassumption || lia.
Qed.

Definition forwarded_call (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::es)=>bool_decide(k=pt) && second_stage_point f
|_=>false end.
Lemma forwarded_call_sound {F} p:forwarded_call p=true ->@lower_frame F pt 95 p.
Proof.
destruct p;cbn [forwarded_call];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point,second_stage_contract,Ok.
Qed.
Definition affine_leaf p:=point_leaf p || forwarded_call p.
Lemma affine_leaf_sound {F} p:affine_leaf p=true ->@lower_frame F pt 95 p.
Proof. intro H;apply Bool.orb_true_iff in H as [A|B];[apply point_leaf_sound,A|apply forwarded_call_sound,B]. Qed.
Theorem ec_add_affine_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_add_affine).
Proof.
apply(lower_check_sound pt 95 affine_leaf (arithmetic_function 5) (@affine_leaf_sound F) (@arithmetic_functions_sound F 5)).
vm_compute;reflexivity.
Qed.
Theorem ec_to_affine_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_to_affine).
Proof.
apply(lower_check_sound pt 95 affine_leaf (arithmetic_function 7) (@affine_leaf_sound F) (@arithmetic_functions_sound F 7)).
vm_compute;reflexivity.
Qed.
End Qtu.

Module QAL.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Definition order_header:=Seq pack_digits scan_pair.



Definition workspace_address (off:N):exp 64:=Op asm.Add[Var Global(strlit "u256_ws");Const(n2w off)].
Lemma workspace_address_eval {F} (s:state 64 F) ws off:
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->
eval s(workspace_address off)=Some(ValWord(ws+n2w off)%w).
Proof.
intros W;cbn [workspace_address eval OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w));rewrite(proj1 lemmas.WORD_ADD_0);reflexivity.
Qed.
End QAL.

Module QAZ.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import QAY Qag Qcc QaM QsE.
Import lemmas.
Definition digit_slot(base:word 64)(i:N):=(base+n2w(8*i))%w.
Lemma scan_digit_at {F}(s:state 64 F) base i:
i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w(i+1)) ->
eval s scan_digit_address=Some(ValWord(digit_slot base i)).
Proof.
intros B P Num;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7) by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
cbn [scan_digit_address digits_step function_body guestFn_digits_len body eval OPT_MMAP];rewrite P,Num;reflexivity.
Qed.
Lemma positive_digit_step {F}(s:state 64 F) base i w:
i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w(i+1)) ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(digits_step,s)=(Some(panSem.Return(ValWord(n2w(i+1)))),empty_locals s).
Proof.
intros B P Num Dom Cell Nz;pose proof(scan_digit_at s base i B P Num) as A.
assert(Read:eval s(panLang.Load One scan_digit_address)=Some(ValWord w)).
{ cbn [eval];rewrite A;cbn [ValWord is_wf_shape];unfold mem_load;cbn [mem_load_f ValWord];destruct(classical_dec (pred_set.IN (digit_slot base i) (memaddrs s))) as[In|Out];[rewrite Cell;reflexivity|contradiction]. }
change digits_step with (Seq(If(Cmp asm.NotEqual (panLang.Load One scan_digit_address)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))Skip)(subtract_one(strlit "n"))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert(Test:eval s(Cmp asm.NotEqual (panLang.Load One scan_digit_address)(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ remember(panLang.Load One scan_digit_address) as expr in Read |- *;cbn [eval];rewrite Read;cbn [ValWord asm.word_cmp];rewrite bool_decide_eq_false_2 by exact Nz;reflexivity. }
rewrite Test,(evaluate_eqn(panLang.Return _));cbn [evaluate_body eval];rewrite Num;reflexivity.
Qed.
Definition digit_loop:=While(positive_guard(strlit "n"))digits_step.
Lemma scan_cannot_pass_digit {F}(s t:state 64 F) base i w n r:
code s=guest_table ->i<8 ->i<w2n n ->has_word s(strlit "p")base ->has_word s(strlit "n")n ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(digit_loop,s)=(r,t) -> (r=None \/exists v,r=Some(panSem.Return v)) ->
exists k,r=Some(panSem.Return(ValWord k)) /\i<w2n k.
Proof.
remember(clock s) as c;revert s n Heqc;induction c as[c IH] using(well_founded_induction N.lt_wf_0).
intros s n -> C B Above P Num Dom Cell Nz E OK.
assert(G:eval s(positive_guard(strlit "n"))=Some(ValWord(n2w 1))).
{ cbn [positive_guard eval];rewrite Num;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64)) with 0.
destruct(N.ltb_spec 0 (w2n n));[reflexivity|lia]. }
unfold digit_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G,fix_clock_evaluate in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E.
destruct(clock s=?0) eqn:Cl;[injection E as <- <-;destruct OK as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Cl].
destruct(evaluate(digits_step,dec_clock s)) as[[x|] u] eqn:Step.
- destruct(digits_step_exit (dec_clock s) u n x Num Step) as[->| ->];injection E as <- <-;[exists n;auto|destruct OK as[Bad|[v Bad]];discriminate].
- assert(Next:i+1<w2n n).
{ destruct(N.eq_dec (i+1)(w2n n)) as[Eq|Diff];[|lia].
assert(Slot:has_word (dec_clock s)(strlit "n")(n2w(i+1))) by(rewrite Eq,n2w_w2n;exact Num).
rewrite(positive_digit_step (dec_clock s) base i w B P Slot Dom Cell Nz) in Step;discriminate. }
pose proof(digits_effect (dec_clock s) n Num) as Delta;rewrite Step in Delta.
pose proof(evaluate_clock _ _ _ _ Step) as Time;change(clock u<=clock s-1) in Time.
apply(IH (clock u) ltac:(lia) u (n-n2w 1)%w eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) B).
+ rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n n);lia].
+ unfold has_word;rewrite(framed_sound (strlit "p") digits_step eq_refl _ _ _ Step Logic.I);exact P.
+ exact Delta.
+ rewrite(proj1(evaluate_invariants _ _ _ _ Step));exact Dom.
+ pose proof(read_only_sound no_reads no_reads_sound digits_step eq_refl (dec_clock s) u _ C Step) as Pure.
rewrite(f_equal fst Pure:memory u=memory (dec_clock s));exact Cell.
+ exact Nz.
+ exact E.
+ exact OK.
Qed.
Theorem nonzero_packed_length {F}(s t:state 64 F) base i w ret:
code s=guest_table ->i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w 8) ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(function_body guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists k,ret=ValWord k /\ i<w2n k<=8.
Proof.
intros C B P Num Dom Cell Nz Run.
destruct(digits_length_result s t (n2w 8) ret Num Run) as(k & -> & Hi).
exists k;split;[reflexivity|split;[|exact Hi]].
change(function_body guestFn_digits_len) with (Seq digit_loop (panLang.Return(Const(n2w 0)))) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(digit_loop,s)) as[[r|] u] eqn:L.
- injection Run as -> ->.
destruct(scan_cannot_pass_digit s t base i w (n2w 8) _ C B B P Num Dom Cell Nz L (or_intror(ex_intro _ _ eq_refl))) as(v & [= ->] & V);exact V.
- destruct(scan_cannot_pass_digit s u base i w (n2w 8) _ C B B P Num Dom Cell Nz L (or_introl eq_refl)) as(v & Bad & _);discriminate.
Qed.
End QAZ.

Module QCI.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import QAY Qag Qcc QaM QsE.
Import lemmas.
Import QAZ QZ.
Definition packed_rhs i:exp 64:=let limb:=RField (i/2)(Var Local(strlit "a")) in
if N.odd i then panLang.Shift ast.Lsr limb (Const(n2w 32)) else Op asm.And [limb;Const(n2w 4294967295)].
Definition lane_mark i(p:prog 64):=match p with Seq(Store a _) _=>match fixed_offset(strlit "p")a with Some off=>off=?8*i|_=>false end|_=>false end.
Lemma pack_lane_schema i:i<8 ->exists a tail offsets,
prefix_target(lane_mark i)[strlit "p";strlit "a"](function_body guestFn_u256_to_digits)=Some(Seq(Store a(packed_rhs i))tail) /\
fixed_offset(strlit "p")a=Some(8*i) /\fixed_stores(strlit "p")tail=Some offsets /\
forallb(fun j=> (8*i<?j) && (j<=?56))offsets=true.
Proof.
intro B;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7) by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];eexists; eexists;eexists;repeat split;reflexivity.
Qed.
Theorem packed_digit_written {F}(s t:state 64 F) base i w ret:
i<8 ->w2n base+64<=dimword 64 ->has_word s(strlit "p")base ->eval s(packed_rhs i)=Some(ValWord w) ->
evaluate(function_body guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
memaddrs t(digit_slot base i) /\memory t(digit_slot base i)=panSem.Word w.
Proof.
intros B Room Base Value Run;destruct(pack_lane_schema i B) as(a & tail & offsets & Route & Addr & Stores & More).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ (reached_root _ s) Run) as(u & last & Path & R & Slots & End).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(orig & Total & Same);rewrite Run in Total;injection Total as <-.
destruct(return_after_store _ _ _ _ _ _ End) as(z & Write & Tail).
assert(P:has_word u(strlit "p")base) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Base).
assert(A:eval u(packed_rhs i)=Some(ValWord w)).
{ unfold packed_rhs in *;destruct(N.odd i);cbn [eval OPT_MMAP] in Value |- *;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact Value. }
destruct(stored_word _ _ _ _ _ _ (fixed_address _ _ _ _ _ Addr P) A Write) as(Dom & Written & _).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-(reached_domain _ _ _ _ R);exact Dom|].
rewrite(f_equal fst Same:memory t=memory last).
assert(Pz:has_word z(strlit "p")base) by(unfold has_word;rewrite(framed_sound (strlit "p")(Store a(packed_rhs i)) eq_refl _ _ _ Write Logic.I);exact P).
rewrite(fixed_stores_sound _ _ _ Stores z last base (digit_slot base i) (Some(panSem.Return ret)) Pz);[exact Written| |exact Tail].
intros j In Eq;apply forallb_forall with (x:=j) in More;[|exact In];apply andb_true_iff in More as(Lt & Le);apply N.ltb_lt in Lt;apply N.leb_le in Le.
apply(f_equal w2n) in Eq;unfold digit_slot in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End QCI.

Module QBf.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import QAY Qag Qcc QaM QsE.
Import lemmas.
Import QAZ QCI.
Definition limb_field j:=RField j (Var Local(strlit "a")):exp 64.
Lemma limb_halves {F}(s:state 64 F) j x:j<4 ->eval s(limb_field j)=Some(ValWord x) ->
eval s(packed_rhs(2*j))=Some(ValWord(n2w(w2n x mod 2^32))) /\
eval s(packed_rhs(2*j+1))=Some(ValWord(word_lsr x 32)).
Proof.
intros B V;assert(Shape:packed_rhs(2*j)=Op asm.And[limb_field j;Const(n2w 4294967295)] /\packed_rhs(2*j+1)=panLang.Shift ast.Lsr (limb_field j)(Const(n2w 32))).
{ assert(j=0 \/j=1 \/j=2 \/j=3) by lia;destruct H as[->|[->|[->| ->]]];split;reflexivity. }
destruct Shape as[-> ->];split;cbn [eval OPT_MMAP];rewrite V;[|reflexivity].
change(Some(ValWord(word_and x(n2w 4294967295)))=Some(ValWord(n2w(w2n x mod 2^32)))).
unfold word_and;change(w2n(n2w 4294967295:word 64)) with (N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma nonzero_limb_has_digit {F}(s:state 64 F) j x:j<4 ->eval s(limb_field j)=Some(ValWord x) ->x<>n2w 0 ->
exists i w,i<8 /\eval s(packed_rhs i)=Some(ValWord w) /\w<>n2w 0.
Proof.
intros J E Nz;destruct(limb_halves s j x J E) as(Low & High).
destruct(decide(n2w(w2n x mod 2^32)=n2w 0:>word 64)) as[Z|N].
- exists (2*j+1),(word_lsr x 32);split;[lia|split;[exact High|]];intro Hz.
apply(f_equal w2n) in Z,Hz;rewrite w2n_lsr in Hz;change(w2n(n2w 0:word 64)) with 0 in Z,Hz.
rewrite w2n_n2w,N.mod_small in Z by (pose proof(N.mod_lt (w2n x)(2^32) ltac:(discriminate));change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in *;lia).
pose proof(N.div_mod (w2n x)(2^32) ltac:(discriminate)) as Parts;apply Nz;rewrite <-(n2w_w2n x) at 1;f_equal;lia.
- exists(2*j),(n2w(w2n x mod 2^32));split;[lia|auto].
Qed.
Theorem nonzero_packed_divisor {F}(s t:state 64 F) base j x ret:
j<4 ->eval s(limb_field j)=Some(ValWord x) ->x<>n2w 0 ->
w2n base+64<=dimword 64 ->has_word s(strlit "p")base ->
evaluate(function_body guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
exists i w,i<8 /\memaddrs t(digit_slot base i) /\memory t(digit_slot base i)=panSem.Word w /\w<>n2w 0.
Proof.
intros J E Nz Room P Run;destruct(nonzero_limb_has_digit s j x J E Nz) as(i & w & B & Value & Nonzero).
destruct(packed_digit_written s t base i w ret B Room P Value Run);exists i,w;auto.
Qed.
End QBf.

Module Qzo.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Definition divisor_nonzero {F}(s:state 64 F) key:=exists j x,j<4 /\eval s(RField j(Var Local key))=Some(ValWord x) /\x<>n2w 0.
End Qzo.

Module QBO.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Definition divisor_wrapper:=function_body guestFn_u256_divmod.
Definition divisor_zero_guard:=match divisor_wrapper with Seq g _=>g|_=>panLang.Skip end.
Definition input_limb i:exp 64:=RField i (Var Local(strlit "b")).
Lemma passed_divisor_guard {F}(s t:state 64 F):
evaluate(divisor_zero_guard,s)=(None,t) ->divisor_nonzero s(strlit "b").
Proof.
change divisor_zero_guard with (If(Cmp asm.Equal (Op asm.Or [input_limb 0;input_limb 1;input_limb 2;input_limb 3])(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
destruct(eval s(input_limb 0)) as[a|] eqn:A;[|discriminate E].
destruct(eval s(input_limb 1)) as[b|] eqn:B;[|discriminate E].
destruct(eval s(input_limb 2)) as[c|] eqn:C;[|discriminate E].
destruct(eval s(input_limb 3)) as[d|] eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0)) as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0)) as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0)) as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0)) as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex) end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
End QBO.

Module QA0.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Definition packed_call_site:=match find_binding(strlit "r")divisor_wrapper with Some q=>q|_=>panLang.Skip end.
Definition packed_call_marker(p:prog 64):=match p with DecCall k _ f [_;Const w;Var Local b] _=>
bool_decide(f=strlit "digits_divmod") &&bool_decide(k=strlit "r") &&bool_decide(b=strlit "b") &&bool_decide(w=n2w 8)|_=>false end.
Definition wrapper_route:=[seq_second;binding_tail;seq_second;seq_second;declaration_tail;seq_second].
Example reached_pack_route:unique_route wrapper_route packed_call_marker divisor_wrapper packed_call_site /\
slot_route(strlit "b")wrapper_route divisor_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_denominator_nonzero {F}(start s:state 64 F):code start=guest_table ->
reached QG.entry_call start packed_call_site s ->divisor_nonzero s(strlit "b").
Proof.
intros C At;destruct reached_pack_route as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At) as(v & V & Path).
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ C _ _ V) Path) as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(divisor_zero_guard,v)=(None,u)) by(inversion Edge;subst;assumption).
destruct(passed_divisor_guard _ _ Selected) as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn [eval] in D |- *;rewrite Same;exact D|exact X]].
Qed.
End QA0.

Module QdaP.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj Qem Qes Qbs Qyz QAu Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import QbQ QgB Qgt Qag QaM Qgu QaC QaZ QuR QsE QaG.
Local Lemma normal_binding_shape {F} key sh f es tail (s t:state 64 F) vs pc ls rt val mid:
evaluate(DecCall key sh f es tail,s)=(None,t) ->OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh.
Proof.
intros R Args L D;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite Args,L in R;destruct(clock s=?0);[discriminate R|].
rewrite fix_clock_evaluate,D in R;destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as(X & _);apply bool_decide_spec in X;exact X|discriminate R].
Qed.
Definition quotient_cell(q j:word 64):=indexed_word q j 8.
Theorem short_round_frame {F}(s t:state 64 F) q j:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "j")j ->0<w2n j ->
evaluate(Seq(subtract_one(strlit "j"))short_division_rest,s)=(None,t) ->
has_word t(strlit "j")(j-n2w 1)%w /\has_word t(strlit "q")q /\
(exists k,has_word t(strlit "k")k) /\
forall addr,addr<>quotient_cell q (j-n2w 1)%w ->memory t addr=memory s addr.
Proof.
intros C Q J Pos Run;destruct(seq_done _ _ _ _ Run) as(u & Sub & Rest).
pose proof(countdown_running (strlit "j") short_division_rest s t j None eq_refl J Run (or_introl eq_refl)) as Jt.
destruct(assignment_state _ _ _ _ Sub) as(value & Read & ->).
pose proof(subtract_state (strlit "j") s j J) as Ju;rewrite Sub in Ju.
set(u:=set_var(strlit "j")value s) in *.
assert(Qu:has_word u(strlit "q")q) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
destruct(normal_bind _ _ _ _ _ _ _ Rest) as(vs & pc & ls & rt & val & z & end_ & Args & L & D & Tail & ->).
assert(Shape:shape_of val=Comb[One;One]) by(eapply normal_binding_shape;[exact Rest|exact Args|exact L|exact D]).
destruct(shaped_pair val Shape) as[a [b ->]].
assert(Pure:memory_globals z=memory_globals u).
{ exact(arithmetic_functions_sound 5 (strlit "div64by32") ltac:(vm_compute;reflexivity) vs pc ls rt ltac:(rewrite <-C;exact L) (set_locals ls(dec_clock u)) z _ C D). }
lazymatch type of Tail with evaluate(_,?en)=_=>set(en_:=en) in * end.
destruct(seq_done _ _ _ _ Tail) as(v & Store & Assign).
assert(Qe:has_word en_(strlit "q")q /\has_word en_(strlit "j")(j-n2w 1)%w) by(unfold en_,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Pair:FLOOKUP(locals en_)(strlit "qr")=Some(panSem.RStruct[ValWord a;ValWord b])) by(unfold en_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:eval en_(RField 0(local_arg "qr"))=Some(ValWord a)) by(cbn [local_arg eval];rewrite Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (indexed_eval en_ (strlit "q")(strlit "j") q (j-n2w 1)%w 8 (proj1 Qe)(proj2 Qe)) A Store) as(_ & _ & Frame).
destruct(assignment_state _ _ _ _ Assign) as(k & K & ->).
assert(Pv:FLOOKUP(locals v)(strlit "qr")=FLOOKUP(locals en_)(strlit "qr")) by(lazymatch type of Store with evaluate(?cmd,_)=_=>exact(framed_sound (strlit "qr") cmd eq_refl _ _ _ Store Logic.I) end).
cbn [local_arg eval] in K;rewrite Pv,Pair in K;injection K as <-.
split;[exact Jt|split].
- unfold has_word;rewrite(framed_sound (strlit "q") (Seq(subtract_one(strlit "j"))short_division_rest) eq_refl _ _ _ Run Logic.I);exact Q.
- split;[exists b;unfold has_word,leave_local;cbn [set_var set_locals locals];rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;reflexivity|].
intros addr Sep;change(memory v addr=memory s addr);rewrite Frame by exact Sep;change(memory z addr=memory s addr);rewrite(f_equal fst Pure:memory z=memory u);reflexivity.
Qed.
End QdaP.

Module QbFP.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj Qem Qes Qbs Qyz QAu Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import QbQ QaNR Qgt Qag QaM Qgu QaC QaZ QuR QsE QaG.
Import QXk QdaP QcR QfG.
Import lemmas.
Lemma quotient_address_below q j addr:w2n q+8*w2n j+8<=w2n addr -> quotient_cell q j<>addr.
Proof.
intros Hi Eq;pose proof(w2n_lt addr) as Fit;pose proof(array_slot_number q (w2n j) ltac:(lia)) as Pos.
rewrite n2w_w2n in Pos;unfold quotient_cell in Eq;rewrite Eq in Pos;lia.
Qed.
Theorem short_loop_above {F}(s t:state 64 F) q j k addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "j")j ->has_word s(strlit "k")k ->
w2n q+8*w2n j<=w2n addr ->evaluate(short_division_loop,s)=(None,t) ->
(exists kw,has_word t(strlit "k")kw) /\memory t addr=memory s addr.
Proof.
remember(clock s) as fuel;revert s j k Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s j k -> C Q J K Room Run.
change short_division_loop with (While(positive_guard(strlit "j"))(Seq(subtract_one(strlit "j"))short_division_rest)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s _) as[[[v]| |]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:Active;[|injection Run as <-;split;[eauto|reflexivity]].
apply Bool.negb_true_iff in Active;destruct(positive_guard_word _ _ _ G ltac:(intro Eq;subst v;discriminate Active)) as(w & Slot & Pos).
unfold has_word in Slot;rewrite J in Slot;injection Slot as <-.
destruct(clock s=?0) eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(Seq _ _,dec_clock s)) as[[r|]u] eqn:Body.
- pose proof(byte_flow_sound (Seq(subtract_one(strlit "j"))short_division_rest) eq_refl (dec_clock s) u _ Body) as Flow;destruct r;try contradiction;discriminate Run.
- destruct(short_round_frame (dec_clock s) u q j C Q J Pos Body) as(Ju & Qu & (kw & Ku) & W).
assert(Decr:w2n(j-n2w 1)%w=w2n j-1) by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n j);lia]).
pose proof(evaluate_clock _ _ _ _ Body) as Time;change(clock u<=clock s-1) in Time.
destruct(IH (clock u) ltac:(lia) u (j-n2w 1)%w kw eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Body)C) Qu Ju Ku ltac:(lia) Run) as(Out & Mem).
split;[exact Out|rewrite Mem;apply W;intro Eq;apply(quotient_address_below q (j-n2w 1)%w addr ltac:(lia));symmetry;exact Eq].
Qed.
End QbFP.

Module QbuK.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj Qem Qes Qbs Qyz QAu Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import QbQ QgB Qgt Qag QaM Qgu QaC QaZ QuR QsE QaG.
Import Qab QbFP QcR QaT QEB.
Lemma short_case_frame {F}(s t:state 64 F) q r m addr ret:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(short_case,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Q Rem M Above Sep E;destruct(returned_decl _ _ _ _ _ _ _ E) as(d & z & _ & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as(k & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
destruct(returning_sequence short_assign _ h last ret eq_refl Body) as(b & Init & Tail).
destruct(assignment_state _ _ _ _ Init) as(val & V & ->).
assert(val=ValWord m) by(unfold short_assign in *;cbn [eval local_arg] in V;unfold h in V;cbn [locals set_var set_locals] in V;rewrite !FLOOKUP_UPDATE,M in V;injection V as <-;reflexivity).
subst val;set(b:=set_var(strlit "j")(ValWord m)h) in *.
destruct(seq_return_after short_division_loop short_finish b last ret (fun a z v E=>byte_flow_sound short_division_loop eq_refl a z _ E) Tail) as(u & Loop & End).
assert(Slots:has_word b(strlit "q")q /\has_word b(strlit "r")r /\has_word b(strlit "j")m /\has_word b(strlit "k")(n2w 0)) by(unfold b,h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Qb & Rb & Jb & Kb).
destruct(short_loop_above b u q m (n2w 0) addr C Qb Jb Kb Above Loop) as((kw & Ku) & Mem).
assert(Ru:has_word u(strlit "r")r) by(unfold has_word;rewrite(framed_sound (strlit "r") short_division_loop eq_refl _ _ _ Loop Logic.I);exact Rb).
destruct(return_after_store _ _ _ _ _ _ End) as(v & Write & Exit).
destruct(stored_word u v (local_arg "r")(local_arg "k")r kw Ru Ku Write) as(_ & _ & Frame).
apply returned_empty_locals in Exit;subst last;change(memory v addr=memory s addr);rewrite Frame by congruence;exact Mem.
Qed.
Theorem single_digit_workspace_frame {F}(s t:state 64 F) q r m addr ret:
code s=guest_table ->has_word s(strlit "n")(n2w 1) ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(function_body guestFn_divmnu,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Nn Q R M Above Sep E;rewrite div_dispatch_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as(j & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Slots:has_word h(strlit "n")(n2w 1) /\has_word h(strlit "q")q /\has_word h(strlit "r")r /\has_word h(strlit "m")m)
by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Nh & Qh & Rh & Mh).
assert(G:eval h short_test=Some(ValWord(n2w 1))) by(cbn [short_test eval local_arg];rewrite Nh;reflexivity).
rewrite(evaluate_eqn div_dispatch) in Body;cbn [div_dispatch evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body.
destruct(evaluate(short_case,h)) as[[exit|]u] eqn:Branch.
- injection Body as -> ->;exact(short_case_frame h last q r m addr ret C Qh Rh Mh Above Sep Branch).
- exfalso;exact(ends_with_return_sound short_case eq_refl h u Branch).
Qed.
End QbuK.

Module QbuL.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbuK QbFP QZ Qgt Qzl.
Theorem divider_call_above {F}(s t:state 64 F) q r m n addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "mm")m ->has_word s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached divide_call s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(divide_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0) by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn divide_call) in Bad;cbn [divide_call evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn [division_args List.map local_arg OPT_MMAP eval] in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u")) as[inp|] eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v")) as[den|] eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
assert(E:QJ.entry_call s(strlit "divmnu")division_args pc ls rt) by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn [division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(S:has_word en(strlit "q")q /\has_word en(strlit "r")r /\has_word en(strlit "m")m /\has_word en(strlit "n")n)
by(unfold en,has_word;cbn [div_params set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec (w2n n) 1) as[One|Many].
- assert(Eq:n=n2w 1) by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(single_digit_workspace_frame en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
End QbuL.

Module Qbjg.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbuK QbFP QZ Qgt Qzl.
Import QaM QbuL Qo7 Qlx QcR.
Lemma returning_clear {F} key n tail (s t:state 64 F) base addr ret:
key<>strlit "i" ->n<dimword 64 ->has_word s key base ->w2n base+8*n<=w2n addr ->
evaluate(Seq(digit_clear key n)tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(digit_clear key n,s)=(None,u) /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\memory u addr=memory s addr.
Proof.
intros Diff Small P Above Run.
destruct(seq_return_after _ _ _ _ _ (fun a z v E=>byte_flow_sound (digit_clear key n) eq_refl a z _ E) Run) as(u & Clear & Tail).
exists u;split;[exact Clear|split;[exact Tail|]];eapply(clear_digits_memory key n s u addr None Diff Small);[|exact Clear].
intros q i Q I;unfold has_word in Q;rewrite P in Q;injection Q as <-;intro Eq;apply(quotient_address_below base i addr ltac:(lia));symmetry;exact Eq.
Qed.
Definition division_tail_layout {F}(s:state 64 F) q r m n:=
has_word s(strlit "q")q /\has_word s(strlit "r")r /\has_word s(strlit "mm")m /\has_word s(strlit "n")n.
Lemma unaffected_division_slots {F} p(s t:state 64 F) q r m n:
(forall key,List.In key [strlit "q";strlit "r";strlit "mm";strlit "n"] ->framed key p=true) ->
evaluate(p,s)=(None,t) ->division_tail_layout s q r m n ->division_tail_layout t q r m n.
Proof. intros Safe E (Q & R & M & Nn);unfold division_tail_layout,has_word;
repeat split;lazymatch goal with |- FLOOKUP _ ?k = _=>rewrite(framed_sound k p (Safe k ltac:(simpl;auto)) s t None E Logic.I);assumption end. Qed.
Theorem workspace_division_tail {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n<=w2n m ->w2n m<=8 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(returning_sequence reset_i _ s t ret eq_refl Run) as(a & Reset & Rest).
assert(L1:division_tail_layout a q r m n) by(eapply(unaffected_division_slots reset_i s a q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) reset_i eq_refl s a _ (proj1 M) Reset) as Ga.
assert(Ma:mapped a) by exact(mapped_preserved _ _ _ _ Reset M).
destruct(returning_clear (strlit "r") 8 _ a t r addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1(proj2 L1)) Rroom Rest) as(b & Clear & Body & W).
assert(L2:division_tail_layout b q r m n) by(eapply(unaffected_division_slots clear_r a b q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2) as(Qb & Rb & Mb & Nb);pose proof(mapped_preserved _ _ _ _ Clear Ma) as MapB.
destruct(returning_sequence divide_call finish_digits b t ret eq_refl Body) as(v & Divide & Finish).
assert(Reach:reached division_tail s divide_call b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(divider_call_above b v q r m n addr (proj1 MapB) Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv (reached_trans _ _ _ _ _ _ Reach R)) Divide) as D.
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) finish_digits ltac:(vm_compute;reflexivity) v t _ (eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB)) Finish) as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
End Qbjg.

Module Qbl7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbuK QbFP QZ Qgt Qzl.
Import QaM QbuL Qo7 Qlx QcR.
Import Qbjg QaT.
Theorem scanned_division_frame {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite scan_blocks in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Lh:division_tail_layout h q r m n) by(unfold h,division_tail_layout,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(returning_clear (strlit "q") 16 _ h last q addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1 Lh) Qroom Body) as(g & Clear & GE & ClearMem).
assert(Lg:division_tail_layout g q r m n) by(eapply(unaffected_division_slots clear_q h g q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(mapped_preserved _ h g _ Clear M) as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last)) in GE.
rewrite(evaluate_eqn(Seq _ _)) in GE;cbn [evaluate_body] in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g)) as[[exit|]u] eqn:Guard.
- injection GE as -> ->;pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) shorter ltac:(vm_compute;reflexivity) g last _ (proj1 Mg) Guard) as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(shorter_falls g u m n (conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg))))) Guard) as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite scan_blocks;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(workspace_division_tail g last q r m n addr ret Mg Lg (conj Pos Le) Cap ltac:(lia) Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv (reached_trans _ _ _ _ _ _ Reach R) Q Rem Mm Nn);lia || assumption.
Qed.
End Qbl7.

Module QC9.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL.
Import Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbuK QbFP QZ Qgt Qzl.
Import QaM QbuL Qo7 Qlx QcR.
Import Qbjg QaT.
Import Qag Qcc Qat Qbl7 Qzo QBf QAZ QCI.
Lemma packed_denominator_frame {F}(s t:state 64 F) ptr addr:
code s=guest_table ->has_word s(strlit "v")ptr ->divisor_nonzero s(strlit "d") ->w2n ptr+64<=w2n addr ->
evaluate(pack_digits,s)=(None,t) ->
memory t addr=memory s addr /\exists i w,i<8 /\memaddrs t(digit_slot ptr i) /\memory t(digit_slot ptr i)=panSem.Word w /\w<>n2w 0.
Proof.
intros C V (j & limb & J & Read & Nz) Room Pack.
destruct(ordinary_call_exit _ _ _ _ _ Pack Logic.I) as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
cbn [OPT_MMAP eval local_arg] in Args;rewrite V in Args;destruct(FLOOKUP(locals s)(strlit "d")) as[den|] eqn:Ord;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(P:has_word child(strlit "p")ptr) by(unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- apply(fixed_stores_sound (strlit "p") _ _ digit_offsets child z ptr addr (Some(panSem.Return ret)) P);[|exact Run].
intros off In Eq;assert(off<=56) by(cbn in In;intuition lia);pose proof(w2n_lt addr);apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- apply(nonzero_packed_divisor child z ptr j limb ret J);[|exact Nz|pose proof(w2n_lt addr);lia|exact P|exact Run].
cbn [eval] in Read;rewrite Ord in Read;unfold child,limb_field;cbn [eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
Lemma scanned_length_binding {F}(s t:state 64 F) key ptr len tail p n ret:
code s=guest_table ->has_word s(strlit ptr)p ->eval s len=Some(ValWord n) ->
evaluate(length_bind key ptr len tail,s)=(Some(panSem.Return ret),t) ->
exists w mid last, w2n w<=w2n n /\memory_globals mid=memory_globals s /\
(forall i digit,n=n2w 8 ->i<8 ->memaddrs s(digit_slot p i) ->memory s(digit_slot p i)=panSem.Word digit ->digit<>n2w 0 ->i<w2n w) /\
reached(length_bind key ptr len tail)s tail(set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) /\
evaluate(tail,set_var(strlit key)(ValWord w)(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C P Nn Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & body & ls & rt & val & mid & last & Args & L & Scan & Next & ->).
assert(Entry:QJ.entry_call s(strlit "digits_len")[local_arg ptr;len] body ls rt).
{ exists vs;split;[exact Args|split;[exact L|]];intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn(length_bind key ptr len tail)) in Bad;
cbn [length_bind evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad. }
cbn [OPT_MMAP] in Args;change(eval s(local_arg ptr)=Some(ValWord p)) in P;rewrite P,Nn in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Slots:has_word en(strlit "p")p /\has_word en(strlit "n")n) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Slots as(Pe & Ne);destruct(digits_length_result en mid n val Ne Scan) as(w & -> & Bound).
exists w,mid,last;split;[exact Bound|split;[exact(read_only_sound no_reads no_reads_sound (function_body guestFn_digits_len) eq_refl en mid _ C Scan)|split]].
- intros i digit Eq I Dom Cell Nz;rewrite Eq in Ne;destruct(nonzero_packed_length en mid p i digit _ C I Pe Ne Dom Cell Nz Scan) as(x & [= <-] & X);lia.
- split;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Scan|reflexivity|change(One=rt);unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence]]|auto].
Qed.
End QC9.

Module Qb8x.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL.
Import Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbuK QbFP QZ Qgt Qzl.
Import QaM QbuL Qo7 Qlx QcR.
Import Qbjg QaT.
Import Qbl7 Qzo QBf QAZ QCI.
Import QC9 Qab.
Definition long_divisor_frame {F} root(s:state 64 F) q r addr:=forall en out ret m n,
reached root s (function_body guestFn_divmnu) en ->has_word en(strlit "q")q ->has_word en(strlit "r")r ->
has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n<=w2n m ->w2n m<=8 ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem division_header_frame {F}(s t:state 64 F) q r v u m addr ret:
mapped s ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "v")v ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->
long_divisor_frame order_header s q r addr ->evaluate(order_header,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(returning_sequence pack_digits scan_pair s t ret eq_refl Run) as(a & Pack & Pair).
destruct(packed_denominator_frame s a v addr (proj1 M) V Nz Vroom Pack) as(Mem & i & digit & I & Dom & Cell & Nonzero).
pose proof(discard_call_locals _ _ _ _ Pack) as La;pose proof(mapped_preserved _ _ _ _ Pack M) as Ma.
assert(Va:has_word a(strlit "v")v) by(unfold has_word;rewrite La;exact V).
destruct(scanned_length_binding a t "n" "v" (panLang.Const(n2w 8)) _ v (n2w 8) ret (proj1 Ma) Va eq_refl Pair) as(n & mid & z & Nbound & Mg & Positive & Nsite & Tail & End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
assert(Mb:mapped b) by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:has_word b(strlit "m")m /\has_word b(strlit "u")u) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm & Bu).
destruct(scanned_length_binding b z "mm" "u" (local_arg "m") scan_suffix u m ret (proj1 Mb) Bu Bm Tail) as(mm & mid2 & last & Mbound & Mg2 & _ & Msite & End2 & Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en) in * end.
assert(MapC:mapped c) by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:division_tail_layout c q r mm n) by(unfold division_tail_layout,c,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached order_header s scan_suffix c) by(eapply reached_trans;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(scanned_division_frame c last q r mm n addr ret MapC Lc ltac:(lia) ltac:(lia) Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R) Qe Re Me Ne B ltac:(lia)).
- exact End2.
Qed.
End Qb8x.

Module QbO2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qli QdQ QU QN QuR Qut Qboc QdG Qhm QcG QaF QT QQ Qhx Qq1 QaO.
Open Scope N_scope.

Import asm.
Import QsE Qbui Qbod QaM QaYK QbQ.
Import Qbuj Qjh Qab Qf4 Qxp Qaid QtW.
Import QbFg Qvt Qbc1.
Local Opaque evaluate.
Import QbOR QbOS Qb0p QaB QaZ Qbc Qaa.
Definition divider_counter_state {F}(key:mlstring)(m n:word 64)(lo hi:N)(s:state 64 F):=
code s=guest_table /\has_word s(strlit "m")m /\has_word s(strlit "n")n /\
forall w,has_word s key w ->lo<=w2n w<=hi.
Definition count_guard_window key(g:exp 64):(N*N):=match g with
|Cmp asm.Lower (panLang.Const z)(Var Local k)=>if decide(z=n2w 0 /\k=key)then(1,16)else(0,16)
|Cmp asm.Lower (Var Local k)(Var Local bound)=>if decide(k=key /\(bound=strlit "m" \/bound=strlit "n"))then(0,8)else(0,16)
|_ =>(0,16) end.
Lemma divider_guard_limits {F}(s:state 64 F)key m n lo hi g w:
w2n m<=8 ->w2n n<=8 ->hi<=16 ->divider_counter_state key m n lo hi s ->
eval s g=Some(ValWord w) ->w<>n2w 0 ->
let '(l,h):=count_guard_window key g in divider_counter_state key m n (N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H (C & Mm & Nn & R) G Nz.
assert(Default:divider_counter_state key m n (N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold count_guard_window;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as <-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U);
cbn[eval]in G;rewrite A in G;rewrite Mm in G || rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;
lazymatch type of G with context[(w2n a <? ?v)%N]=>destruct(N.ltb_spec (w2n a) v)end;[lia|injection G as <-;contradiction].
Qed.
End QbO2.

Module Qb0Z.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qli QdQ QU QN QuR Qut Qboc QdG Qhm QcG QaF QT QQ Qhx Qq1 QaO.
Open Scope N_scope.

Import asm.
Import QsE Qbui Qbod QaM QaYK QbQ.
Import Qbuj Qjh Qab Qf4 Qxp Qaid QtW.
Import QbFg Qvt Qbc1.
Local Opaque evaluate.
Import QbO2 QbOR QbOS QaB QaZ Qbc Qay.
Section Flow.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Definition counter_post p l h:=if framed key p then St l h else St 0 16.
Definition counter_audit p l h:=store_audit p (St l h) (counter_post p l h) (St 0 16).
Lemma widen_counter l h s:h<=16 ->St l h s ->St 0 16 s.
Proof. intros Cap(C & M & Nn & V);split;[exact C|split;[exact M|split;[exact Nn|]]];intros w H;destruct(V _ H);lia. Qed.
Lemma counter_post_wide p l h s:h<=16 ->counter_post p l h s ->St 0 16 s.
Proof. unfold counter_post;destruct(framed key p);intros H S;[apply(widen_counter l h s H S)|exact S]. Qed.
Lemma finish_counter_audit p l h:store_audit p (St l h)(St 0 16)(St 0 16) ->counter_audit p l h.
Proof.
intros(Post & Obs);split;[|exact Obs];intros s t H E;pose proof(Post _ _ H E)as W.
unfold counter_post;destruct(framed key p)eqn:Frame;[|exact W].
destruct W as(C & M & Nn & _);destruct H as(_ & _ & _ & R);split;[exact C|split;[exact M|split;[exact Nn|]]].
intros a A;apply R;unfold has_word in *;rewrite <-(framed_sound _ _ Frame _ _ _ E Logic.I);exact A.
Qed.
Lemma counter_same_on_return p l h:
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->
forall s t,St l h s ->evaluate(p,s)=(None,t) ->St l h t.
Proof.
intros K M Nn s t(C & Mm & N & R)E;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C)|].
split;[unfold has_word;rewrite(framed_sound _ _ M _ _ _ E Logic.I);exact Mm|].
split;[unfold has_word;rewrite(framed_sound _ _ Nn _ _ _ E Logic.I);exact N|].
intros a A;apply R;unfold has_word in *;rewrite <-(framed_sound _ _ K _ _ _ E Logic.I);exact A.
Qed.
Lemma counter_unchanged p l h:excludes_site word_store_site divider_read_callee p=true ->
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->counter_audit p l h.
Proof.
intros Ex K M Nn;unfold counter_audit,counter_post;rewrite K;apply audit_no_store;[exact Ex|intros s H;exact(proj1 H)|exact(counter_same_on_return p l h K M Nn)].
Qed.
Lemma counter_store a e l h:h<=16 ->counter_audit(panLang.Store a e)l h.
Proof. intro Cap;apply audit_store;[intros s;apply(widen_counter l h s Cap)|apply counter_same_on_return;reflexivity]. Qed.
Lemma counter_sequence a b l h:h<=16 ->counter_audit a l h ->
counter_audit b (if framed key a then l else 0)(if framed key a then h else 16) ->counter_audit(Seq a b) l h.
Proof.
intros Cap A B;apply finish_counter_audit;eapply audit_seq;[exact A|].
destruct(framed key a)eqn:K;unfold counter_post at 1;rewrite K.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(counter_post_wide b l h s Cap Q)].
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(counter_post_wide b 0 16 s (N.le_refl _) Q)].
Qed.
End Flow.
End Qb0Z.

Module Qcux.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qli QdQ QU QN QuR Qut Qboc QdG Qhm QcG QaF QT QQ Qhx Qq1 QaO.
Open Scope N_scope.

Import asm.
Import QsE Qbui Qbod QaM QaYK QbQ.
Import Qbuj Qjh Qab Qf4 Qxp Qaid QtW.
Import QbFg Qvt Qbc1.
Local Opaque evaluate.
Import QbO2 Qb0p QbOR QbOS QaB QaZ Qbc.
Definition counter_rhs_ok {F} (key:mlstring)(m n:word 64)l h(e:exp 64):=
forall (s:state 64 F) w,divider_counter_state key m n l h s ->eval s e=Some(ValWord w) ->w2n w<=16.
Lemma counter_constant_zero {F} key m n l h:@counter_rhs_ok F key m n l h (panLang.Const(n2w 0)).
Proof. intros s w _ [= <-];change(0<=16);lia. Qed.
Lemma counter_from_length {F} key m n l h k:
(k=strlit "m" \/k=strlit "n") ->w2n m<=8 ->w2n n<=8 ->@counter_rhs_ok F key m n l h (Var Local k).
Proof. intros[-> | ->] M N s w (_ & Mm & Nn & _) E;cbn[eval]in E;rewrite Mm in E || rewrite Nn in E;injection E as <-;lia. Qed.
Lemma counter_subtract_digit {F} key m n l h k:
((k=key /\0<l /\h<=16) \/(k=strlit "m" /\1<=w2n m<=8) \/(k=strlit "n" /\1<=w2n n<=8)) ->
@counter_rhs_ok F key m n l h (Op asm.Sub [Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w (_ & M & Nn & K) E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> & L & H)|[(-> & L)|(-> & L)]].
- destruct(K a A);lia.
- change(has_word s(strlit "m")a)in A;unfold has_word in M,A;rewrite M in A;injection A as <-;lia.
- change(has_word s(strlit "n")a)in A;unfold has_word in Nn,A;rewrite Nn in A;injection A as <-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma counter_next_digit {F} key m n l h:
h<16 ->@counter_rhs_ok F key m n l h (increment key(n2w 1)).
Proof.
intros H s w (_ & _ & _ & Range) E;cbn[increment eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)key)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-;destruct(Range a A)as(_ & Cap).
rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.le_trans with(w2n a+1);[apply N.Div0.mod_le|lia].
Qed.
Lemma counter_division_passes {F} key m n l h:
w2n n<=w2n m<=8 ->@counter_rhs_ok F key m n l h Qb0p.count_expr.
Proof.
intros MN s w (_ & M & Nn & _) E;change(eval s(Op asm.Add [Op asm.Sub [Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
End Qcux.

Module QcLJ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qli QdQ QU QN QuR Qut Qboc QdG Qhm QcG QaF QT QQ Qhx Qq1 QaO.
Open Scope N_scope.

Import asm.
Import QsE Qbui Qbod QaM QaYK QbQ.
Import Qbuj Qjh Qab Qf4 Qxp Qaid QtW.
Import QbFg Qvt Qbc1.
Local Opaque evaluate.
Import QbO2 Qcux Qb0Z QbOR QbOS QaB QaZ Qbc Qay.
Section Scopes.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma counter_bind_other (s t:state 64 F)name v l h: name<>strlit "m" ->name<>strlit "n" ->name<>key ->
code t=code s ->St l h s ->St l h(set_var name v(set_locals(locals s)t)).
Proof.
intros Nm Nn Nk C (Cs & M & Nw & R).
split;[exact(eq_trans C Cs)|];unfold has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);congruence || auto.
Qed.
Lemma counter_leave (s t:state 64 F)name l h:name<>strlit "m" ->name<>strlit "n" ->
h<=16 ->St l h s ->St 0 16 t ->St 0 16(leave_local s t name).
Proof.
intros Nm Nn Cap(Cs & M & Nw & R)(Ct & Mt & Nt & Rt);split;[exact Ct|].
split;[exact(leave_word s t name _ _ Nm Mt)|split;[exact(leave_word s t name _ _ Nn Nt)|]].
intros w W;unfold has_word,leave_local in W;cbn[set_locals locals]in W;unfold res_var in W.
destruct(FLOOKUP(locals s)name)eqn:Old;rewrite FLOOKUP_UPDATE in W || rewrite DOMSUB_FLOOKUP_THM in W;
destruct(decide _)as[Eq|Ne];try solve[apply Rt;exact W|discriminate W].
subst name;injection W as W;rewrite W in Old;destruct(R _ Old);lia.
Qed.
Lemma counter_decl_other name sh e b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->
Aud b l h ->Aud(Dec name sh e b)l h.
Proof.
intros Nm Nn Nk Cap Body;apply finish_counter_audit.
eapply audit_declaration;[intros;eapply(counter_bind_other _ _ name);eauto|exact Body|].
intros s t H T;apply(counter_leave s t name l h Nm Nn Cap H);exact(counter_post_wide key m n b l h t Cap T).
Qed.
Lemma counter_bind_read name sh f args b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->divider_read_callee f=true ->
Aud b l h ->Aud(DecCall name sh f args b)l h.
Proof.
intros Nm Nn Nk Cap Read Body;apply finish_counter_audit.
eapply audit_binding;[exact Read|intros s H;exact(proj1 H)| |exact Body|].
- intros s vs pc ls rt v z H _ E;apply(counter_bind_other s z name v l h Nm Nn Nk);[exact(evaluate_code_invariant _ _ _ _ E)|exact H].
- intros s t H T;apply(counter_leave s t name l h Nm Nn Cap H);exact(counter_post_wide key m n b l h t Cap T).
Qed.
Lemma counter_set_checked s keyval l h:key<>strlit "m" ->key<>strlit "n" ->St l h s ->
(forall w,keyval=ValWord w ->w2n w<=16) ->St 0 16(set_var key keyval s).
Proof.
intros Nm Nn (C & M & Nw & _) Range;split;[exact C|];unfold has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);try congruence;split;[exact M|split;[exact Nw|]];intros w Eq;injection Eq as Ev;split;[lia|apply Range;exact Ev].
Qed.
Lemma counter_assign e l h:key<>strlit "m" ->key<>strlit "n" ->counter_rhs_ok (F:=F) key m n l h e ->
Aud(Assign Local key e)l h.
Proof.
intros Nm Nn R;apply finish_counter_audit;apply audit_no_store;[reflexivity|intros s H;exact(proj1 H)|].
intros s t H E;destruct(assignment_state _ _ _ _ E)as(v & A & ->).
apply(counter_set_checked s v l h Nm Nn H);intros w ->;exact(R s w H A).
Qed.
Lemma counter_decl_self sh e b l h:key<>strlit "m" ->key<>strlit "n" ->h<=16 ->counter_rhs_ok (F:=F) key m n l h e ->
Aud b 0 16 ->Aud(Dec key sh e b)l h.
Proof.
intros Nm Nn Cap R Body;apply finish_counter_audit;eapply audit_declaration;[|exact Body|].
- intros s v H A;apply(counter_set_checked s v l h Nm Nn H);intros w ->;exact(R s w H A).
- intros s t H T;apply(counter_leave s t key l h Nm Nn Cap H);exact(counter_post_wide key m n b 0 16 t (N.le_refl _) T).
Qed.
End Scopes.
End QcLJ.

Module QcLK.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qli QdQ QU QN QuR Qut Qboc QdG Qhm QcG QaF QT QQ Qhx Qq1 QaO.
Open Scope N_scope.

Import asm.
Import QsE Qbui Qbod QaM QaYK QbQ.
Import Qbuj Qjh Qab Qf4 Qxp Qaid QtW.
Import QbFg Qvt Qbc1.
Local Opaque evaluate.
Import QbO2 Qb0Z QbOR QbOS QcR.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma counter_if g a b l h:h<=16 ->Aud a l h ->Aud b l h ->Aud(If g a b)l h.
Proof.
intros Cap A B;apply finish_counter_audit;apply audit_if.
- refine(audit_strengthen a _ _ _ _ _ _ _ A);[intros s H;exact(proj1 H)|intros s P;exact(counter_post_wide key m n a l h s Cap P)].
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros s H;exact(proj1 H)|intros s P;exact(counter_post_wide key m n b l h s Cap P)].
Qed.
Lemma counter_while g b l h:w2n m<=8 ->w2n n<=8 ->h<=16 ->ordinary_with_bytes b=true ->
Aud b (fst(count_guard_window key g))(snd(count_guard_window key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply finish_counter_audit;refine(audit_strengthen (While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16) _ _ _);[intros s P;exact(widen_counter key m n l h s Cap P)|intros;assumption|].
eapply audit_while with(T:=St(fst(count_guard_window key g))(snd(count_guard_window key g)));[|exact O|].
- intros s w H G Nz;pose proof(divider_guard_limits s key m n 0 16 g w M N (N.le_refl _) H G Nz)as On.
destruct(count_guard_window key g)as[lo hi];cbn[fst snd]in *;destruct On as(C & Mm & Nn & Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(counter_post_wide key m n b (fst(count_guard_window key g))(snd(count_guard_window key g)) s);[|exact Q].
unfold count_guard_window;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;
destruct g2;try reflexivity;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.
End QcLK.

Module Qcuy.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qli QdQ QU QN QuR Qut Qboc QdG Qhm QcG QaF QT QQ Qhx Qq1 QaO.
Open Scope N_scope.

Import asm.
Import QsE Qbui Qbod QaM QaYK QbQ.
Import Qbuj Qjh Qab Qf4 Qxp Qaid QtW.
Import QbFg Qvt Qbc1.
Local Opaque evaluate.
Import QbO2 Qcux Qb0Z QcLJ QcLK QbOR.
Ltac closed_nat_range:=first[lia|solve[vm_compute;discriminate || reflexivity]].
Ltac divider_assignment:=
first[apply counter_constant_zero
|apply counter_from_length;[left;reflexivity|lia|lia]
|apply counter_from_length;[right;reflexivity|lia|lia]
|apply counter_subtract_digit;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]]
|apply counter_next_digit;closed_nat_range
|apply counter_division_passes;lia].
Ltac divider_audit_step:=
first[solve[apply counter_unchanged;vm_compute;reflexivity]
|apply counter_store;closed_nat_range
|apply counter_assign;[discriminate|discriminate|divider_assignment]
|apply counter_sequence;[closed_nat_range| |]
|apply counter_if;[closed_nat_range| |]
|apply counter_while;[lia|lia|closed_nat_range|vm_compute;reflexivity|]
|apply counter_decl_self;[discriminate|discriminate|closed_nat_range|divider_assignment|]
|apply counter_decl_other;[discriminate|discriminate|discriminate|closed_nat_range|]
|apply counter_bind_read;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem divider_index_audited {F} m n:2<=w2n n<=w2n m ->w2n m<=8 ->
counter_audit (F:=F)(strlit "i")m n (function_body guestFn_divmnu) 0 16 /\
counter_audit (F:=F)(strlit "j")m n (function_body guestFn_divmnu) 0 16.
Proof.
intros Low Cap;split;cbn[function_body guestFn_divmnu body];repeat divider_audit_step.
Qed.
End Qcuy.

Module QcLL.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL.
Import Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbuK QbFP QZ Qgt Qzl.
Import QaM QbuL Qo7 Qlx QcR.
Import Qbjg QaT.
Import Qbl7 Qzo QBf QAZ QCI.
Import QC9.
Import Qb8x.
Import lemmas.
Import QbOS Qah QcT Qay Qbq.
Definition workspace_offset_read(e:exp 64):option N:=match e with
|Op asm.Add [Var Global g;panLang.Const w]=>if decide(g=workspace_key)then Some(w2n w)else None|_=>None end.
Lemma workspace_offset_bound {F}(s:state 64 F)ws e off w:
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->workspace_offset_read e=Some off ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+off.
Proof.
intros G K E;unfold workspace_offset_read in K;destruct e;try discriminate K;destruct b;try discriminate K;
destruct l as[|a [|c [|other rest]]];try discriminate K;destruct a;try discriminate K;destruct v;try discriminate K;
destruct c;try discriminate K;destruct(decide _)as[->|];[injection K as <-|discriminate K].
cbn[eval extra.OPT_MMAP]in E;rewrite G in E;injection E as <-;rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;apply N.Div0.mod_le.
Qed.
Definition acceptable_pointer_binding (key:mlstring) cap (name:mlstring) e:=if decide(key=name)then
match workspace_offset_read e with Some off=>off<=?cap|None=>false end else true.
Lemma bound_pointer_decl {F}(s:state 64 F)ws key cap e w:
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->acceptable_pointer_binding key cap key e=true ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+cap.
Proof. intros G K E;unfold acceptable_pointer_binding in K;destruct(decide(key=key));[|contradiction].
destruct(workspace_offset_read e)as[off|]eqn:Off;[apply N.leb_le in K|discriminate K].
pose proof(workspace_offset_bound s ws e off w G Off E);lia. Qed.
Fixpoint pointer_stays_bounded key cap(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>pointer_stays_bounded key cap a &&pointer_stays_bounded key cap b
|While _ b=>pointer_stays_bounded key cap b
|Dec name _ e b=>acceptable_pointer_binding key cap name e &&pointer_stays_bounded key cap b
|DecCall name _ f _ b=>negb(bool_decide(key=name)) &&divider_read_callee f &&pointer_stays_bounded key cap b
|panLang.Call (Some(None,None)) f _=>divider_read_callee f
|panLang.Call _ _ _=>false
|_=>framed key p end.
Lemma pointer_stays_framed key cap p:pointer_stays_bounded key cap p=true ->framed key p=true.
Proof.
induction p;cbn[pointer_stays_bounded framed];intros H;try assumption;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try solve[auto|apply andb_true_iff;auto].
destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate;reflexivity.
Qed.
Definition slot_below {F}(s:state 64 F)key cap:=forall w,has_word s key w ->w2n w<=cap.
Lemma pointer_slot_run {F} p (s t:state 64 F)r key cap bound:
pointer_stays_bounded key cap p=true ->evaluate(p,s)=(r,t) ->resumes r ->slot_below s key bound ->slot_below t key bound.
Proof. intros P E Good B w H;apply B;unfold has_word in *;rewrite <-(framed_sound key p (pointer_stays_framed key cap p P) s t r E Good);exact H. Qed.
Lemma bounded_pointer_stores {F}(start:state 64 F)root ws key cap:
code start=guest_table ->FLOOKUP(globals start)workspace_key=Some(ValWord ws) ->keeps_key workspace_key post_workspace_function root=true ->
pointer_stays_bounded key cap root=true ->slot_below start key(w2n ws+cap) ->
forall a e u,reached root start (panLang.Store a e)u ->slot_below u key(w2n ws+cap).
Proof.
intros C W Stable OK Init.
assert(All:forall p s,reached root start p s ->(pointer_stays_bounded key cap p=true /\slot_below s key(w2n ws+cap)) \/excludes_site word_store_site divider_read_callee p=true).
{ intros p s R;induction R as[|p s q u At IH Edge];[left;auto|].
pose proof(path_code _ _ C _ _ At)as Cs.
destruct IH as[(P & B)|Ex];[|right;exact(exclusion_step _ _ divider_reads_closed _ _ _ _ Cs Edge Ex)].
assert(G:FLOOKUP(globals s)workspace_key=Some(ValWord ws))by(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ C Stable At));exact W).
destruct Edge;cbn[pointer_stays_bounded]in P;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end.
- left;split;[assumption|intros w L];unfold has_word in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L.
destruct(decide _)as[Eq|Ne];[subst x|apply B;exact L].
injection L as L;subst val;eapply(bound_pointer_decl s ws key cap e w);eassumption.
- left;auto.
- left;split;[assumption|eapply pointer_slot_run;[|eassumption|exact Logic.I|exact B];eassumption].
- left;destruct(negb _);auto.
- right;assert(Allow:divider_read_callee f=true)by(destruct kind as[[dst handler]|];[destruct dst,handler|];try discriminate P;exact P).
match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>exact(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ Cs A Allow)end.
- right;match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>exact(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ Cs A ltac:(assumption))end.
- left;auto.
- left;split;[exact P|eapply pointer_slot_run;[exact P|eassumption| |exact B]].
match goal with H:_=None \/_=Some panSem.Continue|-_=>destruct H as[->| ->];exact Logic.I end.
- destruct dst;discriminate P.
- left;split;[assumption|intros w L];unfold has_word in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[Eq|Ne];[subst;exfalso;match goal with X:negb(bool_decide _)=true|-_=>rewrite bool_decide_eq_true_2 in X by reflexivity;discriminate X end|apply B;exact L]. }
intros a e u R;destruct(All _ _ R)as[(_ & B)|Ex];[exact B|discriminate Ex].
Qed.
End QcLL.

Module QcLM.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbX Qay.
Definition divider_entry_mark(p:prog 64):=match p with
|Dec i One _ (Dec j One _ (Seq (If(Cmp asm.Equal(Var Local n)(panLang.Const w)) (Dec d One (panLang.Load One (Var Local v)) (Dec k One _ _)) _) (Dec un One _ (Dec vn One _ _))))=>
bool_decide(i=strlit "i" /\j=strlit "j" /\n=strlit "n" /\d=strlit "d" /\v=strlit "v" /\k=strlit "k" /\un=strlit "un" /\vn=strlit "vn" /\w=n2w 1)|_=>false end.
Definition divider_entry_name f:=bool_decide(f=strlit "divmnu").
Example divider_entry_shape:divider_entry_mark(function_body guestFn_divmnu)=true /\
forallb(declaration_origin divider_entry_mark divider_entry_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent divider_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. split;[reflexivity|split].
- vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Theorem divider_empty_temporaries {F}(s en:state 64 F):code s=guest_table ->
reached scan_body s (function_body guestFn_divmnu)en ->
forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->FLOOKUP(locals en)key=None.
Proof.
intros C R key Member;destruct divider_entry_shape as(Mark & Decls & Parents).
destruct(reached_incoming divider_entry_mark(fun _=>false)divider_entry_name Decls Parents scan_body s en (function_body guestFn_divmnu) C eq_refl eq_refl R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Filt & _ & (vs & A & Look & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Filt;subst f.
assert(Fn:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as LS SH;subst|discriminate Look].
destruct vs as[|a [|b [|c [|d [|e [|f rest]]]]]];
destruct Member as[<-|[<-|[<-|[<-|[]]]]];reflexivity.
Qed.
End QcLM.

Module Qcib.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL.
Import Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbuK QbFP QZ Qgt Qzl.
Import QaM QbuL Qo7 Qlx QcR.
Import Qbjg QaT.
Import Qbl7 Qzo QBf QAZ QCI.
Import QC9.
Import Qb8x.
Import QbO2 Qb0Z Qcuy QcLL QcLM QcT Qah Qchn QalM.
Import lemmas.
Theorem long_divider_workspace {F}(s:state 64 F)ws addr:
mapped s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
long_divisor_frame Qvt.scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length Cap Run.
set(div:=function_body guestFn_divmnu)in *.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Stable:keeps_key workspace_key post_workspace_function div=true)by reflexivity.
assert(We:FLOOKUP(globals en)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked Qvt.scan_body s div en (proj1 M) eq_refl At));exact W. }
pose proof(divider_empty_temporaries s en (proj1 M) At)as Fresh.
assert(Free:forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->forall cap,slot_below en key cap).
{ intros key In bound w H;unfold has_word in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->
forall a e u,reached div en (panLang.Store a e)u ->slot_below u key(w2n ws+off)).
{ intros key off Choices;apply(bounded_pointer_stores en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+ intros w H;unfold has_word in Q,H;rewrite Q in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ intros w H;unfold has_word in R,H;rewrite R in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ apply Free;simpl;auto.
+ apply Free;simpl;auto. }
destruct(divider_index_audited (F:=F) m n Length Cap)as(I & J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en (panLang.Store a e)u ->divider_counter_state k m n 0 16 u).
{ intros k K;assert(S:divider_counter_state k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto) 16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(typed_division_frame en out (w2n ws) addr (Some(panSem.Return ret)) C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _ (or_introl eq_refl) _ _ _ Site)as(_ & Mu & Nu & Ui).
unfold division_limits,division_variables in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as <-;exact(Ptrs _ _ (or_introl(conj eq_refl eq_refl)) _ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_introl(conj eq_refl eq_refl))) _ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as <-;unfold has_word in H,Nu;rewrite Nu in H;injection H as <-;cbn[relative_bound fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as <-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as <-;exact(proj2(proj2(proj2(proj2(Idx _ (or_intror eq_refl) _ _ _ Site))) _ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as <-;unfold has_word in H,Mu;rewrite Mu in H;injection H as <-;cbn[relative_bound fst snd];lia|discriminate Bound].
Qed.
End Qcib.

Module Qcic.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL.
Import Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbuK QbFP QZ Qgt Qzl.
Import QaM QbuL Qo7 Qlx QcR.
Import Qbjg QaT.
Import Qbl7 Qzo QBf QAZ QCI.
Import QC9.
Import Qb8x.
Theorem digit_wrapper_region {F}(s t:state 64 F) ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=8 ->w2n ws+640<=w2n addr ->
long_divisor_frame scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm (j & limb & J & Read & Nz) Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(q & z & Q & T1 & ->).
change(eval s(workspace_address 216)=Some q) in Q;rewrite(workspace_address_eval s ws 216 W) in Q;injection Q as <-.
destruct(returned_decl _ _ _ _ _ _ _ T1) as(r & z2 & Rr & T2 & ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(workspace_address 352)=Some r) in Rr;rewrite(workspace_address_eval st ws 352 W) in Rr end;injection Rr as <-.
destruct(returned_decl _ _ _ _ _ _ _ T2) as(v & z3 & Pv & T3 & ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(workspace_address 560)=Some v) in Pv;rewrite(workspace_address_eval st ws 560 W) in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Reach:reached scan_body s order_header h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(workspace_address_eval s ws 216 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 352 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 560 W)|reflexivity]]. }
assert(Slots:has_word h(strlit "q")(ws+n2w 216)%w /\has_word h(strlit "r")(ws+n2w 352)%w /\has_word h(strlit "v")(ws+n2w 560)%w /\has_word h(strlit "u")u /\has_word h(strlit "m")m /\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d")) by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh & Rh & Vh & Uh & Mh & D).
assert(Nh:divisor_nonzero h(strlit "d")) by(exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr) as Fit.
eapply(division_header_frame h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite frame_slot_offset by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.
End Qcic.

Module QCR.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.

Import QcT QA0 Qzl.
Definition digit_dest (numerator:bool):=strlit(if numerator then "u" else "v").
Definition digit_input (numerator:bool):=strlit(if numerator then "a" else "d").
Definition digit_buffer_offset (numerator:bool):N:=if numerator then 424 else 560.
Definition pack_call(numerator:bool):prog 64:=panLang.Call(Some(None,None))(strlit "u256_to_digits")[Var Local(digit_dest numerator);Var Local(digit_input numerator)].
Definition pack_call_mark num(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;Var Local x]=>bool_decide(f=strlit "u256_to_digits" /\k=digit_dest num /\x=digit_input num)
|_=>false end.
Definition pack_cont (num:bool):=if num then packed_call_site else scan_pair.
Definition pack_parent num:=Dec(digit_dest num)One(workspace_address(digit_buffer_offset num))(Seq(pack_call num)(pack_cont num)).
Example pack_buffer_route num:unique_route [declaration_tail;seq_first](pack_call_mark num)(pack_parent num)(pack_call num).
Proof. destruct num;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_pack_buffer {F}num(start s:state 64 F)ws:
code start=guest_table ->reached QG.entry_call start(pack_call num)s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
has_word s(digit_dest num)(ws+n2w(digit_buffer_offset num))%w.
Proof.
intros C Site W;destruct(recover_route _ _ _ _ _ _ (pack_buffer_route num) C Site)
as(p & At & b & t & [= <-] & Edge & q & u & [= <-] & Step & _ & ->).
inversion Edge;subst;inversion Step;subst.
match goal with A:eval ?st ?e=Some ?v|-_=>change(eval st(workspace_address(digit_buffer_offset num))=Some v)in A;assert(G:FLOOKUP(globals st)workspace_key=Some(ValWord ws))by exact W;rewrite(workspace_address_eval st ws _ G)in A;injection A as <- end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
all:destruct num;discriminate.
Qed.
End QCR.

Module QCA.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qlx Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut Qbn QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import QbX Qay.
Import QCR QaA QaV Qan.
Definition validation_callees f:=existsb(fun x=>bool_decide(f=strlit x))
["alloc";"bit_length64";"calculate_base_fee_per_gas";"calculate_blob_gas_price";"calculate_excess_blob_gas";"check_gas_limit";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"encode_header";"header_hash";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"memcpy";"memeq";"memzero";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"taylor_exponential";"trap_with";"u256_add";"u256_bit_length";"u256_byte_length";"u256_div";"u256_divmod";"u256_eq";"u256_from_word";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_be_min";"u256_to_digits";"udiv";"udivmod";"validate_header"].
Definition digit_pack_mark p:=pack_call_mark true p ||pack_call_mark false p.
Definition forbidden_digit_parent(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>
if decide(f=strlit "digits_divmod")then negb(packed_call_marker p)else
if decide(f=strlit "u256_to_digits")then negb(digit_pack_mark p)else false
|_=>false end.
Example validation_digit_sites:
forallb(excluded_entry forbidden_digit_parent validation_callees)(functions guestAst)=true /\
excludes_site forbidden_digit_parent validation_callees header_body=true /\
guest_sites digit_pack_mark QG.entry_call=[pack_call false;pack_call true] /\
guest_sites packed_call_marker QG.entry_call=[packed_call_site].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pack_body_mark(p:prog 64):=match p with
|Seq(panLang.Store(Var Local k)(Op asm.And[RField 0 (Var Local a);panLang.Const w]))_=>
bool_decide(k=strlit "p" /\a=strlit "a" /\w=n2w 4294967295)|_=>false end.
Definition wrapper_body_mark(p:prog 64):=match p with
|Dec q One (Op asm.Add [Var Global g;panLang.Const w]) (Dec r One _ (Dec v One _ _))=>
bool_decide(q=strlit "q" /\g=strlit "u256_ws" /\w=n2w 216 /\r=strlit "r" /\v=strlit "v")|_=>false end.
Definition digits_callee(pack:bool):=strlit(if pack then "u256_to_digits" else "digits_divmod").
Definition digits_body(pack:bool):=if pack then function_body guestFn_u256_to_digits else Qvt.scan_body.
Definition digits_body_mark(pack:bool):=if pack then pack_body_mark else wrapper_body_mark.
Example digits_body_origin pack:let mark:=digits_body_mark pack in mark(digits_body pack)=true /\mark header_body=false /\
forallb(declaration_origin mark(fun f=>bool_decide(f=digits_callee pack)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent mark(fun _=>false))(fun _=>true)header_body=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem validator_digit_caller {F}pack(start en s:state 64 F):
code start=guest_table ->reached QG.entry_call start header_body en ->reached header_body en (digits_body pack)s ->
exists p u args ls rt,reached QG.entry_call start p u /\reached header_body en p u /\
(if pack then p=pack_call false \/p=pack_call true else p=packed_call_site) /\
calls_here p (digits_callee pack)args /\QJ.entry_call u(digits_callee pack)args(digits_body pack)ls rt /\
s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark & Off & Decls & Parents & No);pose proof(path_code _ _ C _ _ Root)as Ce.
destruct(reached_incoming (digits_body_mark pack)(fun _=>false)(fun f=>bool_decide(f=digits_callee pack)) Decls Parents _ en s _ Ce No Off R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed & Safe & Packs & Wrappers).
pose proof(excluded_reach _ _ Closed header_body en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:digit_pack_mark p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(digit_pack_mark site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected digit_pack_mark _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:packed_call_marker p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(packed_call_marker site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected packed_call_marker _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
End QCA.

Module QCS.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import Qab Qbn QZ Qcib Qcic QcT QCR Qlx QaM.
Lemma pack_frame_at_caller {F}num(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached QG.entry_call start(pack_call num)call ->
QJ.entry_call call(strlit "u256_to_digits")[Var Local(digit_dest num);Var Local(digit_input num)](function_body guestFn_u256_to_digits)ls rt ->
FLOOKUP(globals call)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(function_body guestFn_u256_to_digits,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site (vs & Args & L & _) W Fit Run;pose proof(reached_pack_buffer num start call ws (proj1 M) Site W)as Ptr.
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;destruct(FLOOKUP(locals call)(digit_input num))as[v|]eqn:V;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite(path_code _ _ (proj1 M) _ _ Site)in L;destruct(point_dispatch _ _ _ _ Fn _ _ _ _ L)as(_ & ->).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(P:has_word entry(strlit "p")(ws+n2w(digit_buffer_offset num))%w)by reflexivity.
apply(fixed_stores_sound _ _ _ digit_offsets entry mid _ addr (Some(panSem.Return ret)) P);[|exact Run].
intros off Member Eq;assert(S:off<=56)by(simpl in Member;intuition lia).
assert(O:digit_buffer_offset num<=560)by(destruct num;cbn[digit_buffer_offset];lia).
pose proof(w2n_lt addr)as Hi;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(rewrite ?frame_slot_offset by lia;lia);lia.
Qed.
Lemma packed_wrapper_at_caller {F}(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached QG.entry_call start packed_call_site call ->
QJ.entry_call call(strlit "digits_divmod")[local_arg "u";panLang.Const(n2w 8);local_arg "b"] Qvt.scan_body ls rt ->
FLOOKUP(globals call)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(Qvt.scan_body,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site (vs & Args & Lookup & _) Ws Room Run;pose proof(path_mapped _ _ _ _ M Site)as Mc.
pose proof(reached_denominator_nonzero start call (proj1 M) Site)as(j & limb & J & Read & Nz).
cbn[OPT_MMAP local_arg eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)(strlit "b"))as[b|]eqn:B;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qvt.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Fn in Lookup;destruct(_ && _)%bool eqn:Sh;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(shaped_one inp (eq_sym Shape))as[u ->].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:divisor_nonzero en(strlit "d")).
{ exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
unfold en;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read. }
exact(digit_wrapper_region en mid ws u (n2w 8) addr ret Mc Ws eq_refl eq_refl D (N.le_refl _) Room (long_divider_workspace en ws addr Mc Ws Room)Run).
Qed.
End QCS.

Module QbuM.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qiu Qkt QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.

Import Qo7 Qaj QaC Qem Qes Qbs Qyz QAu QuR Qut QaB.
Import Qaa QAY Qvt Qzl Qtu.
Import QAL QAZ QBf.
Import Qzo Qcp Qa0 Qbq Qbm.
Import QBO QG QN.
Import QA0.
Import Qab Qbn QZ Qcib Qcic QcT QCR Qlx QaM.
Import QCA QCS Q2u Qgi Qan.
Lemma validator_division_frame {F}(start en:state 64 F)ws:
mapped start ->reached QG.entry_call start header_body en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->header_digit_words en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached header_body en p call ->FLOOKUP(globals call)workspace_key=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked header_body en p call (path_code _ _ (proj1 M) _ _ Root) eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(validator_digit_caller true start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
assert(S:exists num,p=pack_call num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_ <-];exact(pack_frame_at_caller num start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
- assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qvt.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(validator_digit_caller false start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
subst p;destruct Here as[_ <-];exact(packed_wrapper_at_caller start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
Qed.
End QbuM.

Module Qgq.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import QdaO QbuM.
Theorem initialized_validated_block_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists out hdr,reached QG.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_block_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & out & hdr & ws & Root & W & Visit & Next & Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(validator_division_frame start en ws M Root W))]].
Qed.
End Qgq.

Module Qgj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Import Qax QfP QfI QfJ Qdz Qbu Qb7 Qek QaDb Qdy Qai QsZ Qiy QlA Qih.
Theorem environment_crosses_execute:system_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition environment_marker(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f [panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem environment_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start environment_setup s ->lower<=clock s ->guest_arenas s.
Proof. intros M B Prior Saved At Cut;eapply(paired_source_arena environment_marker start s environment_setup lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qgj.

Module Qgs.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import QdS QkT Qhn.
Theorem initialized_execute_suffix_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists t hdr,reached QG.entry_call start execute_suffix t /\reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_validated_block_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Site & Next & (floor & Ptr & Low & High) & Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & _);destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg).
exists t,hdr;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))]. }
apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _)).
- rewrite <-(f_equal snd Mg:globals last=globals t);exact(run_keeps_key _ _ (proj1 Qek.block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms) eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia.
Qed.
End Qgs.

Module QacN.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QaRp QcD QbgS Qer.

Import QeZ Qat Qae QfY Qad Q4s Qba.
Import Q6s Qjc QaG QaiT Qctl QaN QdS QeU QkT Qhn QjB.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition block_factory_name k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition block_factory_floor:=add_arena_routine table_floor_env(strlit "lst_new").
Lemma block_factory_floor_sound {F} low:@credit_env(allocated_through low) F block_factory_floor.
Proof. exact(@extend_credit_env _ (unrelated_heap_floor low) F table_floor_env (strlit "lst_new") (table_floor_env_sound low)). Qed.
Lemma block_factory_frame {F}k(s t:state 64 F)args pc ls sh ret low frame:
mapped s ->QJ.entry_call s(block_factory_name k)args pc ls sh ->allocated_through low(globals s) ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->allocated_through low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs & Args & L & Tick);rewrite(proj1 M)in L.
split.
- apply(block_factory_floor_sound low (block_factory_name k) ltac:(destruct k;vm_compute;reflexivity) vs pc ls sh L (dec_clock s) t ret M Floor Run).
- destruct Floor as(hp & Heap & Lo & Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+ rewrite(allocating_call_memory _ _ _ _ (dec_clock s) t ret L (proj1 M) Run);exact Held.
+ destruct(fresh_constructor_entry ListHeader s args pc ls sh (proj1 M) Call)as(-> & cap & Cap).
exact(fresh_list_frames_heap (set_locals ls(dec_clock s)) t hp cap ret frame (proj1 M) Heap Hi Cap Run Below Held).
+ destruct(fresh_constructor_entry HashTableHeader s args pc ls sh (proj1 M) Call)as(-> & key & cap & Key & Cap).
exact(fresh_table_frames_heap (set_locals ls(dec_clock s)) t hp key cap ret frame (proj1 M) Heap Hi Key Cap Run Below Held).
Qed.
End QacN.

Module Qfz.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qcp QgC QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QaRp QcD QbgS Qer.

Import QeZ Qat Qae QfY Qad Q4s Qba.
Import QacN QcN QaG QaN ProtectedGlobal QaW.
Definition prior_words (low:N) (m:word_heap):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low; holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition block_output_layout {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals s) /\sponge_block_table s hdr.
Lemma block_factory_globals {F}k(s t:state 64 F)args pc ls sh ret:
code s=guest_table ->QJ.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall key,key=strlit "bo" \/ key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C (vs & _ & L & _) Run key K;rewrite C in L.
refine(preserves_key_sound key 4 (block_factory_name k) _ vs pc ls sh L (set_locals ls(dec_clock s)) t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma factory_output_layout {F} k(s t:state 64 F)args pc ls sh ret hdr bo:
mapped s ->block_output_layout s hdr bo ->QJ.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->block_output_layout t hdr bo.
Proof.
intros M (Bo & Low & Floor & Tab) Call Run.
destruct(block_factory_frame k s t args pc ls sh ret (w2n bo+88) (prior_words (w2n bo+88)(memory s)) M Call Floor ltac:(auto) ltac:(intros a A;reflexivity) Run)as(Ft & Mem).
pose proof(block_factory_globals k s t args pc ls sh ret (proj1 M) Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(sponge_block_table_frame s t hdr hdr Tab (N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma output_store_layout {F}(s t:state 64 F)hdr bo off value:
mapped s ->block_output_layout s hdr bo ->off<88 ->evaluate(Store(gas_addr(strlit "bo")off)value,s)=(None,t) ->block_output_layout t hdr bo.
Proof.
intros M (Bo & Low & Floor & Tab) Off Run;destruct Floor as(hp & H & End & Cap).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold allocated_through;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(store_above s t (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End Qfz.

Module Qf9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Import QacN Qfz QbF QfP.
Definition bal_initialization_site:=checked_suffix "bal_init" output_tail.
Definition output_table_route(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->block_output_layout s hdr bo ->reached p s sysbody sys ->
exists t,reached p s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\block_output_layout t hdr bo.
Lemma output_route_stop:output_table_route bal_initialization_site.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma output_route_store off value q:off<88 ->output_table_route q ->output_table_route(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) (Store(gas_addr(strlit "bo")off)value) _ _ _ (proj1 M) eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo (mapped_preserved _ _ _ _ E M)(output_store_layout _ _ _ _ _ _ M Layout Small E) Tail)as(t & At & Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma output_route_factory k key sh args q:outside_system(block_factory_name k)=true ->output_table_route q ->
output_table_route(DecCall key sh (block_factory_name k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(factory_output_layout k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(mapped_preserved _ _ _ _ E M)as Map; lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t & At & Rest) end end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem output_crosses_factories:output_table_route output_tail.
Proof. repeat first[apply output_route_stop|apply output_route_store;[vm_compute;reflexivity|]|apply(output_route_factory BlockAllocate);[reflexivity|]|apply(output_route_factory BlockList);[reflexivity|]]. Qed.
End Qf9.

Module QbO3.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Theorem initialized_execute_body_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists en hdr,reached QG.entry_call start block_body en /\reached block_body en (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals en) /\sponge_block_table en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_execute_suffix_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Visit & Next & T).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QbO3.

Module QbBK.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN.
Import QbF Qal4 QJj QchQ Qax QbU.
Theorem initialize_output_table {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->sponge_block_table s hdr ->
evaluate(allocate_output,s)=(None,a) ->evaluate(clear_output,a)=(None,t) ->
let next:=heap_next hp(n2w 88) in
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\sponge_block_table t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B & Pa & Oa & Room).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Ma.
destruct(allocate_global_layout s a (strlit "bo") 88 hp (proj1 M)(proj1 P)(proj1(proj2 O)) ltac:(vm_compute;reflexivity) Alloc)as(_ & _ & _ & G).
pose proof(allocation_memory s a(strlit "bo")88 (proj1 M) Alloc)as Mem.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & rt & rv & mid & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity) eq_refl (proj1 Ma) L (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next hp(n2w 88)));lia) Body)as(Globals & Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold arena_pointers;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(sponge_block_table_frame s (set_locals(locals a)mid) hdr hdr T (N.le_refl _)).
+ change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+ rewrite(proj2(mapped_preserved _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+ intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End QbBK.

Module QgH.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import QbO3 QbBK QbF Qal4 Qgj QFi Qdy Qai QsZ Qiy QlA Qih.
Theorem initialized_cleared_block_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists t hdr bo hp fp sp,reached QG.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End QgH.

Module QaJI.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7 Qoc.
Import Qbw QY QaD.

Import QaA Qaj Qah Qt7 QiS.
Import Qps.
Import Qb8.
Import QaJ Qdl.
Import Qb9 Qam.
Record field_allocation:= { field_spec:record_table; field_start:word 64; field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F) base (lo hi:word 64) plan:Prop:=
match plan with
|[]=>w2n lo<=w2n hi
|f::more=>w2n lo<=w2n(field_start f) /\stored_record_table s base(field_start f)(field_limit f)(field_spec f) /\
w2n(field_limit f)<=w2n hi /\allocated_fields s base(field_limit f)hi more end.
End QaJI.

Module QaI8.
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
Import QaA Qa3 QT Qat QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition builder_buffer_tail:prog 64:=Seq(allocated_global "bal_key_buf"(panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma builder_buffer_result {F}(s t:state 64 F) hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(builder_buffer_tail,s)=(Some(panSem.Return ret),t) ->
let stop:=heap_next hp(n2w 64) in heap_ptr_at t stop /\w2n hp+64<=w2n stop<=w2n heap_limit /\
aligned 3 stop /\memory t=memory s /\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold builder_buffer_tail in Run;destruct(returning_sequence(allocated_global "bal_key_buf" _) _ s t ret eq_refl Run) as(u & A & Tail).
destruct(returning_sequence(Assign Global(strlit "bal_index")(panLang.Const(n2w 0))) _ u t ret eq_refl Tail) as(z & Assign & End).
rewrite evaluate_eqn in Assign;cbn [evaluate_body eval] in Assign;destruct(is_valid_value _ _ _ _) in Assign;[injection Assign as <-|discriminate Assign].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
unfold allocated_global in A;rewrite evaluate_eqn in A;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)]) as[[p [ls rt]]|] eqn:L;[|discriminate A].
destruct(clock s=?0) eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s))) as[[r|]fin] eqn:Body;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(heap_alloc_return en fin (n2w 64) v C eq_refl Body) as(h & Hp & Room & Bound & -> & Mem & Gl).
change(heap_ptr_at s h) in Hp;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(HP:heap_ptr_at fin(heap_next hp(n2w 64))) by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP ((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim) Bound)|split;[unfold heap_next;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP ((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaI8.

Module QaKq.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QaD QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qeb Qb9.


Import QaJI QaJ Qdl QaR Qbw Qjb Qax.
Import Qi7 QjB.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Definition global_table_constructor name size half:prog 64:=
Call(Some(Some(Global,name),None))(strlit "htab_new")(constructor_operands size half).
Lemma global_table_created {F}(s t:state 64 F) name hp size stride half:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
name<>strlit "heap_ptr" ->table_constructor_ok size stride half=true ->
evaluate(global_table_constructor name size half,s)=(None,t) ->
FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,created_table t hp stop size stride) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold global_table_constructor in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body constructor_operands extra.OPT_MMAP eval] in Run.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn [length map combine option.OPTION_BIND] in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0) eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st) in Run end.
destruct(evaluate(builder_new_body,en)) as[[r|]fin] eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _) in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
injection Run as <-.
destruct(returned_record_constructor en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body) as(-> & stop & Ptr & A & Bounds & Tab).
split;[cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+ unfold heap_ptr_at;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+ split;[exact A|split;[exact Bounds|]].
eapply empty_owned_frame;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(fresh_table_keeps_cell en fin hp _ a M H Lim B Body).
Qed.
End QaKq.

Module Qd3.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QaD QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qeb Qb9.


Import QaJI QaJ Qdl QaR Qbw Qjb Qax.
Import Qi7 QjB.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Import Qa3 QaA QaT QgO.
Import QaI8 QaKq Qah QiS.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with []=>builder_buffer_tail|r::rs=>
Seq(global_table_constructor(builder_name r)(builder_size r)32)(builder_steps rs) end.
Definition builder_rows:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].


Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with []=>true|r::rs=>
negb(bool_decide(builder_name r=strlit "heap_ptr")) &&table_constructor_ok(builder_size r)(builder_stride r)32 &&
forallb(entry_ok(builder_name r)field_constructors)(functions guestAst) &&
keeps_key(builder_name r)field_constructors(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows builder_rows=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=
match rows with []=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\
w2n lo+88<=w2n stop /\empty_owned_table s stop lo(builder_size r)(builder_stride r)no_segments /\
initialized_builder_tables s stop buf rs end.
Theorem builder_sequence_result {F} rows(s t:state 64 F) hp ret:
check_builder_rows rows=true ->mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->
exists buf stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(builder_buffer_result s t hp ret (proj1 M) H Lim Run) as(P & End & A & Mem & Buf).
exists hp,(heap_next hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn [check_builder_rows] in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok] Closed] Keeps] & More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr") by(intro Bad;apply (proj2(bool_decide_spec _)) in Bad;congruence).
destruct(returning_sequence(global_table_constructor(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run) as(u & E & Tail).
destruct(global_table_created s u _ hp _ (builder_stride row)32 M H Low Lim Al Ne Ok E) as(G & (hi & Ptr & A & Room & Created) & Old).
destruct(IH u hi More (mapped_preserved _ _ _ _ E M) Ptr ltac:(lia) ltac:(lia) A Tail) as(buf & stop & Stop & Align & Heap & BufAl & End & Buf & Layout & Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+ exists hi;split;[rewrite(run_keeps_key _ _ Closed (builder_steps rs,u) (proj1(mapped_preserved _ _ _ _ E M)) Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(empty_owned_frame u t hi hi hp _ _ _ Created (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail)) Frame).
+ intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem builder_initialization {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(function_body guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->
exists buf stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf builder_rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(builder_sequence_result builder_rows s t hp ret builder_rows_checked). Qed.
End Qd3.

Module Qb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qa0 Q1F.
Import QiS Qa3 Qfz Qf9 Qd3 Qgj Qb4 QfJ Qax QaDb Qfs Qdy Qai QsZ Qiy QlA Qih.
Definition beacon_call_site:=checked_suffix "process_unchecked_system_transaction" bal_initialization_site.
Definition bal_call:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:bal_initialization_site=Seq bal_call(Seq panLang.Skip beacon_call_site).
Proof. reflexivity. Qed.
Lemma bal_site_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start bal_initialization_site s ->lower<=clock s ->guest_arenas s.
Proof. intros M B Prior Saved At Cut;eapply(paired_source_arena (before_call "bal_init") start s bal_initialization_site lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma returning_bal_table {F}(s t:state 64 F)hdr bo:
mapped s ->guest_arenas s ->block_output_layout s hdr bo ->evaluate(bal_call,s)=(None,t) ->block_output_layout t hdr bo.
Proof.
intros M (hp & fp & sp & P & O) (Bo & Low & (floor & Ptr & End & Hi) & Tab) Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(builder_initialization en mid hp rv M (proj1 P)(proj1 O) Hi (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)as(buf & stop & Stop & Al & Lo & _ & Space & _ & _ & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,en) (proj1 M) _ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(sponge_block_table_frame s (set_locals(locals s)mid) hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qb1.

Module Qgv.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import QbO3 QbBK QbF Qgj QFi Qdy Qai QsZ Qiy QlA Qih.
Import QJj Qdj Qawd QuZ QZ Qae Qal4 QaD.
Import alignment.
Lemma output_request_count_zero {F} (s t:state 64 F) bo:
code s=guest_table ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->
evaluate(clear_output,s)=(None,t) ->
gas_cell t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
destruct(clear_word_call s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look A Room Body) as (G & _).
unfold lookup_code in Look;rewrite C,memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(zeroed_word_range 88 st mid bo ret ltac:(vm_compute;reflexivity) eq_refl eq_refl eq_refl A Room Body) as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.


Theorem initialized_request_count_zero input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists t hdr bo hp fp sp,reached QG.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\leaf_table_slot t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(heap_next bo(n2w 88)));lia).
assert(Z:gas_cell t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(allocate_output,s)=(None,?allocated),Clear:evaluate(clear_output,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(output_request_count_zero allocated t bo (proj1(mapped_preserved _ _ _ _ A Ms)) G Al Range Clear)end. }
assert(Word:leaf_table_slot t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;lia).
apply heap_word_access;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End Qgv.

Module Qajw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaL QJ Qat QN Qaf Qdq QaA Ql5 Qhk Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import QafO QdP Qfx Qae Qw0 QaN Qad Qan Qaf.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Example account_heap_checked:tx_heap_env(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst guest_table tx_heap_env.
End Qajw.

Module QU6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qg5 Qi7 Qjb QcC Qdi Qaf Qax.
Import QAl QcN.
Lemma block_read_owner_frame {F}(s t:state 64 F)base bs tab:
block_read_layout s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->block_read_layout t base bs tab.
Proof.
intros(Bs & Slot & B & Gap & TEnd & Shape) Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Same;[exact(proj2 Slot)|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Ready & Count & Twice & Min & Ak & An & Ao & End)].
+ left;apply(empty_header_transport s t base base tab _ _ _ Empty (N.le_refl _) Dom).
intros off O;unfold gas_cell;rewrite Same;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia].
+ right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Low & High).
pose proof Ready as ((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
destruct Member as[(-> & _)|[(-> & _)|[(-> & _)|(-> & _)]]];lia.
Qed.
End QU6.

Module QTV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QAl.
Import Qi7.
Lemma block_read_layout_larger {F}(s:state 64 F)hp next bs tab:block_read_layout s hp bs tab ->w2n hp<=w2n next ->block_read_layout s next bs tab.
Proof.
intros(B & Slot & Low & Gap & Fit & [Empty|Live]) H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(empty_owned_frame s s hp next tab 20 24 no_segments Empty H eq_refl);auto.
- right;destruct Live as(ks & ns & ord & half & pos & n & Ready & Lim & Count & Min & Ak & An & Ao & Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End QTV.

Module Qaka.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qba Quy Qpi Qes Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qq5 Qw0 Qcy QbQ QaA QaN.
Import Qah Qmw QAl QU6 QTV Qek QdS.
Theorem optional_return_block_slice {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp limit bs tab,heap_ptr_at z hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout z limit bs tab ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\block_read_layout t limit bs tab.
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(block_read_layout u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
apply(block_read_owner_frame b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia].
exact(run_keeps_key _ _ (proj1 Qek.block_pointer_after_init) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End Qaka.
