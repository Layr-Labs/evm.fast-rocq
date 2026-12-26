From Candidate Require Import ProofBatch0070 ProofBatch0040 ProofBatch0051 ProofBatch0046 ProofBatch0053 ProofBatch0054 ProofBatch0012 ProofBatch0002 ProofBatch0000 ProofBatch0039 ProofBatch0024 ProofBatch0044 ProofBatch0003 ProofBatch0011 ProofBatch0013 ProofBatch0038 ProofBatch0059 ProofBatch0064 ProofBatch0010 ProofBatch0037 ProofBatch0006 ProofBatch0028 ProofBatch0055 ProofBatch0057 ProofBatch0032 ProofBatch0023 ProofBatch0063 ProofBatch0065 ProofBatch0047 ProofBatch0021 ProofBatch0007 ProofBatch0001 ProofBatch0035 ProofBatch0033 ProofBatch0018 ProofBatch0004 ProofBatch0022 ProofBatch0029 ProofBatch0041 ProofBatch0067 ProofBatch0042 ProofBatch0019 ProofBatch0069 ProofBatch0009 ProofBatch0036 ProofBatch0056 ProofBatch0025 ProofBatch0026 ProofBatch0014 ProofBatch0008 ProofBatch0005 ProofBatch0043 ProofBatch0049 ProofBatch0045 ProofBatch0050 ProofBatch0052 ProofBatch0020 ProofBatch0034 ProofBatch0058 ProofBatch0031 ProofBatch0066 ProofBatch0060 ProofBatch0068 ProofBatch0027 ProofBatch0030 ProofBatch0048 ProofBatch0061.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1600.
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
Import Qz1227 Qzd78.
Import Qz15fd Qz15ff.
Theorem journal_updates_storage_registry {F}(s t:state 64 F)hp log outer inner pre post key value ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->truncate_row s hp inner ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->apart_from(fun b n=>b=log /\n=journal_bytes)inner ->
apart_from(instance_segments outer)inner ->mapped s ->has_word s(strlit "t")(table_address inner) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(root_known_empty s(table_address inner) \/resident_table_query(table_address inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)) ->
owned_terminal_table s(table_address outer)bits(registered_storage_table(List.app pre(inner::post))) ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top updated,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\truncate_row t top outer /\
table_address updated=table_address inner /\table_bytes updated=table_bytes inner /\truncate_row t top updated /\
owned_terminal_table t(table_address outer)bits(registered_storage_table(List.app pre(updated::post))) /\indexed_inner_values t outer(List.app pre(updated::post)).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Q Owned Run.
destruct(journal_preserves_outer_registry s t hp log outer inner(List.app pre(inner::post))key value ret Row(proj1 Inner)H Fit Bound J Cap Outside Inside Apart M T K V Owned Run)
as(top & Pt & Al & Size & R & O & I).
destruct(journal_linked_table_result s t hp log inner key value ret Inner H Fit Bound J Cap Inside Q M T K V Run)as(endp & updated & P & _ & _ & Addr & Width & Done).
unfold heap_ptr_at in P,Pt;rewrite Pt in P;injection P as <-.
assert(Change:forall v,registered_storage_table(List.app pre(inner::post))v ->registered_storage_table(List.app pre(updated::post))v).
{ intros v(src & In & Id & W);apply List.in_app_iff in In as[L|[E|Rest]].
- exists src;split;[apply List.in_or_app;left;exact L|auto].
- subst src;exists updated;split;[apply List.in_or_app;right;left;reflexivity|split;congruence].
- exists src;split;[apply List.in_or_app;right;right;exact Rest|auto]. }
pose proof(owned_terminal_mono t(table_address outer)bits _ _ Change O)as Registry.
exists top,updated;exact(conj Pt(conj Al(conj Size(conj R(conj Addr(conj Width(conj Done(conj Registry(indexed_values_of_terminals t top outer _ R Registry))))))))).
Qed.
End Qz1600.

Module Qz1601.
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
Theorem journal_linked_table_frame {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->segment_apart b n log journal_bytes ->
apart_from(fun c len=>c=b /\len=n)outer ->contained_word b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,table_address r=table_address outer /\table_bytes r=table_bytes outer /\truncate_row fin top r /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)r)).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|split;[|auto]]];apply(raise_row_bound fin next top outer);[exact(proj2(empty_linked_set en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(resident_query_truncate_result en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns & ord & ht & Ht & _ & Moved)].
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
End Qz1601.

Module Qz1602.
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
Import Qz1601 Qzd78.
Theorem journal_linked_table_peers {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->
truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(journal_linked_table_frame s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)
as(top & row & P & A & Size & Id & Width & Done & Sep & Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,instance_segments peer b n ->apart_from(fun c len=>c=b /\len=n)outer).
{ intros b n Seg c len d k [-> ->] D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(raise_row_bound t hp top peer);[|exact(proj1 Size)].
apply(truncate_row_segments s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n Seg)as(Low & Len & High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold segment_apart in *;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(row_segments_below s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End Qz1602.

Module Qz1603.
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
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz1600.
Import Qz1602 Qz135a.
Import Qz1601.
Lemma earlier_region_apart {F}(s:state 64 F)hp r (b:word64)n:
truncate_row s hp r ->w2n b+n<=w2n(table_address r) ->apart_from(fun c len=>c=b /\len=n)r.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _) Bound c len d k [-> ->] Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Theorem storage_value_keeps_older_region {F}(s t:state 64 F)hp log inner key ret b n:
truncate_row s hp inner ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun c len=>c=log /\len=journal_bytes)inner ->mapped s ->has_word s(strlit "inner")(table_address inner) ->has_word s(strlit "key")key ->
(root_known_empty s(table_address inner) \/resident_table_query(table_address inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)) ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address inner) ->segment_apart b n log journal_bytes ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros Inner H Fit Bound J Cap Inside M T K Q Low Len Prefix LogApart Run.
destruct(value_publication_prefix s t hp ret M H Fit Run)as(u & last & Mu & Loc & Gl & Span & Dom & Byte & Old & Write & End).
set(next:=heap_next hp(n2w 32))in *.
destruct(named_jset_run u last inner hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Words:forall r,reusable_instance_ready s hp r ->forall b len x,instance_segments r b len ->contained_word b len x ->memory en x=memory s x).
{ intros r(Base & W & Wide & Rep)c len x S Cell.
change(memory(state_frame en)x=memory s x);rewrite Entry;apply Old;pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide c len S);unfold contained_word in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
assert(Names:globals en=globals s |+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal (@globals 64 F)Entry)Gl).
assert(Ri:truncate_row en next inner)by exact(raise_row_bound en hp next inner(truncate_row_segments s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:root_known_empty en(table_address inner) \/resident_table_query(table_address inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)).
{ destruct Q as[Z|Res].
- left;unfold root_known_empty,gas_cell in *;rewrite(Words inner(proj1 Inner)(table_address inner)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp inner (table_address inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc & Fit' & Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(journal_linked_table_frame en fin next log inner key hp rv Ri
ltac:(unfold heap_ptr_at;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(state_frame en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(row_segments_below s hp inner (table_address inner)88 Inner(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite End,Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(earlier_region_apart en next inner b n Ri Prefix)Cell).
- change(memory(state_frame en)x=memory s x);rewrite Entry;apply Old;unfold contained_word in Cell;lia.
Qed.
End Qz1603.

Module Qz1604.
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

Import Qz2f5 Qz6ae.
Import Qz15d4 Qz52c Qzdb.
Lemma named_inner_constructor_count {F}(s t:state 64 F)name hp:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(named_inner_constructor name,s)=(None,t) ->leaf_table_slot t hp 24(n2w 0).
Proof.
intros M H Base Fit Al Run.
destruct(returning_local_call s t (Some name) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(returned_record_constructor en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity) eq_refl eq_refl Body)as(-> & top & New).
assert(After:created_table t hp top 32 32)by(change(created_table(state_frame t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr & A & Span & Empty).
destruct Empty as(ks & ns & ord & half & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _) & _);exact Count.
Qed.
End Qz1604.

Module Qz1605.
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


Import Qzc43 Qza05 Qz15fb Qz70 Qz4d Qz2a0 Qz63.
Import Qz15fc Qz1604.
Import Qz15db Qz15d4 Qz2f5 Qzd59 Qz99a.
Definition storage_selection_guard:exp 64:=Cmp asm.Equal (RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition storage_selection:prog 64:=If storage_selection_guard storage_write_miss (Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))).
Definition storage_selection_and_write:=Seq storage_selection value_publication_tail.


Import Qz696 Qz15e6 Qze1d Qze55 Qz15ee Qz15f0.
End Qz1605.

Module Qz1606.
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


Import Qzc43 Qza05 Qz15fb Qz70 Qz4d Qz2a0 Qz63.
Import Qz15fc Qz1604.
Import Qz15db Qz15d4 Qz2f5 Qzd59 Qz99a.
Import Qzd70 Qza12 Qz1605 Qz49 Qz15c4.
Definition initial_inner_lookup:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]
(Dec(strlit "inner")One(panLang.Const(n2w 0))storage_selection_and_write).
End Qz1606.

Module Qz1607.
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


Import Qzc43 Qza05 Qz15fb Qz70 Qz4d Qz2a0 Qz63.
Import Qz15fc Qz1604.
Import Qz15db Qz15d4 Qz2f5 Qzd59 Qz99a.
Import Qzd70 Qza12 Qz1605 Qz49 Qz15c4.
Import Qz1606 Qz15e6 Qze1d Qz15f0 Qz696 Qz689 Qz196.
Lemma registered_storage_lookup {F}(s t:state 64 F)hp outer prior addr ret:
mapped s ->truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
exists en fin,state_frame en=state_frame s /\state_frame t=state_frame fin /\
(forall k,k<>strlit "inner" ->k<>strlit "m" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\
(eval en storage_selection_guard=Some(ValWord(n2w 1)) \/exists src,List.In src prior /\table_bytes src=32 /\
FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address src)])).
Proof.
intros M Row Owned T Addr Run;unfold initial_inner_lookup in Run.
destruct(binding_returns_to_frame _ s s t _ _ _ _ _ ret(reached_root _ s)Run)
as(vs & b & ls & rt & val & z & last & Args & Look & _ & Get & _ & Rest & Exit).
assert(Sh:shape_of val=Comb[One;One]).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate,Get in Run;destruct(_ && _)%bool eqn:G in Run;[|discriminate Run];apply Bool.andb_true_iff in G as[G1 G2];apply bool_decide_spec in G1,G2;congruence. }
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T,Addr;rewrite T,Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(start:=x)in Get end.
pose proof(get_return_frame start z _ (proj1 M)Get)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & fin & V & Body & ->);injection V as <-.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin;refine(conj Frame(conj Exit(conj _(conj Body _)))).
- intros k N1 N2;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- assert(Name:FLOOKUP(locals en)(strlit "m")=Some val)by(unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(lookup_return_value start z val Get)as[E|(u & x & _ & _ & E)].
+ left;cbn[storage_selection_guard eval];rewrite Name,E;reflexivity.
+ right;destruct(shaped_pair val Sh)as(flag & value & Pair);pose proof E as Both;rewrite Pair in Both;injection Both as Flag Value;subst x.
assert(Found:evaluate(function_body guestFn_htab_get,start)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),z))by(rewrite <-E;exact Get).
destruct(outer_hit_owned start z (table_address outer)addr value _ (proj1 M)eq_refl eq_refl
(linked_outer_values s hp outer _ _ eq_refl Row Owned)Found)as(src & I & Id & Width).
exists src;split;[exact I|split;[exact Width|rewrite Name,Id;congruence]].
Qed.
End Qz1607.

Module Qz1608.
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


Import Qzc43 Qza05 Qz15fb Qz70 Qz4d Qz2a0 Qz63.
Import Qz15fc Qz1604.
Import Qz15db Qz15d4 Qz2f5 Qzd59 Qz99a.
Import Qzd70 Qza12 Qz1605 Qz49 Qz15c4.
Import Qz1606 Qz15e6 Qze1d Qz15f0 Qz696 Qz689 Qz196.
Definition storage_outer_load:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Definition storage_account_check:exp 64:=Cmp asm.Equal(Var Local(strlit "a"))(panLang.Const(n2w 1)).
Definition checked_storage_lookup:prog 64:=Seq(If storage_account_check(Raise(strlit "StateErr")(panLang.Const(n2w 3)))Skip)
(Dec(strlit "outer")One storage_outer_load initial_inner_lookup).
End Qz1608.

Module Qz1609.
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
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Definition storage_query_at {F}(s:state 64 F)hp r key:=
root_known_empty s(table_address r) \/resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r).
Lemma storage_query_at_frame {F}(s t:state 64 F)hp r key:state_frame t=state_frame s ->storage_query_at s hp r key ->storage_query_at t hp r key.
Proof. intros E [Z|Q];[left;change(root_known_empty(state_frame t)(table_address r));rewrite E;exact Z|right;exact Q]. Qed.
Definition storage_update_entry {F}(s:state 64 F)ts hp log outer prior addr key owns peers:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\leaf_table_slot s ts 32(table_address outer) /\
sourceBase<=w2n hp /\aligned 3 hp /\reusable_instance_group s hp owns(outer::peers) /\(forall b n,owns b n ->w2n b+n<=w2n hp) /\owns log journal_bytes /\
storage_query_at s hp outer addr /\truncate_row s hp outer /\heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\w2n log+journal_bytes<=dimword 64 /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(forall src,List.In src prior ->truncate_row s hp src /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments outer)src /\storage_query_at s hp src key) /\
owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior).
End Qz1609.

Module Qz160a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz7e Qze6 Qz3e.
Open Scope N_scope.

Import Qz191 Qz465.
Fixpoint normal_tail_target (mark:prog 64->bool) (keys:list mlstring) (p:prog 64) : option (prog 64) :=
if mark p then Some p else match p with
| Dec k _ _ b | DecCall k _ _ _ b =>
if existsb (fun x=>bool_decide(x=k)) keys then None else normal_tail_target mark keys b
| Seq a b=>if ordinary_with_bytes a && forallb (fun x=>framed x a) keys
then normal_tail_target mark keys b else None
| _=>None end.
Lemma normal_tail_path {F} mark keys p target : normal_tail_target mark keys p=Some target ->
forall (root:prog 64) (start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ same_slots keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn [normal_tail_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate].
destruct (bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
pose proof (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) as R.
destruct (IHp Q _ _ _ _ _ R Tail) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H);exact (unshadowed keys m st st val Keys k H).
- destruct (_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as [No Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] z] eqn:A.
+ injection E as -> ->;exfalso;exact (byte_flow_sound p1 No _ _ _ A).
+ pose proof (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) as R.
destruct (IHp2 Q _ _ _ _ _ R E) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H).
apply forallb_forall with (x:=k) in Fr;[exact (framed_sound _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock st=?0) eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T].
apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [r endst] eqn:Tail;injection E as -> _.
assert (Called:entry_call st m0 l b ls rt) by (exists vs;auto).
pose proof (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) as R.
destruct (IHp Q _ _ _ _ _ R Tail) as (u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite (Slots k H);eapply unshadowed; eassumption.
Qed.
End Qz160a.

Module Qz160b.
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
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz50 Qz19d Qz2c8 Qz51 Qz1af Qz160a Qz3a2 Qzd95 Qz248 Qzdb.
Definition evm_key_name:=strlit "evm_key_buf".
Definition evm_key_site(p:prog 64):=match p with Seq(Call(Some(Some(Global,g),None)) _ _) _=>bool_decide(g=evm_key_name)|_=>false end.
Definition evm_key_tail:=Seq(allocate_global_bytes evm_key_name 32)(Seq(allocate_global_bytes(strlit "pre_hdr_buf")96)(panLang.Return(panLang.Const(n2w 0)))).
Lemma evm_key_prefix_checked:normal_tail_target evm_key_site [](function_body guestFn_evm_init)=Some evm_key_tail /\marked_check checkpoint_env [](before_mark evm_key_site(function_body guestFn_evm_init))=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem evm_initializer_installs_key {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)evm_key_name=Some(ValWord key) /\heap_ptr_at t hp /\
w2n key+32+96<=w2n hp<=w2n heap_limit.
Proof.
intros M A Run;destruct evm_key_prefix_checked as(Checked & Good).
destruct(normal_tail_path _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(marked_check_sound checkpoint_env checkpoint_env_sound _ [] Good s c None M A (fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returning_sequence (allocate_global_bytes evm_key_name 32) _ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(allocate_global_layout u b evm_key_name 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=heap_next key(n2w 32))in *.
destruct(returning_sequence (allocate_global_bytes(strlit "pre_hdr_buf")96) _ b last ret eq_refl Rest)as(y & Header & End).
assert(P:heap_ptr_at b next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists key,(heap_next next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |lia].
- change(FLOOKUP(globals(state_frame t))evm_key_name=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)evm_key_name=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(heap_ptr_at(state_frame t)(heap_next next(n2w 96)));rewrite Exit;change(heap_ptr_at y(heap_next next(n2w 96)));unfold heap_ptr_at;rewrite G',!FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz160b.

Module Qz160c.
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
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz74c.
Import Qz160b Qz50.
Definition key_after_init_calls(f:funname):=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "evm_init")).
Definition storage_origin_marker(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "htab_new")|Call _ f _=>bool_decide(f=strlit "state_fresh_tx")||bool_decide(f=strlit "htab_new")|_=>false end.
Definition key_startup_callees(f:funname):=existsb(fun k=>bool_decide(f=k))(List.map strlit["alloc";"blake2_init";"bls_consts_init";"bls_g1_accel_init";"bls_lib_init";"bls_precompiles_init";"bn254_accel_init";"bn254_accel_modmul";"bn254_init";"evm_init";"fp2_accel_init";"fp_accel_init";"fq_mul";"fq_neg";"header_init";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"keccak_init";"mem_init";"memcpy";"memzero";"mpt_init";"ripemd160_init";"secp256k1_init";"secp_accel_init_block";"sha256_init";"ssz_init";"trap_with";"u256_lt";"u256_is_zero";"u256_sub";"u256_ws_init"]).
Fixpoint past_calls(n:nat)(p:prog 64):prog 64:=match n,p with S j,Seq _ b=>past_calls j b|_,_=>p end.
Definition after_key_startup:=past_calls 13 (function_body guestFn_main).
Definition evm_start:=discard "evm_init" [].
Example evm_startup_checks:
forallb(excluded_entry storage_origin_marker key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry storage_origin_marker writer_family)(functions guestAst)=true /\
forallb(entry_ok evm_key_name key_after_init_calls)(functions guestAst)=true /\keeps_key evm_key_name key_after_init_calls after_key_startup=true /\
excludes_site calls_mem_init no_main_calls after_key_startup=true /\check_marks [] after_key_startup=true /\writes_other_heap after_key_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma evm_start_global {F}(s t:state 64 F):
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)evm_key_name=Some(ValWord key) /\heap_ptr_at t hp /\w2n key+128<=w2n hp<=w2n heap_limit.
Proof.
intros M A Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "evm_init")=Some([],(function_body guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(evm_initializer_installs_key(set_locals ls(dec_clock s))z v M A Ev)as(key & hp & B & Al & K & P & Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
Theorem evm_key_after_startup {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->storage_origin_marker p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ storage_origin_marker Obs Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.
End Qz160c.

Module Qz160d.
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
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz74c.
Import Qz160b Qz50.
Import Qz160c Qz4.
Definition key_startup_actions:=List.map(fun f=>discard f [])["sha256_init";"keccak_init";"ssz_init";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init"].
Definition key_spine(xs:list(prog 64)):=List.fold_right (@Seq 64)(Seq evm_start after_key_startup)xs.
Lemma key_action_before {F} p q(e u:state 64 F)target:
code e=guest_table ->excludes_site storage_origin_marker key_startup_callees p=true ->storage_origin_marker target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 evm_startup_checks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Definition key_startup_state {F}(en:state 64 F)xs:=List.fold_left(fun (s:state 64 F)(p:prog 64)=>snd(evaluate(p,s)))xs en.
Lemma key_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site storage_origin_marker key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->storage_origin_marker p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_key_after_startup e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Definition installed_evm_key_state {F}(start:state 64 F):=key_startup_state(set_locals FEMPTY(dec_clock start))(first_initializer::List.app key_startup_actions [evm_start]).
Theorem initialized_storage_key_buffer {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->storage_origin_marker p=true ->reached Qz1d.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(key_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qz160d.

Module Qz160e.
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
Theorem journal_publish_registered_table {F}(s t:state 64 F)hp log outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)) /\indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.
End Qz160e.

Module Qz160f.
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
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679.
Import Qze1e Qz15de Qz1444.
Lemma empty_storage_registry {F}(s:state 64 F)hp r:
instance_ready s hp r ->leaf_table_slot s(table_address r)24(n2w 0) ->
truncate_row s hp r /\root_known_empty s(table_address r) /\
owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w(registered_storage_table []).
Proof.
intros R Z;pose proof R as(B & W & Wide & Min & Ak & An & Ao & End & Shape).
destruct Shape as[(Lay & Head & Empty)|(pos & next & ((Lay & _) & _) & Range & Twice)].
2:{ destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _);rewrite(proj2 Z)in Count;injection Count as <-;change(w2n next=2*0)in Twice;lia. }
split;[exact(conj(fresh_instance_is_reusable s hp r R)(or_introl Empty))|split;[exact Empty|]].
exists(array_nodes(table_arrays_at r)),(n2w 1).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _);refine(conj Nodes(conj(Head 64 _(or_intror(or_introl eq_refl)))_)).
intros i v Bound;change(0<w2n i<1)in Bound;lia.
Qed.
End Qz160f.

Module Qz1610.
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
Import Qz160e Qz15fb.
Import Qz1601 Qz135a.
Theorem registered_publication_frames_peer {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(journal_publish_registered_table en fin hp log outer src prior key rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve W
ltac:(change(owned_terminal_table(state_frame en)(table_address outer)bits(registered_storage_table prior));rewrite Entry;exact Owned)Body)
as(top & row & P & A & Size & Id & R & O & I).
destruct(journal_linked_table_frame en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & Width & Shape & Sep & Keep).
assert(Eq:target=row)by exact(ready_instance_unique fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,instance_segments src b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(row_segments_below s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n S)as(Low & Len & High).
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold segment_apart in *;lia.
- intros c len d size [-> ->] D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Linked:truncate_row t top src)by exact(raise_row_bound t hp top src(truncate_row_segments s t hp src Peer D B Words)(proj1 Size)).
assert(Z:root_known_empty t(table_address src)).
{ unfold root_known_empty,gas_cell in *;rewrite(Words(table_address src)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp src(table_address src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(truncate_row_frame fin t top row Exit R)_)))).
split;[change(owned_terminal_table(state_frame t)(table_address row)bits(registered_storage_table(src::prior)));rewrite Exit;exact O|].
split;[change(indexed_inner_values(state_frame t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log journal_bytes LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:apart_from(fun d k=>d=c /\k=len)row).
{ apply Sep;[pose proof(row_segments_below s hp src c len Peer Sseg);lia|].
intros d k y size [-> ->] Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold segment_apart in *;lia.
Qed.
End Qz1610.

Module Qz1611.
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
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Definition storage_key_before key r:=table_bytes r=32 /\w2n(key:word 64)+128<=w2n(table_address r).
Lemma earlier_storage_key_query {F}(s:state 64 F)hp key r:
aligned 3 hp ->truncate_row s hp r ->storage_key_before key r ->storage_query_at s hp r key.
Proof.
intros Al (Ready & _) (Width & Low).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _).
right;eapply relative_key_query;[exact Lay|exact End|exact Al|left;lia].
Qed.
End Qz1611.

Module Qz1612.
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
Import Qz160e Qz15fb.
Import Qz15d4.
Import Qz160f Qz1604 Qz1610 Qzd59 Qz2f5 Qz99a.
Import Qz1611.
Definition storage_directory {F}(s:state 64 F)hp (log key:word64) outer prior:=
truncate_row s hp outer /\w2n log+journal_bytes<=w2n(table_address outer) /\
(forall r,List.In r prior ->truncate_row s hp r /\storage_key_before key r /\w2n log+journal_bytes<=w2n(table_address r) /\apart_from(instance_segments outer)r) /\
(forall r q,List.In r prior ->List.In q prior ->table_address r<>table_address q ->apart_from(instance_segments r)q).
Lemma journal_before_linked_row {F}(s:state 64 F)hp (log:word64) r:
truncate_row s hp r ->w2n log+journal_bytes<=w2n(table_address r) ->apart_from(fun b n=>b=log /\n=journal_bytes)r.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _) Bound b n c k [-> ->] Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Definition keep_other_storage_rows updated (prior:list table_instance):=
List.filter(fun r=>negb(N.eqb(w2n(table_address r))(w2n(table_address updated))))prior.
Lemma other_storage_rows updated prior r:List.In r(keep_other_storage_rows updated prior) <->
List.In r prior /\table_address r<>table_address updated.
Proof.
unfold keep_other_storage_rows;rewrite List.filter_In,negb_true_iff,N.eqb_neq;split;intros(I & D);split;try assumption.
- congruence.
- intro E;apply D;rewrite <-(n2w_w2n(table_address r)),<-(n2w_w2n(table_address updated));rewrite E;reflexivity.
Qed.
Theorem storage_directory_hit {F}(s t:state 64 F)hp top log key outer prior src updated:
storage_directory s hp log key outer prior ->List.In src prior ->table_address updated=table_address src ->table_bytes updated=32 ->
truncate_row t top outer ->truncate_row t top updated ->
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)src ->
truncate_row t top peer /\apart_from(instance_segments peer)updated) ->
storage_directory t top log key outer(updated::keep_other_storage_rows updated prior).
Proof.
intros(R & OL & Old & Pair) In Id Width Row Done Frame.
destruct(Old src In)as(Src & (_ & KL) & JL & Sep).
assert(Each:forall q,List.In q(keep_other_storage_rows updated prior) ->
truncate_row t top q /\storage_key_before key q /\w2n log+journal_bytes<=w2n(table_address q) /\apart_from(instance_segments outer)q /\apart_from(instance_segments q)updated).
{ intros q I;apply other_storage_rows in I as(I & Neq);destruct(Old q I)as(Q & K & L & D).
destruct(Frame q Q(journal_before_linked_row s hp log q Q L)(Pair q src I In ltac:(congruence)))as(Qf & Df);auto. }
refine(conj Row(conj OL(conj _ _))).
- intros r [<-|I].
+ refine(conj Done(conj(conj Width _)(conj _ _)));[congruence|congruence|exact(proj2(Frame outer R(journal_before_linked_row s hp log outer R OL)Sep))].
+ destruct(Each r I)as(Q & K & L & D & _);auto.
- intros r q [<-|I][<-|J] Neq;[congruence|exact(apart_instances _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|].
apply other_storage_rows in I,J;exact(Pair r q(proj1 I)(proj1 J)Neq).
Qed.
End Qz1612.

Module Qz1613.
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
Import Qz160e Qz15fb.
Import Qz15d4.
Import Qz160f Qz1604 Qz1610 Qzd59 Qz2f5 Qz99a.
Import Qz1611.
Import Qz1612.
Lemma storage_directory_frame {F}(s t:state 64 F)hp log key outer prior:state_frame t=state_frame s ->
storage_directory s hp log key outer prior ->storage_directory t hp log key outer prior.
Proof.
intros Frame(R & L & Old & Apart);refine(conj(truncate_row_frame s t hp outer Frame R)(conj L(conj _ Apart))).
intros q In;destruct(Old q In)as(Q & Tail);exact(conj(truncate_row_frame s t hp q Frame Q)Tail).
Qed.
Lemma registered_storage_rebase pre src post updated v:
table_bytes updated=32 ->registered_storage_table(List.app pre(updated::post))v ->
registered_storage_table(updated::keep_other_storage_rows updated(List.app pre(src::post)))v.
Proof.
intros Width(q & In & Ptr & Wide);destruct(classic(table_address q=table_address updated))as[E|D].
- exists updated;repeat split;[left;reflexivity|congruence|exact Width].
- exists q;split;[right;apply other_storage_rows;split;[|exact D]|auto].
apply List.in_app_iff in In as[I|[<-|I]];[apply List.in_or_app;left;exact I|congruence|apply List.in_or_app;right;right;exact I].
Qed.
Theorem storage_directory_miss {F}(s t:state 64 F)hp top log key outer prior row src:
storage_directory s hp log key outer prior ->w2n key+128<=w2n hp ->table_address src=hp ->table_bytes src=32 ->table_address row=table_address outer ->
truncate_row t top row ->truncate_row t top src ->apart_from(instance_segments row)src ->
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->
truncate_row t top peer /\apart_from(instance_segments peer)row /\apart_from(instance_segments peer)src) ->
storage_directory t top log key row(src::prior).
Proof.
intros(R & OL & Old & Pair) Low Id Width RowPtr RR Fresh Sep Frame.
pose proof(row_segments_below s hp outer (table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as OuterEnd.
assert(Each:forall peer,List.In peer prior ->truncate_row t top peer /\storage_key_before key peer /\w2n log+journal_bytes<=w2n(table_address peer) /\apart_from(instance_segments row)peer /\apart_from(instance_segments peer)src).
{ intros q I;destruct(Old q I)as(Q & K & L & D).
destruct(Frame q Q(journal_before_linked_row s hp log q Q L)(apart_instances _ _ D))as(Qf & D1 & D2).
exact(conj Qf(conj K(conj L(conj(apart_instances _ _ D1)D2)))). }
refine(conj RR(conj _(conj _ _)));[congruence| |].
- intros r [<-|I].
+ refine(conj Fresh(conj(conj Width _)(conj _ Sep)));rewrite Id;lia.
+ destruct(Each r I)as(Q & K & L & D & _);auto.
- intros r q [<-|I][<-|J] Neq;[congruence|exact(apart_instances _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|exact(Pair r q I J Neq)].
Qed.
End Qz1613.

Module Qz1614.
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
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Definition transaction_storage_directory {F}(s:state 64 F)tx hp log key outer prior:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot s tx 32(table_address outer) /\
sourceBase<=w2n hp /\aligned 3 hp /\heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
storage_directory s hp log key outer prior /\owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior).
End Qz1614.

Module Qz1615.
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
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Definition storage_directory_regions tx outer prior b n:=
(b=tx /\n=72) \/instance_segments outer b n \/exists r,List.In r prior /\instance_segments r b n.
Theorem transaction_storage_directory_frame {F}(s t:state 64 F)tx hp top log key outer prior:
transaction_storage_directory s tx hp log key outer prior ->w2n tx+72<=w2n hp ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,storage_directory_regions tx outer prior b n ->contained_word b n a ->memory t a=memory s a) ->
transaction_storage_directory t tx top log key outer prior.
Proof.
intros(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & Dir & Owned)Tx Pt A Range G Dom Byte Keep.
destruct Dir as(Row & L & Old & Pair).
assert(Word:forall b n x,instance_segments outer b n ->contained_word b n x ->memory t x=memory s x)by(intros;apply(Keep b n);[right;left;assumption|assumption]).
assert(New:storage_directory t top log key outer prior).
{ refine(conj(raise_row_bound t hp top outer(truncate_row_segments s t hp outer Row Dom Byte Word)(proj1 Range))(conj L(conj _ Pair))).
intros r I;destruct(Old r I)as(Q & Tail);split;[|exact Tail].
apply(raise_row_bound t hp top r);[|lia];apply(truncate_row_segments s t hp r Q Dom Byte);intros b n x Seg Cell.
apply(Keep b n x);[right;right;exists r;auto|exact Cell]. }
assert(Field:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Slot|unfold gas_cell in *;rewrite(Keep tx 72);[exact Tab|left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Range)(conj _(conj _(conj New(owned_terminal_segments s t hp outer _ _ Row Dom Word Owned))))))))));try lia;
rewrite G by(cbn;tauto);assumption.
Qed.
Theorem setter_frames_storage_directory {F}(s t:state 64 F)tx hp log key outer prior target addr value rv:
transaction_storage_directory s tx hp log key outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->
reusable_instance_ready s hp target ->apart_from(storage_directory_regions tx outer prior)target ->
mapped s ->has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")addr ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
exists top,w2n hp<=w2n top /\transaction_storage_directory t tx top log key outer prior.
Proof.
intros Dir Base Tx Target Apart M T K V Run;pose proof Dir as(_ & _ & _ & Align & H & Fit & _ & _ & (R & _ & Rows & _) & _).
destruct(setter_layout_globals s t hp rv M H Align Fit Run)as(Names & top & Pt & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exists top;split;[lia|].
apply(transaction_storage_directory_frame s t tx hp top log key outer prior Dir Tx Pt Al Size);[|exact D|exact B|].
- intros k [<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- intros b n x Seg Cell;apply(separated_row_set_word s t hp target addr value rv x Target H Fit M T K V Run).
exists b,n;assert(Sz:88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ destruct Seg as[(-> & ->)|[O|(r & I & S)]];[lia| |].
- destruct(proj1 R)as(L & W & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b n O).
- destruct(proj1(proj1(Rows r I)))as(L & W & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b n S). }
destruct Sz as(L & N & End);exact(conj L(conj N(conj End(conj(proj1(apart_as_segments _ _)Apart b n Seg)Cell)))).
Qed.
End Qz1615.

Module Qz1616.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz260 Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz67b Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Definition older_region_framed {F}(s t:state 64 F)(hp:word 64) outer:=forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->
apart_from(fun c len=>c=b /\len=n)outer ->contained_word b n x ->memory t x=memory s x.
Definition outer_update_form outer row (hp:word 64):=row=outer \/exists ns ord,row=Qze20.relocated_row outer hp ns ord.
Theorem updated_transaction_outer {F}(s t:state 64 F)tx hp top log buf outer row prior:
transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->older_region_framed s t hp outer ->
outer_update_form outer row hp ->truncate_row t top row ->
owned_terminal_table t(table_address row)(n2w(table_bytes row)*n2w 8)%w(registered_storage_table prior) ->
transaction_storage_directory t tx top log buf row prior.
Proof.
intros(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & (R & L & Old & Pair) & Owned)Tx Order Pt A Size G Dom Byte Keep Form New Values.
assert(Id:table_address row=table_address outer)by(destruct Form as[->|(ns & ord & ->)];reflexivity).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:leaf_table_slot t tx 32(table_address row)).
{ split;[rewrite Dom;exact Slot|unfold gas_cell in *;rewrite Id,(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(earlier_region_apart s hp outer tx 72 R Order)|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Dir:storage_directory t top log buf row prior).
{ refine(conj New(conj _ (conj _ Pair)));[rewrite Id;exact L|].
intros peer I;destruct(Old peer I)as(P & K & Before & Apart).
assert(Other:apart_from(instance_segments peer)outer)by(exact(apart_instances _ _ Apart)).
assert(Fr:truncate_row t top peer).
{ apply(raise_row_bound t hp top peer);[|lia];apply(truncate_row_segments s t hp peer P Dom Byte);intros b n x Seg Cell.
destruct(proj1 P)as(Low & Width & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Low Wide b n Seg)as(B & N & End).
apply(Keep b n x B N End);[intros c len d k[-> ->] D;exact(Other b n d k Seg D)|exact Cell]. }
refine(conj Fr(conj K(conj Before _)));destruct Form as[->|(ns & ord & ->)];[exact Apart|].
apply apart_instances;intros b n c k Seg Sg.
pose proof(row_segments_below s hp peer b n P Seg)as Below.
exact(relocated_row_keeps_segment_apart t outer hp ns ord top b n(proj1 New)Below(Other b n _ _ Seg(or_introl(conj eq_refl eq_refl))) b n c k(conj eq_refl eq_refl)Sg). }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Dir Values)))))))));try lia;rewrite G by(cbn;tauto);assumption.
Qed.
End Qz1616.

Module Qz1617.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz260 Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qz649 Qz66d Qz66e Qzf11 Qz67b Qz1603 Qz680 Qz1601.
Definition journal_key_region (hp:word 64) r (key:word 64):=exists stop:word 64,
aligned 3 key /\aligned 3 stop /\w2n key+table_bytes r<=w2n stop /\w2n stop<=w2n hp /\
forall b len,instance_segments r b len ->w2n stop<=w2n b \/ w2n b+len<=w2n key.
Lemma journal_region_query hp r key:journal_key_region hp r key ->
let a:=table_arrays_at r in resident_table_query(table_address r)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r).
Proof.
intros(stop & Ak & Az & End & Top & Apart)a.
assert(Cells:forall x,query_words key(table_bytes r)x ->w2n key<=w2n x /\w2n x+8<=w2n stop).
{ apply aligned_iff in Ak,Az;change(w2n key mod 8=0)in Ak;change(w2n stop mod 8=0)in Az.
intros x(j & Size & ->);rewrite(query_cell_address key(table_bytes r)j ltac:(pose proof(w2n_lt hp);lia)Size);lia. }
assert(Outside:forall x b len,query_words key(table_bytes r)x ->instance_segments r b len ->outside_array x b len).
{ intros x b len Read Seg;destruct(Cells x Read);destruct(Apart b len Seg);unfold outside_array;[left|right];lia. }
assert(Header:instance_segments r(table_address r)88)by(left;auto).
split;[intros x Read;split;[destruct(Cells x Read);lia|exact(Outside x _ _ Read Header)]|split;[lia|]].
assert(Keys:instance_segments r(array_keys a)((array_capacity a+1)*table_stride r))by(right;left;auto).
split;[destruct(Apart _ _ Keys);[left|right];lia|].
intros x Read;repeat split;apply(Outside x _ _ Read);[exact Header|exact Keys|right;right;left;auto|right;right;right;auto].
Qed.
Lemma newly_copied_journal_key {F}(s:state 64 F)hp row top:
truncate_row s hp row ->aligned 3 hp ->aligned 3 top ->w2n hp+table_bytes row<=w2n top ->journal_key_region top row hp.
Proof.
intros R A B End;exists top;refine(conj A(conj B(conj End(conj(N.le_refl _) _)))).
intros b len Seg;right;exact(row_segments_below s hp row b len R Seg).
Qed.
Lemma journal_key_region_grow hp row key next:journal_key_region hp row key ->w2n hp<=w2n next ->journal_key_region next row key.
Proof. intros(stop & A & B & End & Top & Apart)Grow;exists stop;repeat first[assumption|split|lia]. Qed.
Lemma journal_key_region_relocate {F}(s:state 64 F)hp row key next nodes order:
journal_key_region hp row key ->truncate_row s next (Qze20.relocated_row row hp nodes order) ->w2n hp<=w2n next ->
journal_key_region next(Qze20.relocated_row row hp nodes order)key.
Proof.
intros(stop & Ak & Az & End & Top & Apart)((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
exists stop;refine(conj Ak(conj Az(conj End(conj (N.le_trans _ _ _ Top Grow) _)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact Top.
- left;cbn[Qze20.relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[Qze20.relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
End Qz1617.

Module Qz1618.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz260 Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qz649 Qz66d Qz66e Qzf11 Qz67b Qz1603 Qz680 Qz1601.
Import Qz1617.
Definition retained_journal_keys {F}(s:state 64 F)log count hp outer:=forall i,w2n i<count ->
gas_cell s(journal_slot log i)0=Word(table_address outer) ->exists key,
gas_cell s(journal_slot log i)8=Word key /\journal_key_region hp outer key.
Lemma retained_keys_empty {F}(s:state 64 F)log hp outer:retained_journal_keys s log 0 hp outer.
Proof. intros i Below;lia. Qed.
Lemma retained_keys_transport {F}(s t:state 64 F)log count oldcount hp next outer row:
count<=oldcount ->table_address row=table_address outer ->
(forall i off,w2n i<count ->(off=0 \/off=8) ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off) ->
(forall key,journal_key_region hp outer key ->journal_key_region next row key) ->
retained_journal_keys s log oldcount hp outer ->retained_journal_keys t log count next row.
Proof.
intros Bound Id Frame Move Hist i I Target;rewrite Id,(Frame i 0 I(or_introl eq_refl))in Target.
destruct(Hist i ltac:(lia) Target)as(key & K & Region);exists key;split;[rewrite(Frame i 8 I(or_intror eq_refl));exact K|exact(Move key Region)].
Qed.
End Qz1618.

Module Qz1619.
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
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Import Qz1615 Qz1566 Qzde3 Qz8c.
Lemma transaction_directory_same_frame {F}(s t:state 64 F)tx hp log key outer prior:state_frame t=state_frame s ->
transaction_storage_directory s tx hp log key outer prior ->transaction_storage_directory t tx hp log key outer prior.
Proof.
intros Frame(Ts & Slot & Base & A & H & Fit & J & Cap & Dir & Owned).
assert(G:globals t=globals s)by exact(f_equal (@globals 64 F)Frame).
refine(conj _(conj _(conj Base(conj A(conj _(conj Fit(conj _(conj _(conj(storage_directory_frame s t _ _ _ _ _ Frame Dir)_))))))))).
- rewrite G;exact Ts.
- change(leaf_table_slot(state_frame t)tx 32(table_address outer));rewrite Frame;exact Slot.
- unfold heap_ptr_at;rewrite G;exact H.
- rewrite G;exact J.
- rewrite G;exact Cap.
- change(owned_terminal_table(state_frame t)(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior));rewrite Frame;exact Owned.
Qed.
End Qz1619.

Module Qz161a.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz67b Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Lemma decrement_keeps_directory {F}(s en:state 64 F)tx hp log buf outer prior i:
transaction_storage_directory s tx hp log buf outer prior ->w2n tx+72<=w2n hp ->
state_frame en=state_frame(set_global journal_key(ValWord i)s) ->transaction_storage_directory en tx hp log buf outer prior.
Proof.
intros Dir Tx Frame;pose proof Dir as(_ & _ & _ & Al & H & Fit & _).
apply(transaction_directory_same_frame (set_global journal_key(ValWord i)s) en _ _ _ _ _ _ Frame).
refine(transaction_storage_directory_frame s (set_global journal_key(ValWord i)s) tx hp hp log buf outer prior Dir Tx _ Al (conj(N.le_refl _)Fit) _ eq_refl eq_refl _).
- unfold heap_ptr_at,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k [<-|[<-|[<-|[]]]];unfold journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros;reflexivity.
Qed.
Lemma rollback_directory_history {F}(s t:state 64 F)log count newcount hp top outer row prior:
88<=w2n log ->w2n log+journal_bytes<=w2n(table_address outer) ->count<=journal_capacity ->newcount<=count ->
truncate_row s hp outer ->truncate_row t top row ->w2n hp<=w2n top ->outer_update_form outer row hp ->
older_region_framed s t hp outer ->retained_journal_keys s log count hp outer ->retained_journal_pointers s log count outer prior ->
retained_journal_keys t log newcount top row /\retained_journal_pointers t log newcount row prior.
Proof.
intros Low End Cap Fewer Row New Grow Form Keep Keys Ptrs.
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
assert(Id:table_address row=table_address outer)by(destruct Form as[->|(ns & ord & ->)];reflexivity).
assert(Word:forall i off,w2n i<newcount ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Pos & Last).
unfold gas_cell;apply(Keep log journal_bytes _ Low ltac:(change(24<=16777216);lia)ltac:(lia)(earlier_region_apart s hp outer log journal_bytes Row End)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(retained_keys_transport s t log newcount count hp top outer row Fewer Id _ _ Keys).
+ intros i off In [->| ->];apply Word;lia.
+ intros key K;destruct Form as[->|(ns & ord & ->)];[exact(journal_key_region_grow hp outer key top K Grow)|exact(journal_key_region_relocate t hp outer key top ns ord K New Grow)].
- intros i In Target Flag;rewrite Id,(Word i 0 In ltac:(lia))in Target;rewrite(Word i 16 In ltac:(lia))in Flag;rewrite(Word i 24 In ltac:(lia));exact(Ptrs i ltac:(lia)Target Flag).
Qed.
End Qz161a.

Module Qz161b.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz17 Qz15fa Qz15ef Qze1d Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qz1603 Qz1615 Qz67b Qz1612 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qzdeb Qz1227 Qz68e Qz696 Qz2f5 Qzdee Qz260.
Theorem rollback_directory_set {F}(s t:state 64 F)tx hp log buf outer prior key ptr rv:
transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")ptr ->
registered_storage_table prior ptr ->journal_key_region hp outer key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
exists top row,w2n hp<=w2n top /\outer_update_form outer row hp /\older_region_framed s t hp outer /\
transaction_storage_directory t tx top log buf row prior.
Proof.
intros Dir Tx Ord M T K V(src & In & Id & Width)Region Run.
pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (R & _) & O).
destruct(setter_layout_globals s t hp rv M H A Fit Run)as(Names & top & Pt & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:older_region_framed s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(separated_row_set_word s t hp outer key ptr rv x(proj1 R)H Fit M T K V Run).
exists b,n;exact(conj Low(conj Len(conj End(conj(proj1(apart_as_segments _ _)Apart b n(conj eq_refl eq_refl))Cell)))). }
rewrite <-Id in V;destruct(publish_registered_table s t hp outer src prior key rv R H A Fit (or_intror(journal_region_query hp outer key Region)) M T K V Width O Run)
as(stop & row & Mode & New & Values & _).
assert(Shape:outer_update_form outer row hp /\table_bytes row=table_bytes outer /\w2n stop<=w2n top).
{ destruct Mode as[(-> & ->)|(ns & ord & -> & Ptr & _)].
- split;[left;reflexivity|auto;split;[reflexivity|lia]].
- unfold heap_ptr_at in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as <-.
split;[right;exists ns,ord;reflexivity|split;[reflexivity|lia]]. }
destruct Shape as(Form & W & Bound).
exists top,row;refine(conj(proj1 Size)(conj Form(conj Keep _))).
refine(updated_transaction_outer s t tx hp top log buf outer row prior Dir Tx Ord Pt Al Size _ D B Keep Form (raise_row_bound t stop top row New Bound) _).
- intros k [<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- rewrite W;destruct Values as(ns & nx & S1 & S2 & Rows).
exists ns,nx;refine(conj S1(conj S2 _));intros i value L Tg Vl.
destruct(Rows i value L Tg Vl)as(q & [Eq|I] & Addr & Sz);[subst q;exists src;auto|exists q;auto].
Qed.
Theorem rollback_directory_delete {F}(s t:state 64 F)tx hp log buf outer prior rv:
transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
code s=guest_table ->has_word s(strlit "t")(table_address outer) ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->
older_region_framed s t hp outer /\transaction_storage_directory t tx hp log buf outer prior.
Proof.
intros Dir Tx Ord C T Run;pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (R & _) & O).
destruct(valued_delete s t hp outer rv _ R O C T Run)as(New & Values).
assert(Keep:older_region_framed s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(runtime_delete_writes s t outer hp rv(proj1 R)C T Run).
intros(c & k & Sg & Start & Finish);pose proof(Apart b n c k(conj eq_refl eq_refl)Sg)as Sep.
unfold contained_word in Cell;unfold segment_apart in Sep;destruct Sep;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(Qzdee.delete_global_read s t (strlit "heap_ptr") rv ltac:(cbn;tauto) C Run);exact H).
split;[exact Keep|];refine(updated_transaction_outer s t tx hp hp log buf outer outer prior Dir Tx Ord Pt A (conj(N.le_refl _)Fit) _ D B Keep (or_introl eq_refl) New Values).
intros k [<-|[<-|[<-|[]]]];[apply(Qzdee.delete_global_read s t (strlit "ts") rv ltac:(cbn;tauto) C Run)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_del,s) C eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_del,s) C eq_refl _ _ Run)].
Qed.
End Qz161b.

Module Qz161c.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz67b Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz19d Qz1b ProtectedGlobal Qz93.
Lemma restore_iteration_count {F}(s t:state 64 F)n:
mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(journal_body,s)=(None,t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w).
Proof.
intros M N Run;rewrite undo_iteration_shape in Run;destruct(seq_done _ _ _ _ Run)as(mid & Dec & Tail).
pose proof(evaluate_code_invariant _ _ _ _ Dec)as C;rewrite(proj1 M)in C.
rewrite(ProtectedGlobal.globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) journal_tail (f_equal fst journal_analysis) mid t _ C Tail).
rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as <-|discriminate Dec].
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz161c.

Module Qz161d.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz15f3 Qz15f2 Qz260 Qz50 Qz8c Qz9b4.
Theorem restore_physical_table_update {F}(s t:state 64 F)log n:
code s=guest_table ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
let i:=(n-n2w 1)%w in let slot:=journal_slot log i in exists en fin rv,
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell s slot 8)) /\
state_frame en=state_frame(set_global journal_key(ValWord i)s) /\state_frame t=state_frame fin /\
((reached journal_body s(function_body guestFn_htab_del)en /\evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/
(reached journal_body s(function_body guestFn_htab_set)en /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
FLOOKUP(locals en)(strlit "value")=Some(Val(gas_cell s slot 24)))).
Proof.
intros C J N Pos Run i slot.
destruct(selected_restore_record s t log n J N Pos Run)as(st & last & Below & R & T & K & Mem & Code & Initial & Names & At & Choice & Exit).
fold i slot in R,T,K,Initial;rewrite evaluate_eqn in Choice;cbn[undo_dispatch evaluate_body]in Choice;destruct(eval st undo_guard)as[[[test]| |]|]eqn:G in Choice;try discriminate Choice.
pose proof(branch_run undo_guard undo_set undo_delete st test G)as Branch;destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(ordinary_call_exit _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:Qz7e.entry_call st(strlit "htab_set")undo_args body ls rt)by(exists vs;exact(conj Args(conj Look(returned_discard_has_clock _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
unfold undo_args in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;
change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(undo_field 24))as[v|]eqn:E in Args;[|discriminate Args];rewrite(undo_field_read st slot 24 v R E)in Args;unfold gas_cell in Args;rewrite Mem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_intror(conj Site(conj Ev eq_refl))))))).
- destruct(ordinary_call_exit _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:Qz7e.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(returned_discard_has_clock _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_introl(conj Site Ev)))))).
Qed.
End Qz161d.

Module Qz161e.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz15f1 Qz67b Qz7f Qzdd7 Qzdd6 Qzd57 Qz1603 Qz1227 Qz9fd Qz162 Qz39b Qzd6c Qz46 Qze1d Qz15f0 Qzdeb Qz17 Qz5 Qz3 Qz1 Qz4b Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma retained_journal_frame {F}(s t:state 64 F)log count outer prior:
count<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
(forall x,contained_word log journal_bytes x ->memory t x=memory s x) ->
retained_journal_pointers s log count outer prior ->retained_journal_pointers t log count outer prior.
Proof.
intros Cap Fit Keep Past i Below.
assert(Cells:forall off,off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;destruct(journal_slot_range log i ltac:(lia) Fit)as(Pos & End).
unfold gas_cell;apply Keep;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
rewrite(Cells 0 ltac:(lia)),(Cells 16 ltac:(lia)),(Cells 24 ltac:(lia));apply Past;exact Below.
Qed.
Theorem setter_retains_journal {F}(s t:state 64 F)hp row log count outer prior key value ret:
truncate_row s hp row ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
88<=w2n log ->w2n log+journal_bytes<=w2n(table_address row) ->w2n log+journal_bytes<=w2n hp ->count<=journal_capacity ->
retained_journal_pointers s log count outer prior ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers t log count outer prior.
Proof.
intros Row H Lim M T K V Low Before Top Cap Past Run;pose proof(w2n_lt hp).
apply(retained_journal_frame s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(separated_row_set_word s t hp row key value ret x(proj1 Row)H Lim M T K V Run).
exists log,journal_bytes;refine(conj Low(conj _ (conj Top(conj _ Cell)))).
- change(24<=16777216);lia.
- exact(proj1(apart_as_segments _ row)(earlier_region_apart s hp row log journal_bytes Row Before) _ _ (conj eq_refl eq_refl)).
Qed.
Theorem deletion_retains_journal {F}(s t:state 64 F)hp row log count outer prior ret:
truncate_row s hp row ->code s=guest_table ->has_word s(strlit "t")(table_address row) ->
w2n log+journal_bytes<=w2n(table_address row) ->count<=journal_capacity ->
retained_journal_pointers s log count outer prior ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers t log count outer prior.
Proof.
intros Row C T Before Cap Past Run;pose proof(w2n_lt(table_address row)).
apply(retained_journal_frame s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(runtime_delete_writes s t row hp ret(proj1 Row)C T Run);intros(b & n & Seg & Start & End).
pose proof(earlier_region_apart s hp row log journal_bytes Row Before log journal_bytes b n(conj eq_refl eq_refl)Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;destruct Apart;lia.
Qed.
End Qz161e.

Module Qz161f.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz17 Qz15fa Qz15ef Qze1d Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qz1603 Qz1615 Qz67b Qz1612 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qzdeb Qz1227 Qz68e Qz696 Qz2f5 Qzdee Qz260.
Import Qzd6c Qzd57 Qz161e.
Definition rollback_external_segments tx log outer prior b n:=storage_directory_regions tx outer prior b n \/(b=log /\n=journal_bytes).
Definition external_rollback_target {F}(en:state 64 F)tx hp log outer prior:=
exists r,has_word en(strlit "t")(table_address r) /\reusable_instance_ready en hp r /\apart_from(rollback_external_segments tx log outer prior)r.
Theorem external_rollback_table {F}(s t:state 64 F)tx hp log buf outer prior rv:
transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->
mapped s ->external_rollback_target s tx hp log outer prior ->
((exists addr value,has_word s(strlit "key")addr /\has_word s(strlit "value")value /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top,w2n hp<=w2n top /\transaction_storage_directory t tx top log buf outer prior /\
forall x,contained_word log journal_bytes x ->memory t x=memory s x.
Proof.
intros Dir Low End LoJ LogEnd M(r & T & R & Apart) [ (addr & v & K & V & SetRun)|Del].
all:pose proof Dir as(_ & _ & _ & A & H & Fit & _).
- destruct(setter_frames_storage_directory s t tx hp log buf outer prior r addr v rv Dir Low End R ltac:(intros b n c k Reg Seg;exact(Apart b n c k(or_introl Reg)Seg)) M T K V SetRun)as(top & Grow & Done).
exists top;refine(conj Grow(conj Done _));intros x Cell.
apply(separated_row_set_word s t hp r addr v rv x R H Fit M T K V SetRun).
exists log,journal_bytes;refine(conj LoJ(conj _ (conj LogEnd(conj _ Cell)))).
+ change(24<=16777216);lia.
+ exact(proj1(apart_as_segments _ r)Apart log journal_bytes(or_intror(conj eq_refl eq_refl))).
- pose proof(runtime_delete_writes s t r hp rv R(proj1 M)T Del)as Writes.
assert(Keep:forall b n x,rollback_external_segments tx log outer prior b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x Reg Cell;apply Writes;intros(c & k & Seg & Start & Finish);pose proof(Apart b n c k Reg Seg)as Sep.
unfold contained_word in Cell;unfold segment_apart in Sep;destruct Sep;lia. }
exists hp;split;[lia|split;[|intros x Cell;exact(Keep log journal_bytes x(or_intror(conj eq_refl eq_refl))Cell)]].
destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
refine(transaction_storage_directory_frame s t tx hp hp log buf outer prior Dir End _ A(conj(N.le_refl _)Fit)_ D B _).
+ unfold heap_ptr_at;rewrite(Qzdee.delete_global_read s t (strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact H.
+ intros k [<-|[<-|[<-|[]]]];[apply(Qzdee.delete_global_read s t (strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Del)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)].
+ intros b n x Seg Cell;exact(Keep b n x(or_introl Seg)Cell).
Qed.
End Qz161f.

Module Qz1620.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz67b Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz19d Qz1b ProtectedGlobal Qz93.
Import Qz161c.
Theorem framed_outer_rollback {F}(s t:state 64 F)tx hp log buf outer prior n:
mapped s ->transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->88<=w2n log ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=journal_capacity ->
retained_journal_pointers s log(w2n n)outer prior ->retained_journal_keys s log(w2n n)hp outer ->
let i:=(n-n2w 1)%w in gas_cell s(journal_slot log i)0=Word(table_address outer) ->evaluate(journal_body,s)=(None,t) ->
FLOOKUP(globals t)journal_key=Some(ValWord i) /\(forall x,contained_word log journal_bytes x ->memory t x=memory s x) /\exists top row,w2n hp<=w2n top /\table_address row=table_address outer /\
transaction_storage_directory t tx top log buf row prior /\retained_journal_pointers t log(w2n i)row prior /\retained_journal_keys t log(w2n i)top row.
Proof.
intros M Dir Tx Order Low Count (Pos & Cap) Ptrs Keys i Target Run;split;[exact(restore_iteration_count s t n M Count Run)|].
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key & K0 & Reg).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & _ & (R & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(restore_outer_iteration s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)
as(en & fin & rv & T & K & Before & After & Branch).
pose proof(decrement_keeps_directory s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
assert(Result:exists top row,w2n hp<=w2n top /\outer_update_form outer row hp /\older_region_framed en fin hp outer /\transaction_storage_directory fin tx top log buf row prior).
{ destruct Branch as[(At & Del)|(At & SetRun & ptr & V0 & V & Own)].
- destruct(rollback_directory_delete en fin tx hp log buf outer prior rv Den Tx Order(path_code _ _ (proj1 M)_ _ At)T Del)as(Keep & Done).
exists hp,outer;exact(conj(N.le_refl _)(conj(or_introl eq_refl)(conj Keep Done))).
- exact(rollback_directory_set en fin tx hp log buf outer prior key ptr rv Den Tx Order(path_mapped _ _ _ _ M At)T K V Own Reg SetRun). }
destruct Result as(top & row & Grow & Form & Keep & Done).
pose proof(transaction_directory_same_frame fin t _ _ _ _ _ _ After Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & _ & _ & _ & _ & (New & _) & _).
assert(Word:older_region_framed s t hp outer).
{ intros b k x B Len End Apart Cell;change(memory(state_frame t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Keep b k x B Len End Apart Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before). }
destruct(rollback_directory_history s t log(w2n n)(w2n i)hp top outer row prior Low Log Cap ltac:(lia)R New Grow Form Word Keys Ptrs)as(KeysT & PtrT).
split;[intros x Cell;exact(Word log journal_bytes x Low ltac:(change(24<=16777216);lia) ltac:(lia)(earlier_region_apart s hp outer log journal_bytes R Log) Cell)|].
exists top,row;refine(conj Grow(conj _ (conj Dt(conj PtrT KeysT))));destruct Form as[->|(ns & ord & ->)];reflexivity.
Qed.
End Qz1620.

Module Qz1621.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz67b Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz1620.
Definition keeps_journal {F}(s t:state 64 F)log:=forall x,contained_word log journal_bytes x ->memory t x=memory s x.
End Qz1621.

Module Qz1622.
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
Import Qz17 Qz7f Qz183 Qz161 Qz68b Qz19d Qz49 Qz63 Qz46 Qz51 Qz464 Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz9b4 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4b Qz4d.
Import Qzdd6 Qz1418 Qzdd7.
Import Qz1419 Qz9fd Qz15e6 Qzc2d Qzc30.

Import Qz161d Qz260.
Local Opaque guestAst.
Definition journal_targets {F}(s:state 64 F) log count (allowed:word 64 -> word 64 -> Prop):=
forall i,w2n i<count ->exists tab key old,
gas_cell s(journal_slot log i)0=Word tab /\gas_cell s(journal_slot log i)8=Word key /\
gas_cell s(journal_slot log i)24=Word old /\allowed tab key.

Lemma journal_targets_empty {F}(s:state 64 F) log A:journal_targets s log 0 A.
Proof. intros i I;lia. Qed.

Theorem journal_targets_append {F} root(start s t:state 64 F) deleting tail log n tab key flag old ret A:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->
journal_targets s log(w2n n) A ->A tab key ->
reached root start(journal_append_record deleting tail)s ->evaluate(journal_append_record deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
globals z=globals s /\journal_targets z log(w2n n+1) A.
Proof.
intros J N Cap Room T K O Hist Good Site Run.
destruct(published_journal_payload _ _ _ _ _ _ _ _ _ _ _ _ _ J N Cap Room T K O Site Run)
as(z & fin & Z & Ev & Exit & G & (Tab & Key & Flag & Old) & Frame).
exists z,fin;refine(conj Z(conj Ev(conj Exit(conj G _)))).
intros i Below;destruct(classic(i=n))as[->|Ne].
- exists tab,key,old;auto.
- assert(Lt:w2n i<w2n n)by(assert(w2n i<>w2n n)by(intro E;apply Ne;rewrite <-(n2w_w2n i),<-(n2w_w2n n);now rewrite E);lia).
destruct(Hist i Lt)as(a & k & v & H1 & H2 & H3 & H4).
exists a,k,v;rewrite !(Frame i _ Lt) by lia;auto.
Qed.
End Qz1622.

Module Qz1623.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Lemma journal_targets_prefix {F}(s t:state 64 F)log count n A:
journal_targets s log n A ->count<=n ->n<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
keeps_journal s t log ->journal_targets t log count A.
Proof.
intros Hist Cut Cap Fit Keep i I;destruct(Hist i ltac:(lia))as(tab & key & old & T & K & V & Ok).
assert(Word:forall off,off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
unfold gas_cell;apply Keep;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
exists tab,key,old;rewrite !(Word _) by lia;auto.
Qed.
End Qz1623.

Module Qz1624.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz17 Qz15fa Qz15ef Qze1d Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qz1603 Qz1615 Qz67b Qz1612 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qzdeb Qz1227 Qz68e Qz696 Qz2f5 Qzdee Qz260.
Import Qzd6c Qzd57 Qz161e.

Import Qz161f.
Definition table_restore_run {F}(en fin:state 64 F)rv:=
(exists k v,has_word en(strlit "key")k /\has_word en(strlit "value")v /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin).
Lemma rollback_frames_region {F}(s t:state 64 F)hp row base len rv:
reusable_instance_ready s hp row ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->has_word s(strlit "t")(table_address row) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->apart_from(fun b n=>b=base /\n=len)row ->table_restore_run s t rv ->
forall x,contained_word base len x ->memory t x=memory s x.
Proof.
intros R H Fit M T Lo Size End Apart [(k & v & K & V & SetRun)|Del]x Cell.
- apply(separated_row_set_word s t hp row k v rv x R H Fit M T K V SetRun).
exists base,len;exact(conj Lo(conj Size(conj End(conj(proj1(apart_as_segments _ row)Apart base len(conj eq_refl eq_refl))Cell)))).
- apply(runtime_delete_writes s t row hp rv R(proj1 M)T Del);intros(b & n & Seg & Start & Finish).
pose proof(Apart base len b n(conj eq_refl eq_refl)Seg)as Sep.
unfold contained_word in Cell;unfold segment_apart in Sep;destruct Sep;lia.
Qed.
Theorem rollback_frames_transaction {F}(s t:state 64 F)tx hp log buf outer rows rv:
transaction_storage_directory s tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->mapped s ->
(external_rollback_target s tx hp log outer rows \/
exists r,truncate_row s hp r /\has_word s(strlit "t")(table_address r) /\w2n tx+72<=w2n(table_address r)) ->
table_restore_run s t rv ->forall x,contained_word tx 72 x ->memory t x=memory s x.
Proof.
intros(_ & _ & _ & _ & H & Fit & _) Low End M [(r & T & R & Apart)|(r & R & T & Order)] Run.
- refine(rollback_frames_region s t hp r tx 72 rv R H Fit M T Low ltac:(lia)End _ Run).
intros b n c k E S;exact(Apart b n c k(or_introl(or_introl E))S).
- exact(rollback_frames_region s t hp r tx 72 rv(proj1 R)H Fit M T Low ltac:(lia)End(earlier_region_apart s hp r tx 72 R Order)Run).
Qed.
End Qz1624.

Module Qz1625.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz67b Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz19d Qz1b ProtectedGlobal Qz93.
Import Qz161c.

Import Qz1620 Qz1624.
Lemma outer_transaction_frame {F}(s t:state 64 F)tx hp log buf outer prior n:
mapped s ->transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=journal_capacity ->
retained_journal_pointers s log(w2n n)outer prior ->retained_journal_keys s log(w2n n)hp outer ->
let i:=(n-n2w 1)%w in gas_cell s(journal_slot log i)0=Word(table_address outer) ->evaluate(journal_body,s)=(None,t) ->
forall x,contained_word tx 72 x ->memory t x=memory s x.
Proof.
intros M Dir Tx Order Count (Pos & Cap) Ptrs Keys i Target Run.
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key & K0 & Reg).
pose proof Dir as(_ & _ & _ & _ & H & Fit & J & _ & (R & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(restore_outer_iteration s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)
as(en & fin & rv & T & K & Before & After & Branch).
pose proof(decrement_keeps_directory s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
pose proof Den as(_ & _ & _ & _ & _ & _ & _ & _ & (Re & _) & _).
assert(Fin:forall x,contained_word tx 72 x ->memory fin x=memory en x).
{ destruct Branch as[(At & Del)|(At & SetRun & ptr & V0 & V & Own)].
- apply(rollback_frames_transaction en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At)
(or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_intror Del)).
- apply(rollback_frames_transaction en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At)
(or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_introl(ex_intro _ key(ex_intro _ ptr(conj K(conj V SetRun)))))). }
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Fin x Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before).
Qed.
End Qz1625.

Module Qz1626.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz67b Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz1620.

Import Qz1625 Qz1621.
Definition preserves_rollback_records {F}(s t:state 64 F)tx log:=forall x,
contained_word tx 72 x \/contained_word log journal_bytes x ->memory t x=memory s x.
End Qz1626.

Module Qz1627.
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
Import Qzddf Qzdd9 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Import Qz1615 Qz1566 Qzde3 Qz8c.
Import Qzf0b Qz135a Qzd6a Qzd66 Qz6b5.

Import Qz161f Qz6b0 Qzeb7 Qzd6b Qzd57 Qz183 Qz889.
Definition runtime_catalog_slot {F}(s:state 64 F)bs tx msg tab:=exists base rows spec,
((base=bs /\rows=List.app block_rows [account_index_table]) \/(base=tx /\rows=tx_rows) \/(base=msg /\rows=message_access_rows)) /\
List.In spec rows /\leaf_table_slot s base(record_offset spec)tab.

Lemma catalog_member_address {F}(s:state 64 F)base rows items spec tab:
List.Forall2(represents_block_row s base)rows items ->List.In spec rows ->leaf_table_slot s base(record_offset spec)tab ->
exists r,List.In r items /\table_address r=tab.
Proof.
intros R I (_ & Read);destruct(row_binding_member s base rows items spec R I)as(pre & r & post & -> & (_ & Eq) & _).
exists r;split;[apply List.in_or_app;right;left;reflexivity|congruence].
Qed.

Theorem runtime_external_rollback_target {F}(s:state 64 F)bs tx hp log key outer prior msg fence first owns tab:
runtime_tables_owning s bs tx msg fence first owns ->owns tx 72 ->owns log journal_bytes ->
(forall r,List.In r prior ->forall b n,instance_segments r b n ->owns b n) ->
transaction_storage_directory s tx hp log key outer prior ->has_word s(strlit "t")tab ->tab<>table_address outer ->
runtime_catalog_slot s bs tx msg tab ->external_rollback_target s tx hp log outer prior.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) Tx Log Covered
(_ & Slot & _ & _ & H & _ & _ & _ & (R & _) & _) T Other (base & specs & spec & Which & InSpec & Entry).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(items:=List.app(List.app old fresh)warm)in *.
assert(Member:exists r,List.In r items /\table_address r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(catalog_member_address s bs _ _ spec tab Bl InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address s tx _ _ spec tab Tr InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address s msg _ _ spec tab W InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;auto|exact E]. }
destruct Member as(r & I & Id).
pose (os:=Build_record_table 32 20 24 8).
assert(Io:List.In os tx_rows)by(unfold tx_rows,os;cbn;tauto).
destruct(catalog_member_address s tx _ _ os (table_address outer)Tr Io Slot)as(o & O & Address).
assert(Oi:List.In o items)by(unfold items;apply List.in_or_app;left;apply List.in_or_app;auto).
assert(Eq:o=outer)by(exact(ready_instance_unique s hp hp o outer(proj1(proj1 Group o Oi))(proj1 R)Address));subst o.
destruct(proj1 Group r I)as(Ready & Apart).
exists r;refine(conj _ (conj Ready _));[rewrite Id;exact T|].
intros b n c k [[(-> & ->)|[Seg|(q & Q & Seg)]]|(-> & ->)] S.
- exact(Apart _ _ _ _ Tx S).
- exact(proj2 Group r outer I Oi ltac:(congruence) _ _ _ _ Seg S).
- exact(Apart _ _ _ _(Covered q Q b n Seg) S).
- exact(Apart _ _ _ _ Log S).
Qed.
End Qz1627.

Module Qz1628.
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
Import Qz17 Qz7f Qz183 Qz161 Qz68b Qz19d Qz49 Qz63 Qz46 Qz51 Qz464 Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz9b4 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4b Qz4d.
Import Qzdd6 Qz1418 Qzdd7.
Import Qz1419 Qz9fd Qz15e6 Qzc2d Qzc30.

Import Qz320 Qz46b Qz2f4 Qz31f Qz34f.
Definition journal_name f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "jdel").
Definition journal_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>journal_name f|_=>false end.
Definition journal_table_field off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition journal_origin_arg(f:funname)(x:exp 64):bool:=
match x with
|panLang.Load One(Op asm.Add[Var Global g;Const off])=>bool_decide(g=strlit "ts")&&
((w2n off=?64)|| (bool_decide(f=strlit "jset")&&((w2n off=?16)||(w2n off=?48))))
|Var Local g=>bool_decide(g=strlit "outer")||(bool_decide(f=strlit "jset")&&bool_decide(g=strlit "inner"))
|_=>false end.
Definition journal_origin_site(p:prog 64):bool:=match p with
|panLang.Call _ f (x::_)=>journal_origin_arg f x|_=>false end.
Definition journal_function_start(p:prog 64):bool:=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")|_=>false end.
Example journal_origin_checks:
forallb(declaration_origin journal_function_start journal_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent journal_function_start(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb journal_origin_site(guest_sites journal_call Qz1d.entry_call)=true /\
List.length(guest_sites journal_call Qz1d.entry_call)=7%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_journal_target_origin {F}(start en:state 64 F) body:
code start=guest_table ->(body=function_body guestFn_jset \/body=function_body guestFn_jdel) ->
reached Qz1d.entry_call start body en ->
exists kind f x xs caller ls rt,reached Qz1d.entry_call start(panLang.Call kind f(x::xs))caller /\
journal_name f=true /\journal_origin_arg f x=true /\Qz7e.entry_call caller f(x::xs)body ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros C Kind At;destruct journal_origin_checks as(Names & Parents & Sites & _).
assert(M:journal_function_start body=true)by(destruct Kind as[->| ->];reflexivity).
destruct(reached_incoming journal_function_start(fun _=>false)journal_name Names Parents Qz1d.entry_call start en body C eq_refl eq_refl At M)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
assert(Mark:journal_call p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact N).
pose proof(reached_selected journal_call _ _ _ _ C Seen Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)Sites p Member)as Allowed.
destruct p;try discriminate Allowed;destruct Call as[-> ->];destruct args as[|x xs];[discriminate Allowed|].
eexists;exists f,x,xs,u,ls,rt;exact(conj Seen(conj N(conj Allowed(conj Enter eq_refl)))).
Qed.
End Qz1628.

Module Qz1629.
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
Import Qzddf Qzdd9 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Import Qz1615 Qz1566 Qzde3 Qz8c.
Import Qzf0b Qz135a Qzd6a Qzd66 Qz6b5.

Import Qz161f Qz6b0 Qzeb7 Qzd6b Qzd57 Qz183 Qz889.

Import Qz1628 Qz1627 Qz31f.
Lemma loaded_journal_slot {F}(s:state 64 F)tx off tab:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->eval s(journal_table_field off)=Some(ValWord tab) ->
leaf_table_slot s tx off tab.
Proof.
intros G Read;cbn[journal_table_field eval extra.OPT_MMAP]in Read;rewrite G in Read.
change(mem_load One(tx+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)as[D|No];[|discriminate Read].
split;[exact D|injection Read as Eq;exact Eq].
Qed.
End Qz1629.

Module Qz162a.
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
Import Qz3 Qz1 Qz159 Qzd57 Qzdd9 Qz1418 Qzd83 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition delete_after_guard:=Dec(strlit "klen")One journal_key_length(copied_key_before delete_record).
Lemma delete_before_increment_frame {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start delete_after_guard s ->evaluate(delete_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame delete_record root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(deleted_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
exists z,fin,(heap_next hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz162a.

Module Qz162b.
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
Import Qz1 Qz159 Qzd57 Qzd83 Qzdd8 Qzdd7 Qzdd6 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1419 Qz15f1 Qzdd9 Qz162a Qz1418 Qz15e6 Qz9fd Qzdb Qz46.
Definition guarded_storage_append deleting tail:=Dec(strlit "klen")One journal_key_length(copied_key_before(journal_append_record deleting tail)).


Theorem guarded_append_retains_history {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
retained_journal_pointers s log(w2n n)outer prior ->
(tab=table_address outer ->record_flag deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr /\registered_storage_table prior ptr) ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\retained_journal_pointers z log(w2n n+1)outer prior.
Proof.
intros M H Fit LogEnd J N Room T O Past New At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }
assert(History:retained_journal_pointers mid log(w2n n)outer prior).
{ intros i In Table Flag;rewrite(Word i 0 In ltac:(lia))in Table;rewrite(Word i 16 In ltac:(lia))in Flag;
rewrite(Word i 24 In ltac:(lia));exact(Past i In Table Flag). }
destruct(append_retains_storage_pointers root start mid done_ deleting tail log n (panSem.Word tab)(panSem.Word hp)flag old ret outer prior Jm Nm Room Bound Tm K Om History
ltac:(intros Id Pos;injection Id as Id;exact(New Id Pos))Record Body)as(z & fin & Next & Pub & Fz & Final).
exists z,fin;exact(conj Next(conj Pub(conj(eq_trans Frame Fz)Final))).
Qed.
End Qz162b.

Module Qz162c.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Theorem jset_retains_rollback_history {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
retained_journal_pointers s log(w2n n)outer prior ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\retained_journal_pointers z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=table_address outer ->record_flag false(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr /\registered_storage_table prior ptr).
{ intros Eq;apply(journal_lookup_registered_value read mid hp outer prior tab addr x y false (proj1 M)eq_refl eq_refl
(truncate_row_frame s read hp outer eq_refl Row)ltac:(exact(owned_terminal_segments s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(discriminate)ltac:(congruence)). }
assert(PastB:retained_journal_pointers b log(w2n n)outer prior).
{ unfold retained_journal_pointers,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(guarded_append_retains_history root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer prior Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)
as(z & fin & Next' & Pub & Fz & Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End Qz162c.

Module Qz162d.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qz162a Qz1418 Qzd83 Qz17 Qz196 Qz7e Qz50 Qz51 Qz885 Qzc2c Qz5 Qz49 Qz162 Qz45 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition delete_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 5)]) Skip.
Lemma deletion_guard_has_room {F}(s t:state 64 F)cap:code s=guest_table ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(delete_guard,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold delete_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(trap_no_success s t _ None C E).
Qed.
Definition no_old_leaf:exp 64:=Cmp asm.Equal(RField 0(Var Local(strlit "old")))(Const(n2w 0)).
Definition journal_delete_work:=Seq delete_guard delete_after_guard.
Definition delete_if_missing:=If no_old_leaf (panLang.Return(Const(n2w 0))) Skip.
Lemma early_delete_exit_state {F} root(start s t:state 64 F)ret:
reached root start (Seq delete_if_missing journal_delete_work)s ->
evaluate(Seq delete_if_missing journal_delete_work,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s \/(reached root start journal_delete_work s /\evaluate(journal_delete_work,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(delete_if_missing,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in G;cbn [delete_if_missing evaluate_body]in G;destruct(eval s no_old_leaf)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;[rewrite(return_state _ _ _ _ G);reflexivity|rewrite evaluate_eqn in G;discriminate G].
- assert(U:u=s).
{ rewrite evaluate_eqn in G;cbn [delete_if_missing evaluate_body]in G;destruct(eval s no_old_leaf)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;rewrite evaluate_eqn in G;cbn [evaluate_body eval]in G;try congruence;destruct(_<=?_)in G;congruence. }
subst u;right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.



Definition delete_body:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq delete_if_missing journal_delete_work).
Example journal_delete_shape:function_body guestFn_jdel=delete_body.
Proof. reflexivity. Qed.
Theorem jdel_publication_layout {F} root(start s t:state 64 F)hp log ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached root start (function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists z fin next,
reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\
(forall k,List.In k [strlit "t";strlit "key"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M H Fit Bound J Cap At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Get M).
assert(G:globals b=globals s)by exact Gl.
destruct(early_delete_exit_state root start b last ret Next Body)as[Early|(Visit & Work)].
- left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Early.
unfold memory_globals;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl.
- right;destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
assert(Path:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tab:exists tab,has_word b(strlit "t")tab).
{ destruct(returned_decl _ _ _ _ _ _ _ Tail)as(xv & z & Read & _);unfold journal_key_length in Read;cbn [increment eval extra.OPT_MMAP]in Read.
destruct(FLOOKUP(locals b)(strlit "t"))as[[[w]| |]|]eqn:Tb in Read;try discriminate Read;exists w;exact Tb. }
destruct Tab as(tab & Tb);assert(O:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(delete_before_increment_frame root start b last hp log n tab (Word x)(Word y) ret Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb O Path Tail)
as(z & fin & hp' & Seen & Pub & Last & _ & Align & Range & Names & Domain & Byte & Protect & Locals).
destruct(evaluate_invariants _ _ _ _ Get)as(D & _ & B & _).
exists z,fin,hp';split;[exact Seen|split;[exact Pub|split;[exact(eq_trans End Last)|]]].
split;[exact Align|split;[exact Range|split;[now rewrite Names,G|]]].
split;[rewrite Domain;exact D|split;[rewrite Byte;exact B|split]].
+ intros a Away Outside;rewrite(Protect a Away Outside);exact(f_equal(fun m=>m a)Mem).
+ intros k In;rewrite(Locals k ltac:(cbn[List.In]in *;tauto)).
destruct In as[<-|[<-|[]]];unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz162d.

Module Qz162e.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1418 Qz162d Qz162a Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz51 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Theorem jdel_retains_rollback_history {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
retained_journal_pointers s log(w2n n)outer prior ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/exists z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\retained_journal_pointers z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:state_frame last=state_frame b ->memory_globals t=memory_globals s).
{ intro Fm;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn delete_if_missing)in Body;
cbn[delete_if_missing no_old_leaf evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(early_delete_exit_state root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=table_address outer ->record_flag true(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr /\registered_storage_table prior ptr).
{ intros Eq;apply(journal_lookup_registered_value read mid hp outer prior tab addr x y true (proj1 M)eq_refl eq_refl
(truncate_row_frame s read hp outer eq_refl Row)ltac:(exact(owned_terminal_segments s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(intros;exact Positive)ltac:(congruence)). }
assert(PastB:retained_journal_pointers b log(w2n n)outer prior).
{ unfold retained_journal_pointers,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(guarded_append_retains_history root start b last true publish_delete hp log n tab (Word x)(Word y)ret outer prior Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)
as(z & fin & Next' & Pub & Fz & Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End Qz162e.

Module Qz162f.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz161e Qz15f1 Qz7f Qzdd7 Qz1418 Qz65a Qz659 Qz19d Qz7e Qz50 Qz1a3 Qz2ff Qz1d Qz17 Qze1d Qz9fd Qz162 Qz39b Qzd6c Qz46 Qz5 Qz3 Qz1 Qz4b Qzdb Qzd57.
Open Scope N_scope.
Definition journal_global_write(p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Definition journal_table_update f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
Definition journal_control:=checked_frame_control journal_global_write journal_table_update.
Example journal_control_checked:journal_control publish_journal=true /\journal_control publish_delete=true /\journal_control(function_body guestFn_state_restore)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition journal_set_layout {F}(en:state 64 F)(log:word 64):=exists hp row key value,
truncate_row en hp row /\heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\has_word en(strlit "t")(table_address row) /\
has_word en(strlit "key")key /\has_word en(strlit "value")value /\w2n log+journal_bytes<=w2n(table_address row) /\w2n log+journal_bytes<=w2n hp.
Definition journal_delete_layout {F}(en:state 64 F)(log:word 64):=exists hp row,
truncate_row en hp row /\has_word en(strlit "t")(table_address row) /\w2n log+journal_bytes<=w2n(table_address row).
Local Opaque evaluate guest_table guestAst.
Theorem journal_control_retains_pointers {F} root(start s t:state 64 F)p log count outer prior ret:
mapped start ->88<=w2n log ->count<=journal_capacity ->journal_control p=true ->
(forall en,reached root start(function_body guestFn_htab_set)en ->journal_set_layout en log) ->
(forall en,reached root start(function_body guestFn_htab_del)en ->journal_delete_layout en log) ->
reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers s log count outer prior ->retained_journal_pointers t log count outer prior.
Proof.
intros M Low Cap Check Sets Deletes At Run Past.
set(P:=fun u:state 64 F=>retained_journal_pointers u log count outer prior).
assert(Calls:returning_frame_calls root start P journal_table_update).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold journal_table_update in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Sets en Site)as(h & r & k & v & Row & H & Fit & T & K & V & Before & Top).
exact(setter_retains_journal en fin h r log count outer prior k v rv Row H Fit(path_mapped _ _ _ _ M Site)T K V Low Before Top Cap Hist Ev).
- assert(D:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h & r & Row & T & Before).
exact(deletion_retains_journal en fin h r log count outer prior rv Row(path_code _ _ (proj1 M)_ _ Site)T Before Cap Hist Ev). }
assert(Global:forall q,journal_global_write q=true ->normal_frame root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[x|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _ <-;exact Hist. }
exact(checked_normal_frame_control root start P(proj1 M)journal_global_write journal_table_update Calls Global p Check s t _ At Run Logic.I Past).
Qed.
End Qz162f.

Module Qz1630.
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
Import Qz1 Qz159 Qzd57 Qzd83 Qzdd8 Qzdd7 Qzdd6 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1419 Qz15f1 Qzdd9 Qz162a Qz1418 Qz15e6 Qz9fd Qzdb Qz46.
Import Qz162b Qz1617 Qz1618 Qze1d Qz5c4 Qz186 Qz183 Qz63.
Lemma journal_lookup_key_width {F}(s:state 64 F)hp row bytes:
truncate_row s hp row ->has_word s(strlit "t")(table_address row) ->eval s journal_key_length=Some(ValWord bytes) ->
w2n bytes=table_bytes row.
Proof.
intros((_ & Wide & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)T Read.
destruct Lay as(_ & _ & _ & _ & _ & (_ & Size) & _).
unfold journal_key_length in Read;cbn[increment eval extra.OPT_MMAP]in Read;rewrite T in Read.
change(mem_load One(table_address row+(n2w 0+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord bytes))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)in Read;[|discriminate Read].
unfold gas_cell in Size;rewrite Size in Read;injection Read as <-;destruct Wide as[[->|[->|[->| ->]]]| ->];reflexivity.
Qed.
Theorem guarded_append_retains_keys {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s journal_key_length=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit /\heap_ptr_at z(heap_next hp bytes) /\retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer.
Proof.
intros M H Fit LogEnd J N Room T O Align Row Past At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }
destruct(published_journal_payload root start mid done_ deleting tail log n (panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z & fin & Next & Pub & Fz & Names & (Target & Copy & _ ) & Keep).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold heap_ptr_at;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
intros i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key & K0 & Reg);exists key;split.
+ rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+ exact(journal_key_region_grow hp outer key(heap_next hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(newly_copied_journal_key s hp outer (heap_next hp bytes) Row Align).
+ unfold heap_next;apply aligned_align.
+ rewrite Id in T;rewrite <-(journal_lookup_key_width s hp outer bytes Row T Read);exact Span.
Qed.
End Qz1630.

Module Qz1631.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618 Qz1630.
Theorem jset_records_copied_keys {F} root(start s t:state 64 F)hp log n tab ret outer:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\retained_journal_keys z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Safe))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz1631.

Module Qz1632.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1418 Qz162d Qz162a Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz51 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618 Qz1630.
Theorem jdel_records_copied_keys {F} root(start s t:state 64 F)hp log n tab ret outer:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/exists top z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\retained_journal_keys z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:state_frame last=state_frame b ->memory_globals t=memory_globals s).
{ intro Fm;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn delete_if_missing)in Body;
cbn[delete_if_missing no_old_leaf evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(early_delete_exit_state root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last true publish_delete hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Safe))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz1632.

Module Qz1633.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz162c Qz162e Qz162f Qz2ff Qz1a3 Qz51 Qz1418.
Definition ordered_journal_updates {F} root(s:state 64 F)log:=
(forall en,reached root s(function_body guestFn_htab_set)en ->journal_set_layout en log) /\
(forall en,reached root s(function_body guestFn_htab_del)en ->journal_delete_layout en log).
Theorem returning_jset_rollback_history {F}(s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
retained_journal_pointers s log(w2n n)outer prior ->88<=w2n log ->ordered_journal_updates (function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers t log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past Low (Sets & Deletes) Run.
destruct(jset_retains_rollback_history (function_body guestFn_jset) s s t hp log n tab addr ret outer prior M H Fit Bound J Cap Count T K Row Owned Past(reached_root _ _)Run)
as(z & fin & At & Pub & Frame & Room & Hist).
pose proof(journal_control_retains_pointers (function_body guestFn_jset)s z fin publish_journal log(w2n n+1) outer prior ret
M Low ltac:(lia) (proj1 journal_control_checked) Sets Deletes At Pub Hist)as Final.
change(retained_journal_pointers (state_frame t) log(w2n n+1)outer prior);rewrite Frame;exact Final.
Qed.
Theorem returning_jdel_rollback_history {F}(s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
retained_journal_pointers s log(w2n n)outer prior ->88<=w2n log ->ordered_journal_updates (function_body guestFn_jdel)s log ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/retained_journal_pointers t log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past Low (Sets & Deletes) Run.
destruct(jdel_retains_rollback_history (function_body guestFn_jdel) s s t hp log n tab addr ret outer prior M H Fit Bound J Cap Count T K Row Owned Past(reached_root _ _)Run)
as[Same|(z & fin & At & Pub & Frame & Room & Hist)];[left;exact Same|right].
pose proof(journal_control_retains_pointers (function_body guestFn_jdel)s z fin publish_delete log(w2n n+1) outer prior ret
M Low ltac:(lia) (proj1(proj2 journal_control_checked)) Sets Deletes At Pub Hist)as Final.
change(retained_journal_pointers (state_frame t) log(w2n n+1)outer prior);rewrite Frame;exact Final.
Qed.
End Qz1633.

Module Qz1634.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz161e Qz15f1 Qz7f Qzdd7 Qz1418 Qz65a Qz659 Qz19d Qz7e Qz50 Qz1a3 Qz2ff Qz1d Qz17 Qze1d Qz9fd Qz162 Qz39b Qzd6c Qz46 Qz5 Qz3 Qz1 Qz4b Qzdb Qzd57.
Open Scope N_scope.
Import Qz162f Qz67b Qz1603 Qz1227 Qzdeb.
Local Opaque evaluate guest_table guestAst.
Theorem journal_control_frames_record_word {F} root(start s t:state 64 F)p log x ret:
mapped start ->88<=w2n log ->contained_word log journal_bytes x ->journal_control p=true ->
(forall en,reached root start(function_body guestFn_htab_set)en ->journal_set_layout en log) ->
(forall en,reached root start(function_body guestFn_htab_del)en ->journal_delete_layout en log) ->
reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t x=memory s x.
Proof.
intros M Low Cell Check Sets Deletes At Run.
set(P:=fun u:state 64 F=>memory u x=memory s x).
assert(Calls:returning_frame_calls root start P journal_table_update).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold journal_table_update in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Sets en Site)as(h & r & k & v & Row & H & Fit & T & K & V & Before & Top).
unfold P in *;rewrite <-Hist;apply(separated_row_set_word en fin h r k v rv x(proj1 Row)H Fit(path_mapped _ _ _ _ M Site)T K V Ev).
exists log,journal_bytes;refine(conj Low(conj _ (conj Top(conj _ Cell)))).
+ change(24<=16777216);lia.
+ exact(proj1(apart_as_segments _ r)(earlier_region_apart en h r log journal_bytes Row Before) _ _ (conj eq_refl eq_refl)).
- assert(D:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h & r & Row & T & Before).
unfold P in *;rewrite <-Hist;apply(runtime_delete_writes en fin r h rv(proj1 Row)(path_code _ _ (proj1 M)_ _ Site)T Ev).
intros(b & len & Seg & Start & End);pose proof(earlier_region_apart en h r log journal_bytes Row Before log journal_bytes b len(conj eq_refl eq_refl)Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;destruct Apart;lia. }
assert(Global:forall q,journal_global_write q=true ->normal_frame root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[value|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _ <-;exact Hist. }
exact(checked_normal_frame_control root start P(proj1 M)journal_global_write journal_table_update Calls Global p Check s t _ At Run Logic.I eq_refl).
Qed.
End Qz1634.

Module Qz1635.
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
Import Qz1 Qz159 Qzd57 Qzd83 Qzdd8 Qzdd7 Qzdd6 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1419 Qz15f1 Qzdd9 Qz162a Qz1418 Qz15e6 Qz9fd Qzdb Qz46.
Import Qz162b Qz1617 Qz1618 Qze1d Qz5c4 Qz186 Qz183 Qz63.
Import Qz1622.
Theorem guarded_append_targets {F} root(start s t:state 64 F)deleting tail hp log n tab flag (old:word 64) ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->
A tab hp ->journal_targets s log(w2n n) A ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s journal_key_length=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit /\heap_ptr_at z(heap_next hp bytes) /\journal_targets z log(w2n n+1) A.
Proof.
intros M H Fit LogEnd J N Room T O Good Past At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }

assert(Hist:journal_targets mid log(w2n n) A).
{ intros i I;destruct(Past i I)as(a & k & v & Tab & Key & Saved & Allowed).
exists a,k,v;rewrite !(Word i _ I) by lia;auto. }
destruct(journal_targets_append root start mid done_ deleting tail log n tab hp flag old ret A Jm Nm Room Bound Tm K Om Hist Good Record Body)
as(z & fin & Next & Pub & Fz & Names & Targets).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ Targets)))))).
unfold heap_ptr_at;rewrite Names,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1635.

Module Qz1636.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz162c Qz162e Qz162f Qz2ff Qz1a3 Qz51 Qz1418.

Import Qz1631 Qz1632 Qz1633 Qz1634 Qz1618 Qz1617 Qzdd6 Qz46 Qz39b.
Lemma published_keys_at_return {F} root(start z fin t:state 64 F)p log count top outer ret:
mapped start ->88<=w2n log ->w2n log+journal_bytes<=dimword 64 ->count<=journal_capacity ->
ordered_journal_updates root start log ->journal_control p=true ->reached root start p z ->
evaluate(p,z)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->retained_journal_keys z log count top outer ->
retained_journal_keys t log count top outer.
Proof.
intros M Low Fit Cap (Sets & Dels) Check Site Run Exit Past.
refine(retained_keys_transport z t log count count top top outer outer ltac:(lia) eq_refl _ (fun k R=>R) Past).
intros i off Below Off;unfold gas_cell;change(gas_cell(state_frame t)(journal_slot log i)off=gas_cell z(journal_slot log i)off);rewrite Exit.
assert(Cell:Qz67b.contained_word log journal_bytes (journal_slot log i+n2w off)%w).
{ destruct(journal_slot_range log i ltac:(lia) Fit)as(Pos & End).
unfold Qz67b.contained_word;rewrite frame_slot_offset by lia;destruct Off;lia. }
exact(journal_control_frames_record_word root start z fin p log _ ret M Low Cell Check Sets Dels Site Run).
Qed.
End Qz1636.

Module Qz1637.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618 Qz1630.
Import Qz1622 Qz1635 Qz1632 Qz1636 Qz1633 Qz1634 Qz162f Qz67b Qz1418 Qz162e.
Theorem jset_publishes_catalog {F} root(start s t:state 64 F)hp log n tab ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
A tab hp ->journal_targets s log(w2n n) A ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\journal_targets z log(w2n n+1) A.
Proof.
intros M H Fit Bound J Cap Count T Good Past At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:journal_targets b log(w2n n) A).
{ unfold journal_targets,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(guarded_append_targets root start b last false publish_journal hp log n tab (Word x)y ret A Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Good PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Safe))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
Import Qz1418 Qz162d Qz162a Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz51 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618 Qz1630.
Theorem jdel_publishes_catalog {F} root(start s t:state 64 F)hp log n tab ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
A tab hp ->journal_targets s log(w2n n) A ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/exists top z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\journal_targets z log(w2n n+1) A.
Proof.
intros M H Fit Bound J Cap Count T Good Past At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:state_frame last=state_frame b ->memory_globals t=memory_globals s).
{ intro Fm;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn delete_if_missing)in Body;
cbn[delete_if_missing no_old_leaf evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(early_delete_exit_state root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:journal_targets b log(w2n n) A).
{ unfold journal_targets,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(guarded_append_targets root start b last true publish_delete hp log n tab (Word x)y ret A Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Good PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Safe))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz1637.

Module Qz1638.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz162c Qz162e Qz162f Qz2ff Qz1a3 Qz51 Qz1418.

Import Qz1631 Qz1632 Qz1633 Qz1634 Qz1618 Qz1617 Qzdd6 Qz46 Qz39b.
Import Qz1622 Qz1637.
Lemma published_catalog_at_return {F} root(start z fin t:state 64 F)p log count (A:word 64 -> word 64 -> Prop) ret:
mapped start ->88<=w2n log ->w2n log+journal_bytes<=dimword 64 ->count<=journal_capacity ->
ordered_journal_updates root start log ->journal_control p=true ->reached root start p z ->
evaluate(p,z)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->journal_targets z log count A ->
journal_targets t log count A.
Proof.
intros M Low Fit Cap (Sets & Dels) Check Site Run Exit Past.
intros i Below;destruct(Past i Below)as(a & k & v & Tab & Key & Saved & Allowed).
assert(Kept:forall off,off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell z(journal_slot log i)off).
{ intros off Off;unfold gas_cell;change(gas_cell(state_frame t)(journal_slot log i)off=gas_cell z(journal_slot log i)off);rewrite Exit.
assert(Cell:Qz67b.contained_word log journal_bytes (journal_slot log i+n2w off)%w).
{ destruct(journal_slot_range log i ltac:(lia) Fit)as(Pos & End).
unfold Qz67b.contained_word;rewrite frame_slot_offset by lia;lia. }
exact(journal_control_frames_record_word root start z fin p log _ ret M Low Cell Check Sets Dels Site Run). }
exists a,k,v;rewrite !(Kept _) by lia;auto.
Qed.
Theorem returning_jset_journal_catalog {F}(s t:state 64 F)hp log n tab ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->A tab hp ->
journal_targets s log(w2n n)A ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z,reached(function_body guestFn_jset)s publish_journal z /\heap_ptr_at z top /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\journal_targets t log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past Low Updates Run.
destruct(jset_publishes_catalog _ s s t hp log n tab ret A M H Fit Bound J Cap Count T Good Past(reached_root _ _)Run)
as(top & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys).
exists top,z;refine(conj Site(conj Hp(conj Range(conj Az _)))).
exact(published_catalog_at_return _ s z fin t publish_journal log(w2n n+1)A ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Site Ev Exit Keys).
Qed.
Theorem returning_jdel_journal_catalog {F}(s t:state 64 F)hp log n tab ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->A tab hp ->
journal_targets s log(w2n n)A ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jdel)s log ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists top z,reached(function_body guestFn_jdel)s publish_delete z /\heap_ptr_at z top /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\journal_targets t log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past Low Updates Run.
destruct(jdel_publishes_catalog _ s s t hp log n tab ret A M H Fit Bound J Cap Count T Good Past(reached_root _ _)Run)
as[Same|(top & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys)];[left;exact Same|right].
exists top,z;refine(conj Site(conj Hp(conj Range(conj Az _)))).
exact(published_catalog_at_return _ s z fin t publish_delete log(w2n n+1)A ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Site Ev Exit Keys).
Qed.
End Qz1638.

Module Qz1639.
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
Import Qzddf Qzdd9 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Import Qz1615 Qz1566 Qzde3 Qz8c.
Import Qzf0b Qz135a Qzd6a Qzd66 Qz6b5.

Import Qz161f Qz6b0 Qzeb7 Qzd6b Qzd57 Qz183 Qz889.

Import Qz1628 Qz1627 Qz31f.

Import Qz1629 Qz1638 Qz1622 Qz1633 Qz1418 Qz46b.
Definition known_journal_table {F}(en:state 64 F)tx (outer:word 64) prior (tab key:word 64):Prop:=
(exists off,List.In off [16;48;64] /\leaf_table_slot en tx off tab) \/tab=outer \/registered_storage_table prior tab.
End Qz1639.

Module Qz163a.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623 Qz1627 Qzf0b.

Import Qz1639 Qz889 Qz6b0 Qz183.

Import Qz1626 Qz1c8.
Lemma restored_tx_slot {F}(s t:state 64 F)tx log off tab:
w2n tx+72<=dimword 64 ->off+8<=72 ->memaddrs t=memaddrs s ->preserves_rollback_records s t tx log ->
leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab.
Proof.
intros Room Size D Save (Access & Val);split;[rewrite D;exact Access|].
assert(Cell:contained_word tx 72 (tx+n2w off)%w)by(unfold contained_word;rewrite frame_slot_offset by lia;lia).
unfold gas_cell in *;rewrite(Save _ (or_introl Cell));exact Val.
Qed.
End Qz163a.

Module Qz163b.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623 Qz1627 Qzf0b.

Import Qz1639 Qz889 Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.
Definition retained_inner_layout (top:word 64)(old:table_instance)(next:word 64)(row:table_instance):=
table_address row=table_address old /\table_bytes row=table_bytes old /\w2n top<=w2n next /\
forall b len,instance_segments row b len ->instance_segments old b len \/w2n top<=w2n b.




Lemma retained_inner_key top old next row key:retained_inner_layout top old next row ->
journal_key_region top old key ->journal_key_region next row key.
Proof.
intros(Id & Size & Grow & Regions)(stop & A & B & Fits & Low & Apart).
exists stop;split;[exact A|split;[exact B|split;[rewrite Size;exact Fits|split;[lia|]]]].
intros b len Seg;destruct(Regions b len Seg)as[S|Fresh];[exact(Apart b len S)|left;lia].
Qed.














Lemma relocated_inner_layout {F}(s:state 64 F)hp row next nodes order:
truncate_row s next(Qze20.relocated_row row hp nodes order) ->w2n hp<=w2n next ->
retained_inner_layout hp row next(Qze20.relocated_row row hp nodes order).
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
split;[reflexivity|split;[reflexivity|split;[exact Grow|]]].
intros b len [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- left;left;auto.
- right;apply N.le_refl.
- right;cbn[Qze20.relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
- right;cbn[Qze20.relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
Theorem surviving_inner_key_history {F}(s t:state 64 F)tx log count oldcount hp next oldrows rows:
count<=oldcount ->oldcount<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
preserves_rollback_records s t tx log ->
(forall r,List.In r oldrows ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys s log oldcount hp r) ->
(forall r,List.In r rows ->exists old,List.In old oldrows /\retained_inner_layout hp old next r) ->
forall r,List.In r rows ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys t log count next r.
Proof.
intros Le Cap Fit Frame Hist Move r I;destruct(Move r I)as(old & O & Line).
destruct(Hist old O)as(Low & Keys);pose proof Line as(Id & _);split;[rewrite Id;exact Low|].
apply(retained_keys_transport s t log count oldcount hp next old r Le Id);[|intros k;exact(retained_inner_key hp old next r k Line)|exact Keys].
intros i off Lt Off;assert(Size:off+8<=32)by(destruct Off as[->| ->];lia).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
unfold gas_cell;apply Frame;right;unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz163b.

Module Qz163c.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz260 Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz67b Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1611.
Lemma updated_inner_registry prior src row:
List.In src prior ->table_address row=table_address src ->table_bytes row=32 ->table_bytes src=32 ->
forall ptr,registered_storage_table(row::keep_other_storage_rows row prior)ptr <->registered_storage_table prior ptr.
Proof.
intros In Id W S ptr;split.
- intros(q & [<-|Other] & A & Width);[exists src;split;[exact In|split;congruence]|].
exists q;apply other_storage_rows in Other;exact(conj(proj1 Other)(conj A Width)).
- intros(q & I & A & Width);destruct(classic(table_address q=table_address row))as[Eq|Ne].
+ exists row;split;[left;reflexivity|split;congruence].
+ exists q;split;[right;apply other_storage_rows;auto|auto].
Qed.
Theorem updated_transaction_inner {F}(s t:state 64 F)tx hp top log buf outer prior src row:
transaction_storage_directory s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address src) ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->older_region_framed s t hp src ->
outer_update_form src row hp ->truncate_row t top row ->
transaction_storage_directory t tx top log buf outer (row::keep_other_storage_rows row prior).
Proof.
intros Dir In Tx Order Pt A Size G Dom Byte Keep Form New.
destruct Dir as(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & Dir & Owned).
pose proof Dir as(R & JL & Old & Pairs).
destruct(Old src In)as(Src & (Width & Buf) & L & Sep).
assert(Id:table_address row=table_address src /\table_bytes row=32)by(destruct Form as[->|(ns & ord & ->)];exact(conj eq_refl Width)).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(row_segments_below s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Slot|unfold gas_cell in *;rewrite(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(earlier_region_apart s hp src tx 72 Src Order)|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Cells:forall q,truncate_row s hp q ->apart_from(instance_segments q)src ->forall b n x,instance_segments q b n ->contained_word b n x ->memory t x=memory s x).
{ intros q ((Low & Wide & W & Rep) & _) Apart b n x Seg Cell.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Low W b n Seg)as(B & Len & End).
exact(Keep b n x B Len End ltac:(intros c k d l[-> ->] D;exact(Apart b n d l Seg D))Cell). }
assert(Peers:forall q,truncate_row s hp q ->apart_from(instance_segments q)src ->truncate_row t top q /\apart_from(instance_segments q)row).
{ intros q Q Apart;split.
- apply(raise_row_bound t hp top q);[exact(truncate_row_segments s t hp q Q Dom Byte(Cells q Q Apart))|lia].
- destruct Form as[->|(ns & ord & ->)];[exact Apart|];intros b n c k Seg Sg.
exact(relocated_row_keeps_segment_apart t src hp ns ord top b n(proj1 New)(row_segments_below s hp q b n Q Seg)
(Apart b n _ _ Seg(or_introl(conj eq_refl eq_refl))) b n c k(conj eq_refl eq_refl)Sg). }
pose proof(storage_directory_hit s t hp top log buf outer prior src row Dir In(proj1 Id)(proj2 Id)(proj1(Peers outer R Sep))New
ltac:(intros q Q _ Apart;exact(Peers q Q Apart)))as Done.
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done _)))))))));try lia;try(rewrite G by(cbn;tauto);assumption).
destruct(owned_terminal_segments s t hp outer _ _ R Dom (Cells outer R Sep)Owned)as(ns & nx & N1 & N2 & Rows).
exists ns,nx;refine(conj N1(conj N2 _));intros i value B Tg Vl;apply(proj2(updated_inner_registry prior src row In(proj1 Id)(proj2 Id)Width value));exact(Rows i value B Tg Vl).
Qed.
End Qz163c.

Module Qz163d.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz15f4 Qz17 Qz15fa Qz15ef Qze1d Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qz1603 Qz1615 Qz67b Qz1612 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qzdeb Qz1227 Qz68e Qz696 Qz2f5 Qzdee Qz260.
Import Qz163c Qz15fe Qze15 Qzd57.
Theorem inner_rollback_table_update {F}(s t:state 64 F)tx hp log buf outer prior src rv:
transaction_storage_directory s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address src) ->88<=w2n log ->
mapped s ->has_word s(strlit "t")(table_address src) ->
((exists addr value,has_word s(strlit "key")addr /\has_word s(strlit "value")value /\journal_key_region hp src addr /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top row,w2n hp<=w2n top /\outer_update_form src row hp /\truncate_row t top row /\
transaction_storage_directory t tx top log buf outer (row::keep_other_storage_rows row prior) /\forall x,contained_word log journal_bytes x ->memory t x=memory s x.
Proof.
intros Dir In Tx Ord Low M T Op;pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (_ & _ & Old & _) & _).
destruct(Old src In)as(R & (Width & _) & End & _).
pose proof(row_segments_below s hp src _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Result:exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\outer_update_form src row hp /\truncate_row t top row /\
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\memaddrs t=memaddrs s /\be t=be s /\older_region_framed s t hp src).
{ destruct Op as[(key & value & K & V & Reg & Run)|Run].
- destruct(setter_layout_globals s t hp rv M H A Fit Run)as(Names & top & Pt & Al & Size).
assert(New:exists row,outer_update_form src row hp /\truncate_row t top row).
{ destruct(resident_query_truncate_result s t hp src key value rv R H A Fit(journal_region_query hp src key Reg)M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists src;exact(conj(or_introl eq_refl)(raise_row_bound t hp top src Same(proj1 Size))).
- unfold heap_ptr_at in Ht,Pt;rewrite Pt in Ht;injection Ht as <-;exists(Qze20.relocated_row src hp ns ord);split;[right;exists ns,ord;reflexivity|exact Moved]. }
all:destruct New as(row & Form & New);exists top,row;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);refine(conj Pt(conj Al(conj Size(conj Form(conj New(conj _ (conj D(conj B _)))))))).
all:try solve[intros k [<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)]].
all:intros b n x B0 Len E Apart Cell;apply(separated_row_set_word s t hp src key value rv x(proj1 R)H Fit M T K V Run);exists b,n;exact(conj B0(conj Len(conj E(conj(proj1(apart_as_segments _ src)Apart b n(conj eq_refl eq_refl))Cell)))).
- destruct(linked_member_delete s t hp src rv(proj1 R)(proj2 R)(proj1 M)T Run)as(Rep & Shape).
assert(New:truncate_row t hp src)by(destruct(proj1 R)as(Base & Wide & W & _);exact(conj(conj Base(conj Wide(conj W Rep)))Shape)).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(Qzdee.delete_global_read s t (strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Run);exact H).
exists hp,src;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);refine(conj Pt(conj A(conj(conj(N.le_refl _)Fit)(conj(or_introl eq_refl)(conj New(conj _ (conj D(conj B _)))))))).
+ intros k [<-|[<-|[<-|[]]]];[apply(Qzdee.delete_global_read s t (strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Run)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_del,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_del,s)(proj1 M)eq_refl _ _ Run)].
+ intros b n x L Size Top Apart Cell;apply(runtime_delete_writes s t src hp rv(proj1 R)(proj1 M)T Run);intros(c & k & Seg & Start & Finish).
pose proof(Apart b n c k(conj eq_refl eq_refl)Seg)as Sep;unfold contained_word in Cell;unfold segment_apart in Sep;destruct Sep;lia. }
destruct Result as(top & row & Pt & Al & Size & Form & New & Names & D & B & Keep).
exists top,row;refine(conj(proj1 Size)(conj Form(conj New(conj _ _)))).
- exact(updated_transaction_inner s t tx hp top log buf outer prior src row Dir In Tx Ord Pt Al Size Names D B Keep Form New).
- intros x Cell;apply(Keep log journal_bytes x Low ltac:(change(24<=16777216);lia)ltac:(lia)(earlier_region_apart s hp src log journal_bytes R End)Cell).
Qed.
End Qz163d.

Module Qz163e.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623 Qz1627 Qzf0b.

Import Qz1639 Qz889 Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.
Definition inner_registry_layout hp prior next rows:=forall r,List.In r rows ->
exists old,List.In old prior /\retained_inner_layout hp old next r.
Lemma inner_registry_unchanged hp prior next:w2n hp<=w2n next ->inner_registry_layout hp prior next prior.
Proof.
intros Grow r I;exists r;split;[exact I|split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]].
Qed.
Lemma updated_inner_registry_layout {F}(s:state 64 F)hp prior src next row:
List.In src prior ->w2n hp<=w2n next ->outer_update_form src row hp ->truncate_row s next row ->
inner_registry_layout hp prior next(row::keep_other_storage_rows row prior).
Proof.
intros In Grow Form Row r [<-|Other].
- exists src;split;[exact In|];destruct Form as[->|(nodes & order & ->)].
+ split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]].
+ exact(relocated_inner_layout s hp src next nodes order Row Grow).
- apply other_storage_rows in Other;exact(inner_registry_unchanged hp prior next Grow r(proj1 Other)).
Qed.


Theorem updated_rollback_key_history {F}(s t:state 64 F)tx log count oldcount hp next prior src row:
count<=oldcount ->oldcount<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
preserves_rollback_records s t tx log ->List.In src prior ->w2n hp<=w2n next ->outer_update_form src row hp ->
truncate_row t next row ->
(forall r,List.In r prior ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys s log oldcount hp r) ->
forall r,List.In r(row::keep_other_storage_rows row prior) ->
w2n tx+72<=w2n(table_address r) /\retained_journal_keys t log count next r.
Proof.
intros Le Cap Fit Frame I Grow Form Row Keys;exact(surviving_inner_key_history s t tx log count oldcount hp next prior _
Le Cap Fit Frame Keys(updated_inner_registry_layout t hp prior src next row I Grow Form Row)).
Qed.
End Qz163e.

Module Qz163f.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623 Qz1627 Qzf0b.

Import Qz1639 Qz889 Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz163d Qz163e Qz1624.
Theorem rollback_record_updates_inner_registry {F}(s t:state 64 F)tx hp log buf outer prior src i count key rv:
transaction_storage_directory s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->88<=w2n log ->
mapped s ->w2n i<count ->count<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
(forall r,List.In r prior ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys s log count hp r) ->
gas_cell s(journal_slot log i)0=Word(table_address src) ->gas_cell s(journal_slot log i)8=Word key ->
has_word s(strlit "t")(table_address src) ->has_word s(strlit "key")key ->
((exists v,has_word s(strlit "value")v /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top rows,w2n hp<=w2n top /\inner_registry_layout hp prior top rows /\(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) /\transaction_storage_directory t tx top log buf outer rows /\
preserves_rollback_records s t tx log /\(forall r,List.In r rows ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys t log(w2n i)top r).
Proof.
intros Dir Member Tx Low M Lt Cap Fit Hist Tab K0 T K Op.
destruct(Hist src Member)as(Order & Keys);destruct(Keys i Lt Tab)as(actual & Read & Reg);rewrite K0 in Read;injection Read as <-.
assert(Act:(exists addr v,has_word s(strlit "key")addr /\has_word s(strlit "value")v /\journal_key_region hp src addr /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t)).
{ destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]. }
destruct(inner_rollback_table_update s t tx hp log buf outer prior src rv Dir Member Tx Order Low M T Act)as(top & row & Grow & Form & New & After & Frame).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Ready & _) & _).
destruct(Ready src Member)as(R & (Width & _) & _).
pose proof(row_segments_below s hp src _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Run:table_restore_run s t rv)by(destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]).
assert(Keep:preserves_rollback_records s t tx log).
{ intros x [Cell|Cell];[|exact(Frame x Cell)];refine(rollback_frames_transaction s t tx hp log buf outer prior rv Dir Tx ltac:(lia) M _ Run x Cell).
right;exists src;auto. }
assert(Ids:table_address row=table_address src /\table_bytes row=32)by(destruct Form as[->|(ns & ord & ->)];exact(conj eq_refl Width)).
exists top,(row::keep_other_storage_rows row prior);refine(conj Grow(conj(updated_inner_registry_layout t hp prior src top row Member Grow Form New)(conj(updated_inner_registry prior src row Member(proj1 Ids)(proj2 Ids)Width)(conj After(conj Keep _))))).
exact(updated_rollback_key_history s t tx log (w2n i)count hp top prior src row ltac:(lia) Cap Fit Keep Member Grow Form New Hist).
Qed.
End Qz163f.

Module Qz1640.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623 Qz1627 Qzf0b.

Import Qz1639 Qz889 Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.

Definition inner_key_history {F}(s:state 64 F)(tx:word 64) log count hp rows:=forall r,List.In r rows ->
w2n tx+72<=w2n(table_address r) /\retained_journal_keys s log count hp r.
Definition full_journal_directory {F}(s:state 64 F)tx (floor:word 64) log buf address prior count:=
exists hp outer rows,(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) /\
w2n floor<=w2n hp /\table_address outer=address /\transaction_storage_directory s tx hp log buf outer rows /\
retained_journal_pointers s log count outer rows /\retained_journal_keys s log count hp outer /\inner_key_history s tx log count hp rows.
Lemma full_directory_frame {F}(s t:state 64 F)tx floor log buf address prior count:state_frame t=state_frame s ->
full_journal_directory s tx floor log buf address prior count ->full_journal_directory t tx floor log buf address prior count.
Proof.
intros Frame(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof(f_equal (@memory 64 F)Frame:memory t=memory s)as Mem.
exists hp,outer,rows;refine(conj Registry(conj Grow(conj Id(conj(transaction_directory_same_frame s t _ _ _ _ _ _ Frame Dir)(conj _ (conj _ _)))))).
- unfold retained_journal_pointers,gas_cell;rewrite Mem;exact Ptr.
- unfold retained_journal_keys,gas_cell;rewrite Mem;exact Keys.
- unfold inner_key_history,retained_journal_keys,gas_cell;rewrite Mem;exact Inner.
Qed.
Lemma rollback_outer_key_directory {F}(s t:state 64 F)tx floor log buf address prior count:
mapped s ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->0<w2n count<=journal_capacity ->
FLOOKUP(globals s)journal_key=Some(ValWord count) ->full_journal_directory s tx floor log buf address prior(w2n count) ->
gas_cell s(journal_slot log(count-n2w 1)%w)0=Word address ->evaluate(journal_body,s)=(None,t) ->
preserves_rollback_records s t tx log /\full_journal_directory t tx floor log buf address prior(w2n(count-n2w 1)%w).
Proof.
intros M Tx Ord Low Cap C(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner)Target B.
destruct(framed_outer_rollback s t tx hp log buf outer rows count M Dir Tx ltac:(congruence) Low C Cap Ptr Keys ltac:(congruence)B)
as(_ & Save & top & row & More & Addr & Post & Retained & Copies).
pose proof(outer_transaction_frame s t tx hp log buf outer rows count M Dir Tx ltac:(congruence) C Cap Ptr Keys ltac:(congruence)B)as TxSave.
assert(Keep:preserves_rollback_records s t tx log)by(intros x [Cell|Cell];[exact(TxSave x Cell)|exact(Save x Cell)]).
split;[exact Keep|];exists top,row,rows;refine(conj Registry(conj(N.le_trans _ _ _ Grow More)(conj(eq_trans Addr Id)(conj Post(conj Retained(conj Copies _)))))).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & _).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Lt:w2n(count-n2w 1)%w<=w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);lia).
exact(surviving_inner_key_history s t tx log _ _ hp top rows rows Lt(proj2 Cap)ltac:(pose proof(w2n_lt hp);lia)Keep Inner(inner_registry_unchanged hp rows top More)).
Qed.
End Qz1640.

Module Qz1641.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623 Qz1626 Qz1624.
Import Qz163b Qz163f Qz1640 Qz163e.
Lemma nonouter_key_update {F}(en fin:state 64 F)tx hp log buf outer rows count i tab key rv:
transaction_storage_directory en tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->
w2n log+journal_bytes<=w2n hp ->mapped en ->w2n i<count ->count<=journal_capacity ->inner_key_history en tx log count hp rows ->
gas_cell en(journal_slot log i)0=Word tab ->gas_cell en(journal_slot log i)8=Word key ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(external_rollback_target en tx hp log outer rows \/exists src,List.In src rows /\table_address src=tab) ->
((exists v,has_word en(strlit "value")v /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) ->
exists top rs,w2n hp<=w2n top /\(forall ptr,registered_storage_table rs ptr <->registered_storage_table rows ptr) /\
transaction_storage_directory fin tx top log buf outer rs /\preserves_rollback_records en fin tx log /\inner_key_history fin tx log(w2n i)top rs.
Proof.
intros Dir Tx Ord Low Bound M Lt Cap Hist Target Copy T K Kind Op;destruct Kind as[Ext|(src & I & <-)].
- assert(Act:table_restore_run en fin rv)by(destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]).
destruct(external_rollback_table en fin tx hp log buf outer rows rv Dir Tx Ord Low Bound M Ext Act)as(top & Grow & After & Save).
assert(Keep:preserves_rollback_records en fin tx log)by(intros x[Cell|Cell];[exact(rollback_frames_transaction en fin tx hp log buf outer rows rv Dir Tx Ord M(or_introl Ext)Act x Cell)|exact(Save x Cell)]).
exists top,rows;refine(conj Grow(conj(fun ptr=>iff_refl _)(conj After(conj Keep _)))).
exact(surviving_inner_key_history en fin tx log (w2n i) count hp top rows rows ltac:(lia) Cap ltac:(pose proof(w2n_lt hp);lia)Keep Hist(inner_registry_unchanged hp rows top Grow)).
- destruct(rollback_record_updates_inner_registry en fin tx hp log buf outer rows src i count key rv Dir I Tx Low M Lt Cap ltac:(pose proof(w2n_lt hp);lia) Hist Target Copy T K Op)
as(top & rs & Grow & Move & Registry & After & Saved & Post).
exists top,rs;auto 8.
Qed.
End Qz1641.

Module Qz1642.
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
Import Qzddf Qzdd9 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Import Qz1615 Qz1566 Qzde3 Qz8c.
Import Qzf0b Qz135a Qzd6a Qzd66 Qz6b5.

Import Qz161f Qz6b0 Qzeb7 Qzd6b Qzd57 Qz183 Qz889.
Import pan_commonProps.
Import Qz1627.
Lemma bound_row_nth {A B:Type}(P:A->B->Prop)xs ys i x:List.Forall2 P xs ys ->List.nth_error xs i=Some x ->
exists y,List.nth_error ys i=Some y /\P x y.
Proof.
intros R;revert i;induction R as[|a b xs ys H More IH];intros [|i] At;cbn in At;try discriminate;[injection At as <-;exists b;auto|exact(IH i At)].
Qed.
End Qz1642.

Module Qz1643.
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
Import Qzddf Qzdd9 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Import Qz1615 Qz1566 Qzde3 Qz8c.
Import Qzf0b Qz135a Qzd6a Qzd66 Qz6b5.

Import Qz161f Qz6b0 Qzeb7 Qzd6b Qzd57 Qz183 Qz889.
Import pan_commonProps.
Import Qz1627.
Import Qz1642 Qz1639 Qz161f.
Lemma transaction_journal_index off:List.In off [16;48;64] ->
exists i spec,List.nth_error tx_rows i=Some spec /\record_offset spec=off /\i<>3%nat.
Proof.
intros [<-|[<-|[<-|[]]]];[exists 1%nat,(Build_record_table 16 20 24 32)|exists 5%nat,(Build_record_table 48 32 32 8)|exists 7%nat,(Build_record_table 64 52 56 8)];repeat split;discriminate.
Qed.
Theorem transaction_journal_external {F}(s:state 64 F)bs tx hp log key outer prior msg fence first owns off tab:
runtime_tables_owning s bs tx msg fence first owns ->owns tx 72 ->owns log journal_bytes ->
(forall r,List.In r prior ->forall b n,instance_segments r b n ->owns b n) ->
transaction_storage_directory s tx hp log key outer prior ->has_word s(strlit "t")tab ->List.In off [16;48;64] ->
leaf_table_slot s tx off tab ->external_rollback_target s tx hp log outer prior.
Proof.
intros Live Seen Log Inner Dir T Ix Slot;destruct(transaction_journal_index off Ix)as(i & spec & At & Off & Ne).
pose proof Live as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & W & Group & ND & Bounds).
destruct(bound_row_nth _ _ _ i spec Tr At)as(r & Ar & (Sr & _)).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8) Tr eq_refl)as(o & Ao & (So & _)).
pose proof(proj2(proj1(proj2 Dir)))as OuterValue.
assert(Diff:tab<>table_address outer).
{ destruct Sr as(_ & Rv);rewrite Off,(proj2 Slot)in Rv;injection Rv as Id.
destruct So as(_ & Ov);change(gas_cell s tx 32=Word(table_address o))in Ov;rewrite OuterValue in Ov;injection Ov as Io.
rewrite !map_app in ND;apply NoDup_app_remove_r in ND;apply NoDup_app_remove_l in ND.
intros Same;apply Ne;apply(proj1(List.NoDup_nth_error _)ND i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,Ar;discriminate.
- rewrite !List.nth_error_map,Ar,Ao;cbn;congruence. }
apply(runtime_external_rollback_target s bs tx hp log key outer prior msg fence first owns tab Live Seen Log Inner Dir T Diff).
exists tx,tx_rows,spec;split;[right;left;auto|split;[eapply List.nth_error_In;exact At|rewrite Off;exact Slot]].
Qed.
End Qz1643.

Module Qz1644.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qz599 Qze04 Qzded Qzd6b Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze3d Qze39 Qze3c Qz66e Qz66d Qz679.
Import Qze44 Qze48 Qz67b Qz5c5 Qze1f.
Import Qze52 Qze53 Qze20 Qzdea Qze49.
Import Qzdec.
Import Qze56 Qze57 Qz843.

Import Qzefd Qze51 Qzefc Qze55 Qze58.
Import Qzdeb.
Theorem rollback_table_child_rows_framed {F}(s t:state 64 F)floor hp child account storage target ret:
child_access_rows s floor child account storage ->frame_record child ->w2n floor<=w2n hp ->
reusable_instance_ready s hp target ->apart_from(instance_segments account)target ->apart_from(instance_segments storage)target ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->has_word s(strlit "t")(table_address target) ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
child_access_rows t floor child account storage /\(forall x,w2n heap_limit<=w2n x ->memory t x=memory s x).
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Fr Grow Ready Aa Ab Ptr Limit M T Run.
assert(Inv:memaddrs t=memaddrs s /\be t=be s).
{ destruct Run as[(key & value & K & V & E)|E];destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);auto. }
assert(High:forall x,w2n heap_limit<=w2n x ->memory t x=memory s x).
{ destruct Run as[(key & value & K & V & E)|E].
- exact(reusable_set_high s t hp target key value ret Ready Ptr Limit M T K V E).
- intros x H;apply(runtime_delete_writes s t target hp ret Ready(proj1 M)T E).
destruct Ready as(Base & Width & Wide & Contents);intros(b & n & Seg & Start & End).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b n Seg)as(_ & _ & Top);lia. }
assert(P:forall r,truncate_row s floor r ->apart_from(instance_segments r)target ->truncate_row t floor r).
{ intros r R Sep;apply(truncate_row_segments s t floor r R (proj1 Inv)(proj2 Inv)).
pose proof R as((Base & Width & Wide & Contents) & _).
intros b n x Seg Own;destruct(reusable_table_contents_segments s floor _ _ _ _ Contents Base Wide b n Seg)as(Low & Len & Top).
destruct Run as[(key & value & K & V & E)|E].
- exact(reusable_set_segment s t hp target key value ret Ready Ptr Limit M T K V E b n x Low Len ltac:(lia)(proj1(apart_as_segments _ _)Sep b n Seg)Own).
- apply(runtime_delete_writes s t target hp ret Ready(proj1 M)T E);intros(c & k & Hit & Start & End).
pose proof(Sep b n c k Seg Hit)as S;unfold contained_word in Own;unfold segment_apart in S;destruct S;lia. }
assert(Keep:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply High;destruct Fr as(Low & End & _);change(w2n heap_limit<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact High].
unfold child_access_rows;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.

Theorem rollback_table_child_rows {F}(s t:state 64 F)floor hp child account storage target ret:
child_access_rows s floor child account storage ->frame_record child ->w2n floor<=w2n hp ->
reusable_instance_ready s hp target ->apart_from(instance_segments account)target ->apart_from(instance_segments storage)target ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->has_word s(strlit "t")(table_address target) ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
child_access_rows t floor child account storage.
Proof.
intros Rows Fr Grow Ready Aa Ab Ptr Limit M T Run.
exact(proj1(rollback_table_child_rows_framed s t floor hp child account storage target ret Rows Fr Grow Ready Aa Ab Ptr Limit M T Run)).
Qed.
End Qz1644.

Module Qz1645.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qz599 Qze04 Qzded Qzd6b Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze3d Qze39 Qze3c Qz66e Qz66d Qz679.
Import Qze44 Qze48 Qz67b Qz5c5 Qze1f.
Import Qze52 Qze53 Qze20 Qzdea Qze49.
Import Qzdec.
Import Qze56 Qze57 Qz843.

Import Qzefd Qze51 Qzefc Qze55 Qze58.
Import Qzdeb.
Import Qz2ff Qz1644 Qz65a Qz659 Qz19d Qz7e Qz5f7 Qzf4b.


Definition restore_table_writer f:=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "htab_del").
End Qz1645.

Module Qz1646.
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
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qzd6b Qzd68.
Import Qzd77.
Import Qz154 Qzd78 Qzdec Qzdeb Qzd6c Qzdea Qz9fa Qz2bf Qzded Qz5d3 ProtectedGlobal Qz2f5.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz2f5.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze49 Qze1e Qze48 Qz161 Qze15 Qze1d.
Import Qze5 Qzefa Qzefc Qzefe Qz843.
Import Qz1643 Qzf0b Qz1614 Qz1639 Qz15e6 Qz1642 Qz1612 Qz6b0.
Theorem child_rows_journal_target {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns child floor a b tab k:
runtime_tables_owning s bs tx msg fence first owns ->
transaction_storage_directory s tx hp log buf outer rows ->
(forall r,List.In r rows ->forall c n,instance_segments r c n ->owns c n) ->
child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
known_journal_table s tx(table_address outer)rows tab k ->
exists r,table_address r=tab /\reusable_instance_ready s hp r /\
apart_from(instance_segments a)r /\apart_from(instance_segments b)r.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Dir Covered C Ac St Known.
pose proof Dir as(_ & Slot & _ & _ & Ptr & _ & _ & _ & Directory & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(reusable_address_unique s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

assert(Selected:(exists r,List.In r(old++fresh) /\table_address r=tab) \/registered_storage_table rows tab).
{ destruct Known as[(off & Ix & Bind)|[Eq|Reg]];[left|left|now right].
- destruct(transaction_journal_index off Ix)as(i & spec & At & Off & _).
destruct(bound_row_nth _ _ _ i spec Tx At)as(r & I & ((L & S) & _)).
exists r;split;[apply in_or_app;right;eapply List.nth_error_In;exact I|].
rewrite Off,(proj2 Bind)in S;congruence.
- destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8) Tx eq_refl)as(r & I & ((L & S) & _)).
exists r;split;[apply in_or_app;right;eapply List.nth_error_In;exact I|].
change(gas_cell s tx 32=Word(table_address r))in S;rewrite(proj2 Slot)in S;congruence. }
destruct Selected as[(r & Ir & Id)|(r & Ir & Id & Width)].
- assert(R:List.In r((old++fresh)++[account;storage]))by(apply in_or_app;auto).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q [account;storage] ->table_address r<>table_address q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2 (map table_address(old++fresh))[table_address storage](table_address account) Unique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir.
- change(List.NoDup(map table_address(old++fresh)++[table_address account;table_address storage]))in Unique.
pose proof(List.NoDup_remove_1 (map table_address(old++fresh))[table_address storage](table_address account)Unique)as TailUnique.
apply(List.NoDup_remove_2 (map table_address(old++fresh))[](table_address storage) TailUnique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir. }

exists r;refine(conj Id(conj(proj1(proj1 Group r R)) _));rewrite Aeq,Beq;split.
+ exact(proj2 Group r account R Ia (Dis account ltac:(cbn;auto))).
+ exact(proj2 Group r storage R Ib (Dis storage ltac:(cbn;auto))).
- exists r;refine(conj Id(conj(proj1(proj1(proj1(proj2(proj2 Directory))r Ir))) _)).
rewrite Aeq,Beq;split;intros warm_base warm_len region_base region_len W Seg;
first [pose proof(proj2(proj1 Group account Ia)region_base region_len warm_base warm_len(Covered r Ir region_base region_len Seg)W)as Sep
|pose proof(proj2(proj1 Group storage Ib)region_base region_len warm_base warm_len(Covered r Ir region_base region_len Seg)W)as Sep];
unfold segment_apart in *;tauto.
Qed.


Import Qz1645 Qz7e.
End Qz1646.

Module Qz1647.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df.
Import Qz2b2 Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2.
Import Qz19d Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4.
Import PlacedSites Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont.
Import Qzfc7 Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95.
Import Qzfb8 Qzfb9 Qz2f4 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9.
Import Qz942 Qzfd3 Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4.
Import Qz941 CoreSites3 Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e.
Import Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016.
Import Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c.
Import Qz8d9 Qz123d Qz123e Qz123f Qz1240 Qz1241.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Lower-side soundness for ProvCheck's unchanged checker. Alongside okH (p+c<=H), a tracked
   pointer local is at least L. Allocation results enter at L when the heap pointer is above L. *)
Definition okLo {F}(L:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->L<=w2n p.
Definition okGLo {F}(L:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->L<=w2n p.

Lemma okLo_keep {F} L env pr(s u:state 64 F):okLo L env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okLo L(ck pr env)u.
Proof. intros O K x c p I Lk;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in Lk;exact(O x c p I' Lk). Qed.

Lemma ptr_low {F} H L env(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okLo L env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(pform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;pose proof(Ol _ _ _ I Lp)as Lo;rewrite Wa by lia;lia.
Qed.
Lemma gptr_low {F} H L stat(s:state 64 F) e n a:H<dimword 64 ->okG H stat s ->okGLo L stat s ->gptr_ok stat e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol P E;unfold gptr_ok in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(gform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;pose proof(Ol _ _ _ I Lp)as Lo;rewrite Wa by lia;lia.
Qed.
Lemma idx_low {F}(s:state 64 F) x i(p iv k a:word 64) b H L:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->w2n p+b*w2n k<=H ->L<=w2n p ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->L<=w2n a.
Proof.
intros Hd Lx Li Lt Room Lo E;destruct(mul_word_eval s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
Qed.
Lemma ptr2_low {F} stat H L env ix(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okLo L env s ->okIx ix s ->
okG H stat s ->okGLo L stat s ->ptr_ok2 stat env ix e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol Oi Og Ogl P E;apply orb_true_iff in P as[P|P];[|exact(gptr_low H L stat s e n a Hd Og Ogl P E)].
apply orb_true_iff in P as[P|P];[exact(ptr_low H L env s e n a Hd O Ol P E)|].
unfold iptr_ok in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(cmem_in _ _ _ Q2)as(r & Ir & Le).
pose proof(ipat_sound e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Ol _ _ _ Ir Lx)as Lo;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(idx_low s x i p iv k a bnd H L Hd Lx Li Lt ltac:(nia)Lo _).
destruct o;[left|right];exact E.
Qed.
Lemma decenv_low {F} stat H L env(s:state 64 F) x e0 val:H<dimword 64 ->okH H env s ->okLo L env s ->okG H stat s ->okGLo L stat s ->
eval s e0=Some val ->okLo L(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Ol Og Ogl Ev.
assert(Kp:okLo L(ck(neqv x)env)(set_var x val s))by(apply(okLo_keep L env _ s _ Ol);intros k K;apply set_var_key;exact(neqv_true x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(pform_sound s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(aget_in _ _ _ Ag)Lp)as Bd;pose proof(Ol _ _ _(aget_in _ _ _ Ag)Lp)as Lo.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(gform_sound s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(aget_in _ _ _ Ag)Lp)as Bd;pose proof(Ogl _ _ _(aget_in _ _ _ Ag)Lp)as Lo.
rewrite Wa by lia;lia.
Qed.
Theorem alloc_low {F}(x z:state 64 F) args b ls rt(nv:word 64) v L:code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\L<=w2n p.
Proof.
intros C(vs & A' & Lk & _)A(hp & Hp & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in Lk;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lk)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|exact Hle].
Qed.

Section BAct.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.
Lemma chk_step_band se env ix p(s:state 64 F) q u:lreach b e p s ->chk isW wreq spec inS stat se env ix p=true ->
okH H env s ->okLo L env s ->okIx ix s ->sok se s ->lchild p s q u ->
exists se' env' ix',chk isW wreq spec inS stat se' env' ix' q=true /\okH H env' u /\okLo L env' u /\okIx ix' u /\sok se' u.
Proof.
intros At A O Ol Oi So Lc;pose proof(lreach_code b e p s C At)as Cs.
destruct Lc;cbn[chk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|split;[|exact(sok_cons se s x sh val So(eq_sym H1))]]]].
+ exact(decenv_ok isW wreq spec inS stat H env s x e0 val Hd O(HG _ _ At)H0).
+ exact(decenv_low stat H L env s x e0 val Hd O Ol(HG _ _ At)(HGl _ _ At)H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
- exists se,env,ix;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split;[|split]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okLo_keep L env _ s u Ol);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ apply(okLo_keep L env _ s _ Ol);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !ck_idem;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
split;
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|split;[apply(okLo_keep L env _ s u Ol);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))]]] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okLo_keep L env _ s _ Ol);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|].
assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
assert(Six:okIx(ck(neqv key)ix)(set_var key val(set_locals(locals s)u))).
{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(KeepL:okLo L(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okLo_keep L env _ s _ Ol);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Sv:sok((key,sh)::se)(set_var key val(set_locals(locals s)u))).
{ lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact(conj Keep(conj KeepL(conj Six Sv)))].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact(conj Keep(conj KeepL(conj Six Sv)));destruct(cval a0)as[w|]eqn:Cw;[|exact(conj Keep(conj KeepL(conj Six Sv)))].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(cval_sound s a0 w Cw);reflexivity).
destruct(HA key sh _ q s At)as(hp & Hp & Lh & Hh).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(ex_intro _ hp(conj Hp Hh))Ev)as(pp & -> & Bd);
destruct(alloc_low s u _ body ls rt w(ValWord pp)L Cs En Ar'(ex_intro _ hp(conj Hp Lh))Ev)as(pq & Eq & Lq) end.
injection Eq as <-.
split;[|split;[|exact(conj Six Sv)]].
+ intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
+ intros x0 c0 p0[Eq|I];[|exact(KeepL x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;exact Lq.
Qed.
Theorem chk_sound_band se env ix q(u:state 64 F):chk isW wreq spec inS stat se env ix b=true ->okH H env e ->okLo L env e ->okIx ix e ->sok se e ->lreach b e q u ->
exists se' env' ix',chk isW wreq spec inS stat se' env' ix' q=true /\okH H env' u /\okLo L env' u /\okIx ix' u /\sok se' u.
Proof.
intros A O Ol Oi So R;induction R as[|p s q u R IH Lc];[exists se,env,ix;auto|].
destruct IH as(se' & env' & ix' & A' & O' & Ol' & Oi' & S');exact(chk_step_band se' env' ix' p s q u R A' O' Ol' Oi' S' Lc).
Qed.
End BAct.

Import Qz1037.
Section BEntry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma entry_low {F} L(s:state 64 F) f args bd ls rt:code s=guest_table ->entry_call s f args bd ls rt ->
fcheck isW wreq spec inS stat f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->L<=w2n a) ->
okLo L(env0 spec f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & Lk & _)Fc Sp;unfold lookup_code in Lk;rewrite C in Lk.
unfold fcheck,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate Lk].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in Lk;[injection Lk as <- <- <-|discriminate Lk].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck).
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x c p I Lx;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lx;rewrite(Look j x sh Nj)in Lx.
destruct(mmap_nth_rev _ _ _ j _ Av Lx)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
Qed.
Lemma scall_low {F} H L env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->
okH H env s ->okLo L env s ->okIx ix s ->okG H stat s ->okGLo L stat s ->
forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd A Wf O Ol Oi Og Ogl j r x a I N E;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(_ & A).
rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(ptr2_low stat H L env ix s x r a Hd O Ol Oi Og Ogl P E).
Qed.
End BEntry.

Lemma misses_above(a dst:word 64) ws:w2n a+8<=w2n dst ->w2n dst+8*LENGTH ws<dimword 64 ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le Hi;cbn[misses_words];[exact I|].
cbn[LENGTH]in Hi;split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);
rewrite wadd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Lemma byte_above(a dst:word 64):w2n a+8<=w2n dst ->a<>byte_align dst.
Proof.
intros Le E;pose proof(byte_align_w2n dst)as Bw;rewrite<-E in Bw.
pose proof(N.div_mod(w2n dst)8 ltac:(lia))as Dm;pose proof(N.mod_lt(w2n dst)8 ltac:(lia))as Ml;lia.
Qed.

(* Whole-run band soundness over ProvCheck's checked activations. *)
Section BGlobal.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem act_sound_band b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->
exists se env ix,chk isW wreq spec inS stat se env ix q=true /\okH H env u /\okLo L env u /\okIx ix u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chk_sound_band isW wreq spec inS stat H L rb start C Hd HS _ _ _ se0 en0 [] q u Root Ro Rl(okIx_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start _ _ _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start _ _ _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGlall p s(reached_lreach rb start _ _ _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(callok_of isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
pose proof(act_reached isW rb start _ _ _ _ A)as Rp.
destruct(scall_site isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s Rp))as(Si & Bds).
pose proof(path_code _ _ C _ _ Rp)as Cs.
destruct(Qz1242.entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab & Ob & Sb).
pose proof(entry_low isW wreq spec inS stat L s f args bd ls rt Cs En(Fall f Si)
(scall_low isW wreq spec inS stat H L env ix f args s Hd Cok Wf Op Olp Oip(HGall p s Rp)(HGlall p s Rp)))as Olb.
refine(chk_sound_band isW wreq spec inS stat H L bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ _ [] q u Ab Ob Olb(okIx_nil _)Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGlall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
(* Checked raw stores land at or above L, so they miss every word below L. *)
Theorem act_store_misses_low b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,w2n a+8<=L ->misses_words a dst(flatten v).
Proof.
intros A K D V a La;destruct(act_sound_band _ _ _ _ A)as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(store_site isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V)as Up.
cbn[chk]in Ap;rewrite K in Ap;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate Ap].
pose proof(ptr2_low stat H L env ix s de(8*n)dst Hd Op Olp Oip(HGall _ _(act_reached isW rb start _ _ _ _ A))(HGlall _ _(act_reached isW rb start _ _ _ _ A))Ap D)as Lo.
apply misses_above;lia.
Qed.
Theorem act_byte_misses_low b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->
eval s de=Some(ValWord dst) ->forall a,w2n a+8<=L ->a<>byte_align dst.
Proof.
intros A D a La;destruct(act_sound_band _ _ _ _ A)as(se & env & ix & Ap & Op & Olp & Oip & Sp).
cbn[chk]in Ap.
pose proof(ptr2_low stat H L env ix s de 1 dst Hd Op Olp Oip(HGall _ _(act_reached isW rb start _ _ _ _ A))(HGlall _ _(act_reached isW rb start _ _ _ _ A))Ap D)as Lo.
apply byte_above;lia.
Qed.
End BGlobal.
End Qz1647.

Module Qz1648.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qz15f7 Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma resident_raise tab(heap hp:word 64) keys nodes ord cap stride key size:
resident_table_query tab heap keys nodes ord cap stride key size ->w2n heap<=w2n hp ->resident_table_query tab hp keys nodes ord cap stride key size.
Proof.
intros(A & K & D) Le;split;[intros x Q;destruct(A x Q)as(B & O);split;[lia|exact O]|split;[lia|exact D]].
Qed.
End Qz1648.

Module Qz1649.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qz15f7 Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* A freshly created empty 32-byte table (stride 32) is a reusable storage row. *)
Definition fresh_row(tab ks ns ord:word 64) half:=Build_table_instance tab 32 4(Build_table_arrays ks ns ord half).
Lemma empty_storage_row {F}(s:state 64 F) heap tab(R:word 64->N->Prop) owns:
sourceBase<=w2n tab ->empty_owned_table s heap tab 32 32 owns ->
(forall b n,R b n ->w2n b+n<=w2n tab) ->
exists ks ns ord half,reusable_storage_state s heap(fresh_row tab ks ns ord half)R /\
(forall c k,instance_segments(fresh_row tab ks ns ord half)c k ->w2n tab<=w2n c).
Proof.
intros Base(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _) Below.
exists ks,ns,ord,half.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
assert(Segs:forall c k,instance_segments(fresh_row tab ks ns ord half)c k ->w2n tab<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,fresh_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
split;[|exact Segs].
split;[reflexivity|split;[split|split]].
- split;[exact Base|split;[right;reflexivity|split;[unfold Qz9fd.table_stride;cbn;lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),(n2w 1),(fun _=>False),[];split;[exact Lay|split;[exact Head|split;[exact(fresh_empty_pool s tab ns(n2w 1)(2*half)32(fun _=>False)Head)|]]].
split;[reflexivity|split;[change(0<1<=2*half);lia|split;[intros i[]|left;split;[reflexivity|split;[exact Empty|intros i[]]]]]].
- left;exact Empty.
- intros b n c k Rb Seg;pose proof(Below b n Rb);pose proof(Segs c k Seg);left;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists ns,(n2w 1);split;[exact Ns|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v I;change(0<w2n i<1)in I;lia.
Qed.

(* Adding a fresh record whose table lies entirely above every existing row. *)
Lemma group_add_row {F}(s:state 64 F) heap stop rows R ad r:
group_state s heap rows R ->w2n heap<=w2n ad ->88<=w2n ad ->w2n ad+40<=w2n(table_address r) ->w2n ad+24<=w2n stop ->
memory s ad=Word(table_address r) ->memaddrs s ad ->reusable_storage_state s stop r R ->outside_regions R ad ->
(forall c k,instance_segments r c k ->w2n(table_address r)<=w2n c) ->
(forall b n,R b n ->w2n b+n<=w2n heap) ->w2n heap<=w2n stop ->
group_state s stop(fun rec q=>rows rec q \/(rec=ad /\q=r))R.
Proof.
intros(Rows & Pairs) Le Floor Gap Room Cell Dom St Out Segs Below HS.
assert(OldSeg:forall rec q c k,rows rec q ->instance_segments q c k ->w2n c+k<=w2n heap).
{ intros rec q c k H Seg;destruct(Rows rec q H)as(_ & _ & (_ & Row & _) & _);exact(proj2(proj2(row_segment_bounds s heap q c k Row Seg))). }
assert(OldRec:forall rec q,rows rec q ->w2n rec+24<=w2n heap)by(intros rec q H;destruct(Rows rec q H)as(_ & _ & _ & _ & _ & B);exact B).
split.
- intros rec q[H|(-> & ->)].
+ destruct(Rows rec q H)as(G & M & (B32 & Row & Ap & Ow) & O & B1 & B2).
split;[exact G|split;[exact M|split;[|split;[exact O|lia]]]].
split;[exact B32|split;[exact(raise_row_bound s heap stop q Row HS)|split;[exact Ap|exact Ow]]].
+ split;[exact Cell|split;[exact Dom|split;[exact St|split;[exact Out|lia]]]].
- intros rec q rec' q'[H|(-> & ->)][H'|(-> & ->)].
+ exact(Pairs rec q rec' q' H H').
+ split;[intros c k Seg;pose proof(OldSeg rec q c k H Seg);right;lia|split].
* intro E;exfalso;pose proof(Segs _ 88(or_introl(conj eq_refl eq_refl)));pose proof(OldSeg rec q(table_address q)88 H(or_introl(conj eq_refl eq_refl)));rewrite E in *;lia.
* intros _ b n c k Sb Sc;pose proof(Segs b n Sb);pose proof(OldSeg rec q c k H Sc);right;lia.
+ split;[intros c k Seg;pose proof(Segs c k Seg);pose proof(OldRec rec' q' H');left;lia|split].
* intro E;exfalso;pose proof(Segs _ 88(or_introl(conj eq_refl eq_refl)));pose proof(OldSeg rec' q'(table_address q')88 H'(or_introl(conj eq_refl eq_refl)));rewrite <-E in *;lia.
* intros _ b n c k Sb Sc;pose proof(Segs c k Sc);pose proof(OldSeg rec' q' b n H' Sb);left;lia.
+ split;[intros c k Seg;pose proof(Segs c k Seg);left;lia|split;[intros _;split;reflexivity|intros N;contradiction]].
Qed.
End Qz1649.

Module Qz164a.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Read-only protected regions X (tx tables walked by the builder scan, the bal_accounts
   table, ...): below the heap, apart from R, from every group table and every record, and
   unchanged since the snapshot s0. *)
Section Protected.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition x_separated(heap:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop):=
forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap /\(forall b' n',R b' n' ->segment_apart b n b' n') /\
forall rec r,rows rec r ->(forall c k,instance_segments r c k ->segment_apart b n c k) /\segment_apart b n rec 24.
Definition frozen(s:state 64 F):=forall b n a,X b n ->contained_word b n a ->memory s a=memory s0 a.
Definition xgroup_state(s:state 64 F) heap rows R:=group_state s heap rows R /\x_separated heap rows R /\frozen s.
Definition xgroup_inv(s:state 64 F) heap rows R out:=xgroup_state s heap rows R /\storage_regions_inv s heap R out.

Lemma xgroup_state_step(s t:state 64 F) heap stop rows(R R':word 64->N->Prop):
xgroup_state s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
xgroup_state t stop rows R'.
Proof.
intros(G & XS & Fz) Le Dom Be Keep Ext Mono.
split;[exact(group_state_step s t heap stop rows R R' G Le Dom Be Keep Ext Mono)|split].
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw).
split;[exact B1|split;[exact B2|split;[lia|split;[|exact Rw]]]].
intros b' n' R'b;destruct(Ext b' n' R'b)as[Rb|High];[exact(Ap b' n' Rb)|left;lia].
- intros b n a Xb Ca;destruct(XS b n Xb)as(_ & _ & B3 & Ap & _).
rewrite Keep;[exact(Fz b n a Xb Ca)| |unfold contained_word in Ca;lia].
intros b' n' Rb;pose proof(Ap b' n' Rb)as A;unfold segment_apart,contained_word,outside_bytes in *;lia.
Qed.

Lemma xgroup_table_step(s t:state 64 F) heap stop rows R rec0 r0 r1:
let a0:=table_arrays_at r0 in
xgroup_state s heap rows R ->rows rec0 r0 ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
table_outside_segment base bytes(table_address r0)(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qz9fd.table_stride r0) ->
contained_word base bytes x ->memory t x=memory s x) ->
reusable_storage_state t stop r1 R ->table_address r1=table_address r0 ->
(forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c) ->
xgroup_state t stop(replace_row rows rec0 r1)R.
Proof.
intros a0(G & XS & Fz) H0 Le Dom Be Frame St1 Addr Segs.
split;[exact(group_table_step s t heap stop rows R rec0 r0 r1 G H0 Le Dom Be Frame St1 Addr Segs)|split].
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw).
split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|]]]].
intros rec r[(_ & H)|(-> & ->)];[exact(Rw rec r H)|].
destruct(Rw rec0 r0 H0)as(S0 & Rc);split;[|exact Rc].
intros c k Seg;destruct(Segs c k Seg)as[S|High];[exact(S0 c k S)|left;lia].
- intros b n a Xb Ca;destruct(XS b n Xb)as(B1 & B2 & B3 & _ & Rw).
rewrite(Frame b n a B1 B2 B3);[exact(Fz b n a Xb Ca)| |exact Ca].
apply(proj1(apart_as_segments(fun b' n'=>b'=b /\n'=n)r0));[|split;reflexivity].
intros b' n' c k(-> & ->)Seg;exact(proj1(Rw rec0 r0 H0)c k Seg).
Qed.

Lemma xgroup_state_iff(s:state 64 F) heap rows rows' R:
(forall rec r,rows' rec r ->rows rec r) ->(forall rec r,rows rec r ->rows' rec r) ->xgroup_state s heap rows R ->xgroup_state s heap rows' R.
Proof.
intros A B(G & XS & Fz);split;[exact(group_state_iff s heap rows rows' R A B G)|split;[|exact Fz]].
intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[exact B3|split;[exact Ap|]]]].
intros rec r H;exact(Rw rec r(A _ _ H)).
Qed.
Lemma xreplace_same_row(s t:state 64 F) heap heap' rows R R' rec0 r0:
group_state s heap rows R ->rows rec0 r0 ->xgroup_state t heap'(replace_row rows rec0 r0)R' ->xgroup_state t heap' rows R'.
Proof.
intros G H0 G';apply(xgroup_state_iff t heap'(replace_row rows rec0 r0)rows R');[| |exact G'].
- intros rec r H;destruct(classical_dec(rec=rec0))as[->|Ne];[right;split;[reflexivity|exact(group_rows_functional s heap rows R rec0 r r0 G H H0)]|left;split;[exact Ne|exact H]].
- intros rec r H;unfold replace_row in H;destruct H as[(_ & H)|(-> & ->)];[exact H|exact H0].
Qed.
Lemma xinv_frame(s t:state 64 F) heap rows R out:
state_frame t=state_frame s ->xgroup_inv s heap rows R out ->xgroup_inv t heap rows R out.
Proof.
intros Fr((G & XS & Fz) & Reg).
destruct(ginv_frame s t heap rows R out Fr(conj G Reg))as(G' & Reg').
split;[split;[exact G'|split;[exact XS|]]|exact Reg'].
intros b n a Xb Ca;change(memory(state_frame t)a=memory s0 a);rewrite Fr;exact(Fz b n a Xb Ca).
Qed.
Lemma xinv_floor(s:state 64 F) heap rows R out:xgroup_inv s heap rows R out ->88<=w2n heap.
Proof. intros(_ & Below & _ & _ & _ & Ro & _);destruct(Below out 96 Ro);lia. Qed.
End Protected.

Section ProtectedSteps.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Lemma xreplace_row_self_inv(s:state 64 F) heap rows R out rec0 r0:
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->xgroup_inv X s0 s heap(replace_row rows rec0 r0)R out.
Proof.
intros((G & XS & Fz) & Reg) H0;split;[|exact Reg].
apply(xgroup_state_iff X s0 s heap rows _ R);[|intros rec r H;destruct(classical_dec(rec=rec0))as[->|Ne];[right;split;[reflexivity|exact(group_rows_functional s heap rows R rec0 r r0 G H H0)]|left;split;[exact Ne|exact H]]|exact(conj G(conj XS Fz))].
intros rec r H;unfold replace_row in H;destruct H as[(_ & H)|(-> & ->)];[exact H|exact H0].
Qed.

Lemma xgroup_frame_regions (s t:state 64 F) heap stop rows(R R':word 64->N->Prop):
xgroup_state X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,R b len ->R' b len) ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
(forall a,w2n a+8<=w2n heap ->outside_regions R a ->memory t a=memory s a) ->xgroup_state X s0 t stop rows R'.
Proof.
intros G Le Dom Be Incl Widen Same.
exact(xgroup_state_step X s0 s t heap stop rows R R' G Le Dom Be(fun a O B=>Same a B O)Widen(fun l H=>Incl l 24 H)).
Qed.

Lemma xgroup_frame_extend (s t:state 64 F) heap stop rows(R R':word 64->N->Prop):
xgroup_state X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,R b len ->R' b len) ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->xgroup_state X s0 t stop rows R'.
Proof.
intros G Le Dom Be Incl Widen Same.
exact(xgroup_frame_regions s t heap stop rows R R' G Le Dom Be Incl Widen(fun a B _=>Same a B)).
Qed.

Theorem xgroup_state_new_list (s t:state 64 F) rows heap R out rv:
xgroup_state X s0 s heap rows R ->regions_below R heap ->list_data_owned s out R ->
mapped s ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->88<=w2n heap ->
has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "cap")(n2w 2) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord heap /\heap_ptr_at t hp /\w2n heap<=w2n hp<=w2n heap_limit /\
xgroup_state X s0 t hp rows(new_list_regions R heap data) /\regions_below(new_list_regions R heap data)hp /\
list_data_owned t out(new_list_regions R heap data) /\new_list_regions R heap data heap 24 /\
w2n heap+24<=w2n data /\aligned 3 hp.
Proof.
intros State Below Data M Hp Limit Floor Esz Cap Run.
destruct(new_builder_list_layout s t heap 40 2(word_points_to(n2w 0)(memory s(n2w 0)))rv(proj1 M)Hp Limit Esz Cap
ltac:(lia) ltac:(lia) ltac:(change(80<18446744073709551616);lia)
ltac:(intros a Own;cbn[word_points_to cells]in Own;subst a;change(w2n(n2w 0:word 64))with 0;lia)Run)
as(data & hp & -> & Head & Ht & Room & Layout).
pose proof Layout as((N0 & N8 & N16) & _ & _ & _ & _ & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Same:forall a,w2n a+8<=w2n heap ->memory t a=memory s a)by(intros a B;exact(fresh_list_keeps_cell s t heap _ a M Hp Limit B Run)).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[reflexivity|split;[exact Ht|split;[lia|]]].
assert(Al:aligned 3 hp).
{ destruct(heap_list_vector_storage s t heap _ (proj1 M) Hp Limit Run)as(e & c & _ & _ & Ht' & _).
unfold heap_ptr_at in Ht,Ht';rewrite Ht in Ht';injection Ht' as ->;unfold heap_next;apply aligned_align. }
split;[|split;[|split;[|split;[right;left;split;reflexivity|split;[exact Head|exact Al]]]]].
- apply(xgroup_frame_extend s t heap hp rows R _ State ltac:(lia)Dom Endian).
+ intros b len H;left;exact H.
+ intros b len[H|[(-> & _)|(-> & _)]];[left;exact H|right;lia|right;lia].
+ exact Same.
- intros b len[H|[(-> & ->)|(-> & ->)]].
+ destruct(Below b len H)as(B1 & B2 & B3);lia.
+ lia.
+ lia.
- intros l data' used slots[Rl|[(-> & _)|(_ & Bad)]] Sl;[| |lia].
+ left;destruct(Below l 24 Rl)as(_ & _ & L3).
apply(Data l data' used slots Rl).
destruct Sl as(V & Rest);split;[|exact Rest].
apply(vector_words_below s t l data' used slots ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact V].
intros a B;apply Same;lia.
+ right;right.
destruct Sl as((V0 & _ & V16) & _ & _ & _ & _ & _ & (_ & Bd)).
rewrite N0 in V0;injection V0 as ->.
rewrite N16 in V16.
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in V16;cbn beta iota in V16.
rewrite !w2n_n2w in V16;change(dimword 64)with 18446744073709551616 in V16.
rewrite !N.mod_small in V16 by lia.
split;[reflexivity|lia].
Qed.

Theorem xgroup_state_upsert (s t:state 64 F) rows heap R out l data count cap idx rv:
xgroup_state X s0 s heap rows R ->regions_below R heap ->list_data_owned s out R ->regions_disjoint R ->
R l 24 ->separated_builder_list s out l data count cap 40 ->
mapped s ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base used slots ptr,heap_ptr_at t stop /\w2n heap<=w2n stop<=w2n heap_limit /\
rv=ValWord ptr /\w2n base<=w2n ptr /\w2n ptr+40<=w2n base+slots*40 /\
w2n l+24<=w2n base /\0<slots /\vector_words t l base used slots /\used<=slots /\w2n base+slots*40<=w2n stop /\
((base=data /\slots=cap /\stop=heap) \/(base=heap /\slots=cap*2 /\stop=heap_next heap(n2w(40*cap*2)))) /\
(forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w) /\
xgroup_state X s0 t stop rows(upsert_regions R heap base slots) /\regions_below(upsert_regions R heap base slots)stop /\
list_data_owned t out(upsert_regions R heap base slots) /\regions_disjoint(upsert_regions R heap base slots).
Proof.
intros State Below Data Disj Rl Sl M Hp Limit L W Id Run.
pose proof Sl as(V & Count & Cap & Wd & Before & SepL & (_ & DataLimit)).
pose proof(Data l data count cap Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & _ & L3).
destruct(Below data(cap*40)Rd)as(D1 & _ & D3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
set(frame:={|cells:=fun a=>w2n a+8<=w2n heap /\outside_bytes a data(cap*40) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w;
holds:=fun _=>True;holds_local:=fun _ _ _ H=>H|}).
assert(Layout:builder_list_layout s l data heap count cap 40 frame).
{ split;[exact V|split;[exact Count|split;[exact Cap|split;[lia|split;[exact DataLimit|]]]]].
intros a(A1 & A2 & A3);auto. }
destruct(upsert_storage_extent s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Before D3 Layout Run)
as(stop & base & used & slots & Ht & Stop & Lb & Bs & Cases & Used & Layout2).
destruct(builder_upsert_slot s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Layout Run)as(ptr0 & _ & _ & Keep).
destruct(builder_upsert_layout s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Before ltac:(lia) Layout Run)
as(ptr & base0 & used0 & slots0 & Rv & _ & Start & End & _ & _ & Layout0).
pose proof Layout2 as(V2 & UsedLe & Slots & _ & Span2 & _).
pose proof(Layout0 heap(N.le_refl _))as(V0 & _ & Slots0 & _ & Span0 & _).
assert(B1:w2n base0+slots0*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B2:slots<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(vector_words_unique t l base used slots base0 used0 slots0 V2 V0 B1 B2)as(-> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
set(R':=upsert_regions R heap base slots).
assert(Incl:forall b len,R b len ->R' b len)by(intros b len H;left;exact H).
assert(Frame:forall a,cells frame a ->memory t a=memory s a)by(intros a C;exact(proj2(Keep a C))).
assert(Heads:forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w).
{ intros l' Rl' Other off In;destruct(Below l' 24 Rl')as(M1 & _ & M3).
apply Frame;cbn[cells frame].
assert(Off:w2n(l'+n2w off)%w=w2n l'+off)by(apply header_cells_word;hcw In).
assert(O16:off<=16)by(cbn in In;lia).
split;[rewrite Off;lia|split].
- destruct(Disj l' 24 data(cap*40)Rl' Rd)as[(_ & Bad)|Ap];[lia|].
unfold outside_bytes,segment_apart in *;rewrite Off;lia.
- intros off2 In2 Eq.
destruct(Disj l' 24 l 24 Rl' Rl)as[(E & _)|Ap];[exact(Other E)|].
apply(f_equal w2n)in Eq;rewrite Off,header_cells_word in Eq by hcw In2.
unfold segment_apart in Ap;cbn in In,In2;lia. }
exists stop,base,used,slots,ptr;split;[exact Ht|split;[exact Stop|split;[exact Rv|split;[exact Start|split;[exact End|]]]]].
split;[exact Lb|split;[exact Slots|split;[exact V2|split;[exact UsedLe|split;[exact Bs|split;[|split;[exact Heads|]]]]]]].
{ destruct Cases as[(-> & -> & ->)|(-> & -> & ->)];[left;auto|right;split;[reflexivity|split;[reflexivity|f_equal;f_equal;lia]]]. }
split;[|split;[|split]].
- apply(xgroup_frame_regions s t heap stop rows R R' State ltac:(lia) Dom Endian Incl).
+ intros b len[H|(-> & _ & Hb)];[left;exact H|right;exact Hb].
+ intros a Ba Out;apply Frame;split;[exact Ba|split;[exact(Out _ _ Rd)|]].
intros off In Eq;subst a;pose proof(Out l 24 Rl)as O;unfold outside_bytes in O.
rewrite header_cells_word in O by hcw In;cbn in In;lia.
- intros b len[H|(-> & -> & Hb)];[destruct(Below b len H);lia|lia].
- intros l' data' used' slots'[Rl'|(-> & Bad & _)] Sl';[|lia].
destruct(classical_dec(l'=l))as[->|Other].
+ pose proof Sl' as(V' & _ & _ & _ & _ & _ & (_ & Fit')).
assert(B3:w2n data'+slots'*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(vector_words_unique t l base used slots data' used' slots' V2 V' B3 B2)as(-> & ->).
destruct Cases as[(-> & -> & _)|(-> & -> & _)];[left;exact Rd|right;split;[reflexivity|split;[reflexivity|lia]]].
+ left;destruct(Below l' 24 Rl')as(M1 & _ & M3).
apply(Data l' data' used' slots' Rl').
destruct Sl' as(V' & Rest);split;[|exact Rest].
assert(B4:w2n l'+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
apply(vector_words_kept s t l' data' used' slots' B4);[|exact V'].
exact(Heads l' Rl' Other).
- intros b len b' len'[H|(-> & -> & Hb)][H'|(-> & -> & Hb')].
+ exact(Disj b len b' len' H H').
+ right;left;destruct(Below b len H);lia.
+ right;right;destruct(Below b' len' H');lia.
+ left;split;reflexivity.
Qed.

Theorem xgroup_inv_new_list (s t:state 64 F) rows heap R out rv:
xgroup_inv X s0 s heap rows R out ->mapped s ->88<=w2n heap ->
has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "cap")(n2w 2) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord heap /\w2n heap<=w2n hp /\xgroup_inv X s0 t hp rows(new_list_regions R heap data)out /\
new_list_regions R heap data heap 24 /\(forall b len,R b len ->new_list_regions R heap data b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) M Floor Esz Cap Run.
destruct(xgroup_state_new_list s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)
as(data & hp & -> & Ht & Bnd & State' & Below' & Data' & Rh & Head & Al').
destruct(builder_list_birth s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia) ltac:(lia)
ltac:(change(80<18446744073709551616);lia)Run)as(data2 & stop2 & _ & _ & _ & _ & New).
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(new_list_disjoint R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> & _)|(_ & Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(fresh_list_keeps_cell s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite header_cells_word by hcw In;cbn in In;lia|exact Run].
Qed.

Theorem xgroup_inv_upsert (s t:state 64 F) rows heap R out l idx rv:
xgroup_inv X s0 s heap rows R out ->R l 24 ->mapped s ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base slots ptr,rv=ValWord ptr /\w2n heap<=w2n stop /\
xgroup_inv X s0 t stop rows(upsert_regions R heap base slots)out /\upsert_regions R heap base slots base(slots*40) /\
w2n base<=w2n ptr /\w2n ptr+40<=w2n base+slots*40 /\0<slots /\(forall b len,R b len ->upsert_regions R heap base slots b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) Rl M L W Id Run.
destruct(Formed l Rl)as(data & count & cap & Sl).
pose proof Sl as(_ & _ & _ & _ & _ & SepL & SepD).
destruct(xgroup_state_upsert s t rows heap R out l data count cap idx rv State Below Data Disj Rl Sl M Hp Limit L W Id Run)
as(stop & base & used & slots & ptr & Ht & Stop & Rv & Start & End & Lb & Slots & V2 & UsedLe & Bs & Cases & Heads & State' & Below' & Data' & Disj').
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(SlT:separated_builder_list t out l base used slots 40).
{ split;[exact V2|split;[exact UsedLe|split;[exact Slots|split;[lia|split;[exact Lb|split;[exact SepL|]]]]]].
destruct Cases as[(-> & -> & _)|(-> & -> & _)];[exact SepD|split;[right;lia|lia]]. }
assert(Rl':upsert_regions R heap base slots l 24)by(left;exact Rl).
exists stop,base,slots,ptr;split;[exact Rv|split;[lia|split]].
- split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact Disj'|split;[|split;[left;exact Ro|split;[exact Ht|split;[|lia]]]]]]]].
+ intros l'[Rl''|(-> & Bad & _)];[|lia].
destruct(classical_dec(l'=l))as[->|Other];[exists base,used,slots;exact SlT|].
destruct(Formed l' Rl'')as(d & u & c & Sl');exists d,u,c.
destruct(Below l' 24 Rl'')as(_ & _ & L3).
apply(sep_list_kept s t out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
exact(Heads l' Rl'' Other).
+ destruct Cases as[(_ & _ & ->)|(_ & _ & ->)];[exact Al|unfold heap_next;apply aligned_align].
- split;[exact(Data' l base used slots Rl' SlT)|split;[exact Start|split;[exact End|split;[exact Slots|intros b len H;left;exact H]]]].
Qed.




Theorem xgroup_inv_delete (s t:state 64 F) heap rows R out rec0 r0 ret:
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->code s=guest_table ->has_word s(strlit "t")(table_address r0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->xgroup_inv X s0 t heap rows R out.
Proof.
intros(G & Reg) H0 C T Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Owned.
destruct(valued_delete s t heap r0 ret _ Row Owned C T Run)as(Row' & Owned').
pose proof(runtime_delete_writes s t r0 heap ret(proj1 Row)C T Run)as W.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Frame:forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
table_outside_segment base bytes(table_address r0)(array_keys(table_arrays_at r0))(array_nodes(table_arrays_at r0))(array_order(table_arrays_at r0))
(array_capacity(table_arrays_at r0))(Qz9fd.table_stride r0) ->contained_word base bytes x ->memory t x=memory s x).
{ intros base bytes x _ _ _ Out Cx;apply W;intros(c & k & Seg & Ck).
assert(Ap:apart_from(fun b n=>b=base /\n=bytes)r0)by(apply apart_as_segments;intros b n(-> & ->);exact Out).
exact(segment_cells_apart base bytes c k x x(Ap base bytes c k(conj eq_refl eq_refl)Seg)Cx Ck eq_refl). }
assert(St1:reusable_storage_state t heap r0 R)by(split;[exact B32|split;[exact Row'|split;[exact Apart|rewrite <-B32;exact Owned']]]).
pose proof(xgroup_table_step X s0 s t heap heap rows R rec0 r0 r0 G H0(N.le_refl _)Dom Be Frame St1 eq_refl(fun c k S=>or_introl S))as G'.
assert(Keep:forall b len a,R b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Rb Ca;apply W;intros(c & k & Seg & Ck);exact(segment_cells_apart b len c k a a(Apart b len c k Rb Seg)Ca Ck eq_refl). }
assert(Ht:heap_ptr_at t heap).
{ unfold heap_ptr_at;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)C Run);exact Hp. }
split;[exact(xreplace_same_row X s0 s t heap heap rows R R rec0 r0(proj1 G)H0 G')|exact(regions_kept s t heap heap R out Reg Ht Al ltac:(lia) Keep)].
Qed.

Theorem xgroup_inv_list_remove (s t:state 64 F) heap rows R out l ret:
xgroup_inv X s0 s heap rows R out ->R l 24 ->code s=guest_table ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 40) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
xgroup_inv X s0 t heap rows R out.
Proof.
intros(State & (Below & Data & Disj & Formed & Ro & Hp & Al & Limit)) Rl C L W Run.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as((L0 & L8 & L16) & UsedLe & Slots & _ & Before & SepL & (_ & DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & _ & L3).
destruct(Below data(slots*40)Rd)as(D1 & _ & D3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Fit:w2n data+used*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
pose proof(builder_remove_list_frame s t l data used 40 ret C L W L0 L8 ltac:(lia) ltac:(change(72<18446744073709551616);lia) Fit Run)as Frame.
set(none:={|cells:=fun _:word 64=>False;holds:=fun _=>True;holds_local:=fun _ _ _ H=>H|}).
assert(Layout:builder_list_layout s l data heap used slots 40 none).
{ split;[exact(conj L0(conj L8 L16))|split;[exact UsedLe|split;[exact Slots|split;[lia|split;[exact DLim|intros a[]]]]]]. }
destruct(removed_builder_layout s t l data heap used slots 40 none ret C L W Before Layout Run)as(used' & Used' & (V' & Le' & _)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
pose proof(run_keeps_key(strlit "heap_ptr")remove_callee(proj1 remove_keeps_heap)(function_body guestFn_bal_list_remove_idx,s)C
(proj2 remove_keeps_heap)_ _ Run)as Glob.
assert(Keep:forall a,a<>(l+n2w 8)%w ->outside_bytes a data(slots*40) ->memory t a=memory s a).
{ intros a N O;apply Frame;[exact N|unfold outside_bytes in O;nia]. }
assert(Heads:forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w).
{ intros l' Rl' Other off In;destruct(Below l' 24 Rl')as(_ & _ & M3).
assert(Off:w2n(l'+n2w off)%w=w2n l'+off)by(apply header_cells_word;hcw In).
apply Keep.
- intros Eq;apply(f_equal w2n)in Eq;rewrite Off,header_cells_word in Eq by(cbn;auto;lia).
destruct(Disj l' 24 l 24 Rl' Rl)as[(E & _)|Ap];[exact(Other E)|unfold segment_apart in Ap;cbn in In;lia].
- destruct(Disj l' 24 data(slots*40)Rl' Rd)as[(_ & Bad)|Ap];[lia|unfold outside_bytes,segment_apart in *;rewrite Off;cbn in In;lia]. }
assert(SlT:separated_builder_list t out l data used' slots 40).
{ split;[exact V'|split;[exact Le'|split;[exact Slots|split;[lia|split;[exact Before|split;[exact SepL|exact(conj(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Sl)))))))DLim)]]]]]]. }
split.
- apply(xgroup_state_step X s0 s t heap heap rows R R State(N.le_refl _)Dom Endian);[|intros b len H;left;exact H|intros l0 H;exact H].
intros a Out _;apply Keep;[|exact(Out _ _ Rd)].
intros ->;pose proof(Out l 24 Rl)as O;unfold outside_bytes in O.
rewrite header_cells_word in O by(cbn;auto;lia);lia.
- split;[exact Below|split;[|split;[exact Disj|split;[|split;[exact Ro|split;[unfold heap_ptr_at;rewrite Glob;exact Hp|split;[exact Al|exact Limit]]]]]]].
+ intros l' d u c Rl' Sl'.
destruct(classical_dec(l'=l))as[->|Other].
* pose proof Sl' as(V2 & _ & _ & _ & _ & _ & (_ & Fit2)).
assert(B1:w2n d+c*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B2:slots<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(vector_words_unique t l data used' slots d u c V' V2 B1 B2)as(-> & ->);exact Rd.
* apply(Data l' d u c Rl').
destruct(Below l' 24 Rl')as(_ & _ & M3).
apply(sep_list_kept t s out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
intros off In;symmetry;exact(Heads l' Rl' Other off In).
+ intros l' Rl'.
destruct(classical_dec(l'=l))as[->|Other];[exists data,used',slots;exact SlT|].
destruct(Formed l' Rl')as(d & u & c & Sl');exists d,u,c.
destruct(Below l' 24 Rl')as(_ & _ & M3).
apply(sep_list_kept s t out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
exact(Heads l' Rl' Other).
Qed.

Theorem xgroup_remove_lookup_step (s z:state 64 F) rows rec0 r heap R out key idx ret:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(remove_lookup,s)=(Some(panSem.Return ret),z) ->xgroup_inv X s0 z heap rows R out.
Proof.
intros tab Inv H0 M T K I Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by(apply(xinv_frame X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
apply(xinv_frame X s0 u);[reflexivity|].
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:state_frame u1=state_frame s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(return_frame _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
apply(xinv_frame X s0 s1);[exact Fu|exact I1]. }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returning_sequence remove_call _ _ _ _ eq_refl Tail)as(u2 & Cl & Rest).
destruct(call_none _ _ _ _ Cl)as(b2 & ls2 & rt2 & v2 & z2 & Entry & Body & ->).
pose proof Entry as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2;
[injection Look2 as <- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in * end.
assert(Ie2:xgroup_inv X s0 en2 heap rows R out)by(apply(xinv_frame X s0 s1);[reflexivity|exact I1]).
pose proof(xgroup_inv_list_remove en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
destruct(evaluate_invariants _ _ _ _ Body)as(_ & _ & _ & _ & _ & _ & C2 & _).
set(w2:=set_locals(locals s1)z2)in *.
assert(Iw:xgroup_inv X s0 w2 heap rows R out)by(apply(xinv_frame X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=guest_table)by(change(code z2=guest_table);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
clearbody w2.
destruct(returning_sequence remove_drop _ _ _ _ eq_refl Rest)as(u3 & Dr & Rt).
rewrite(return_state _ _ _ _ Rt);apply(xinv_frame X s0 u3);[reflexivity|].
unfold remove_drop in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3 & ls3 & rt3 & v3 & z3 & Entry3 & Body3 & ->).
pose proof Entry3 as(vs3 & Args3 & Look3 & _).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as <-.
destruct del_decl as(ps & Dd & ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in * end.
assert(Ie3:xgroup_inv X s0 en3 heap rows R out)by(apply(xinv_frame X s0 w2);[reflexivity|exact Iw]).
apply(xinv_frame X s0 z3);[reflexivity|].
exact(xgroup_inv_delete en3 z3 heap rows R out rec0 r v3 Ie3 H0 Cw eq_refl Body3).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as <-;exact Iw.
Qed.

Theorem xgroup_remove_storage_write (s z:state 64 F) rows heap R out acc addr key idx ret:
xgroup_inv X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->
outer_values s acc(fun rec=>exists r,rows rec r) ->
has_word s(strlit "addr")addr ->has_word s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(function_body guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->xgroup_inv X s0 z heap rows R out.
Proof.
intros Inv M Acc Outer A K I Run.
rewrite remove_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")addr)by reflexivity.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by(apply(xinv_frame X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
apply(xinv_frame X s0 u);[reflexivity|].
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:state_frame u1=state_frame s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(return_frame _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
apply(xinv_frame X s0 s1);[exact Fu|exact I1]. }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
apply(xinv_frame X s0 last);[reflexivity|].
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(outer_hit_owned en z1 acc addr rec _ Cen Te Ke Outer Get)as(r & Hr).
pose proof I1 as(((Rows & _) & _) & _);destruct(Rows rec r Hr)as(Gr & Mr & _).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s2:=set_var(strlit "t")(ValWord(table_address r))s1)in *.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s1);[reflexivity|exact I1]).
assert(T2:has_word s2(strlit "t")(table_address r))by(unfold has_word,s2;apply local_at_set).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word,s2;rewrite local_after_set,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite local_after_set,Os1 by discriminate;exact I).
exact(xgroup_remove_lookup_step s2 _ rows rec r heap R out key idx ret I2 Hr M1 T2 K2 I2' Rest).
Qed.

Theorem xgroup_inv_insert_resident (s t:state 64 F) heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->
resident_table_query(table_address r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qz9fd.table_stride r0)key 32 ->
mapped s ->has_word s(strlit "t")(table_address r0) ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r1,w2n heap<=w2n stop /\table_address r1=table_address r0 /\xgroup_inv X s0 t stop(replace_row rows rec0 r1)R out.
Proof.
intros a0(G & Reg) H0 Rel M T K V Rv Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Rel,Owned.
destruct(valued_set_resident_key s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' & Out).
pose proof(reusable_set_segment s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->contained_word b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1 & B2 & B3).
exact(Frame b len x B1 B2 B3(proj1(apart_as_segments R r0)Apart b len Rb)Cx). }
destruct(setter_keeps_frontier(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & H & Grows & Fits).
destruct(setter_keeps_heap_alignment s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h & P & Ah).
rewrite H in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Reg':storage_regions_inv t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia) Keep).
destruct Rows' as[Same|(nodes & order & stop' & H' & _ & Grown)].
- exists stop,r0;split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(raise_row_bound t heap stop r0 Same Grows)|split;[exact Apart|rewrite <-B32;exact Out]]].
- unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
set(r1:=Qze20.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,Qze20.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order table_address]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,r1,Qze20.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
Qed.




Theorem xgroup_write_miss_resident (s u:state 64 F) rows rec0 r heap R out key:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qz9fd.table_stride r)key 32 ->
evaluate(write_miss,s)=(None,u) ->
exists stop R1 r1,w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\table_address r1=tab /\xgroup_inv X s0 u stop(replace_row rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold write_miss in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _ (strlit "lst_new") _,s))as[[res0|] w]eqn:First in Run;[discriminate Run|].
destruct(assignment_call _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:xgroup_inv X s0 en1 heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(xgroup_inv_new_list en1 u4 rows heap R out val Ie Me(xinv_floor X s0 _ _ _ _ _ Inv) eq_refl eq_refl Body)
as(data & hp & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:xgroup_inv X s0 w hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite local_after_set by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite local_after_set by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply local_at_set).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite local_after_set by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=guest_table);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:xgroup_inv X s0 en2 hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 w);[reflexivity|exact Iw]).
destruct(xgroup_inv_insert_resident en2 z hp rows(new_list_regions R heap data)out rec0 r key heap v Ie2 H0(resident_raise _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Grow2 & Addr & Inv2).
exists stop,(new_list_regions R heap data),r1;split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(xinv_frame X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.



End ProtectedSteps.
End Qz164a.

Module Qz164b.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The writable bal_accounts table (20-byte keys, stride 24): empty, or owned with every
   segment outside the protected regions owns, its values satisfying vals. *)
Definition accounts_state {F}(s:state 64 F) heap acc(owns:word 64->N->Prop)(vals:word 64->Prop):=
empty_owned_table s heap acc 20 24 owns \/
(owned_heap_table s heap acc 20 24(separated_segments owns acc 24) /\owned_terminal_table s acc(n2w 20*n2w 8)%w vals).

Theorem accounts_state_frame_extend {F}(s t:state 64 F) heap stop acc(owns owns':word 64->N->Prop)(vals vals':word 64->Prop):
accounts_state s heap acc owns vals ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,owns' b len ->owns b len \/w2n heap<=w2n b) ->(forall v,vals v ->vals' v) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->accounts_state t stop acc owns' vals'.
Proof.
intros[Empty|(Pop & Rows)] Grows Dom Endian Widen Incl Same.
- left;apply(empty_owned_frame s t heap stop acc 20 24 owns');try assumption.
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(widen_segments s _ _ _ _ _ _ _ _ heap owns owns' Layout End Sep Widen)]]]].
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(W:table_key_width 20)by(left;left;reflexivity).
assert(Ready2:ready_routed_table t acc ks ns ord 20 24(2*half)pos next).
{ apply(frame_routed_table s t acc ks ns ord 20 24 3(2*half)pos next Ready ltac:(lia) Ak eq_refl W Dom Endian).
intros b len a Seg[_ In];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);apply Same;lia. }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(widen_segments s _ _ _ _ _ _ _ _ heap owns owns' Layout End Sep Widen)|split;[exact Ready2|]];
repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s acc ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Incl.
assert(C:forall k,k<32 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;apply Same;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
rewrite(bounded_node_field ns i(n2w k)(2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val|-*;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

(* htab_set(bal_accounts, addr, ad) with the 20-byte key inside protected regions. *)
Theorem accounts_publish {F}(s t:state 64 F) heap acc owns vals key ad ret:
accounts_state s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n acc ->
mapped s ->has_word s(strlit "t")acc ->has_word s(strlit "key")key ->has_word s(strlit "value")ad ->vals ad ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\accounts_state t stop acc owns vals /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros State Bounds Query Fit Hp Al Limit Base M T K V Own Run.
assert(W:table_key_width 20)by(left;left;reflexivity).
assert(Rows:owned_terminal_table t acc(n2w 20*n2w 8)%w vals).
{ refine(publish_terminal_pointer s t acc heap 20 24 owns key ad ret vals _ Hp Limit Base M T K V W Own Run).
destruct State as[E|(O & R)];[left;exact E|right;exact(conj O R)]. }
destruct State as[Empty|(Owned & _)].
- destruct(first_owned_table_insert s t acc heap 20 24 owns key ad ret Empty Bounds Hp Limit M T K V Run)as(Ht & Ot & Keep).
exists heap;split;[exact Ht|split;[exact Al|split;[lia|split;[right;exact(conj Ot Rows)|exact Keep]]]].
- destruct(insert_around_segments s t acc heap key ad ret 20 24 3 owns Owned Bounds Query Fit Hp Al Limit Base W eq_refl M T K V Run)
as((stop & Ht & At & Bound & Ot) & Keep).
exists stop;split;[exact Ht|split;[exact At|split;[exact Bound|split;[right;exact(conj Ot Rows)|exact Keep]]]].
Qed.
End Qz164b.

Module Qz164c.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition heap_aligned {F}(s:state 64 F):=forall hp,heap_ptr_at s hp ->aligned 3 hp.
Lemma list_call_aligned {F}(s mid:state 64 F) width cap l:
code s=guest_table ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->
evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap),s)=(None,mid) ->heap_aligned mid.
Proof.
intros C Hp Limit Make.
destruct(returning_local_call s mid(Some(strlit "l"))_ _ Make)as(b & ls & sh & rv & z & (vs & A & Look & Tick) & Run & Same & Loc).
cbn [builder_list_args extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(heap_list_vector_storage entry z l rv C Hp Limit Run)as(esz & cp & _ & _ & HZ & _).
intros hp H;unfold heap_ptr_at in H,HZ.
assert(G:globals mid=globals z)by exact(f_equal(@globals 64 F)Same).
rewrite G,HZ in H;injection H as <-;apply aligned_align.
Qed.
End Qz164c.

Module Qz164d.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz15f5 Qz141e Qz6af.

Import Parameters SourceSemantics.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma update_other {A}(m:fmap mlstring A) k x v:k<>x ->FLOOKUP(m |+ (x,v))k=FLOOKUP m k.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.

Lemma table_stage_frame_tail_addr {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(bound_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u fin stop,reached(bound_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H Low High Al A Small Old Run;pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_table_then off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:Qz7e.entry_call s(strlit "htab_new")builder_table_args b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_table_call s z tab b ls rt val M H Low High Al Entry Get)as(-> & stop & New & Prior).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:has_word writer(strlit "t")tab)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[exact(stored_builder_table_stage s writer u off ad tab stop (mapped_preserved _ _ _ _ Get M) Aw T Small Old New Prior Put)|split;[exact Tail|split;[exact EndMem|rewrite(proj1(store_keeps_bindings _ _ _ _ Put));unfold writer;rewrite local_after_set by discriminate;reflexivity]]]].
Qed.

Lemma assigned_table_stage_tail_addr {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(assigned_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u stop,reached(assigned_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),t) /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H Low High Al A Small Old Run.
destruct(returning_sequence (local_table_constructor 32 4)_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(record_constructor_call s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity) Call)as(T & (stop & New) & Prior).
destruct(returning_local_call s mid (Some(strlit "t")) _ _ Call)as(b & ls & sh & v & fin & Entry & E & Frame & Loc).
assert(Am:has_word mid(strlit "ad")ad)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(stored_builder_table_stage s mid u off ad tab stop (mapped_preserved _ _ _ _ Call M) Am T Small Old New Prior Put)|split;[exact Tail|rewrite(proj1(store_keeps_bindings _ _ _ _ Put)),Loc;cbn[restored_bindings];apply update_other;discriminate]]].
Qed.

Lemma fields_frame_tail_addr {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(bound_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u fin data stop,reached(bound_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_field_then width cap off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:Qz7e.entry_call s(strlit "lst_new")(builder_list_args width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_list_call s z width cap b ls rt l val M H High W K Fit Entry Get)as(data & stop & -> & End & Below & Span & Older & New).
destruct(returning_sequence (builder_field_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:has_word writer(strlit "l")l)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & G).
assert(Hp:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite G;exact End).
assert(Au:has_word u(strlit "ad")ad)by(unfold has_word;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|split;[exact EndMem|rewrite(proj1(store_keeps_bindings _ _ _ _ Put));unfold writer;rewrite local_after_set by discriminate;reflexivity]]]].
split;[exact(mapped_preserved _ writer _ _ Put (mapped_preserved _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(stored_word writer u _ (Var Local(strlit "l")) _ l (increment_eval writer _ _ (n2w off) Aw) L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(publish_builder_list writer u out ad off l data 0 cap width Aw L Small Old (New out Order) Put).
Qed.

Lemma assigned_field_tail_ready {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(assigned_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u data stop,reached(assigned_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),t) /\heap_aligned u /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H High A Old Small W K Fit Run.
destruct(returning_sequence (Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap)) _ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_field_store off) p _ _ _ eq_refl Rest)as(u & Put & Tail).
pose proof(list_call_aligned s mid width cap l(proj1 M)H High Call)as HA.
pose proof(proj2(store_keeps_bindings _ _ _ _ Put))as GPut.
destruct(assigned_builder_field s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data & stop & Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(mapped_preserved _ mid _ _ Put (mapped_preserved _ s _ _ Call M))|exact Post]|split;[exact Tail|split;[intros hp Hh;apply HA;unfold heap_ptr_at in *;rewrite <-GPut;exact Hh|destruct(returning_local_call s mid(Some(strlit "l"))_ _ Call)as(b0 & ls0 & sh0 & rv0 & z0 & _ & _ & _ & LocM);rewrite(proj1(store_keeps_bindings _ _ _ _ Put)),LocM;cbn[restored_bindings];apply update_other;discriminate]]]].
Qed.

Theorem ensure_list_frame_publication_ready {F}(s t:state 64 F)ad l ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
evaluate(ensure_new_lists,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) nonce code balance_data nonce_data code_data stop,heap_aligned caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\
reached ensure_new_lists s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\
w2n l+24<=w2n balance_data /\w2n balance_data+160<=w2n nonce /\
w2n nonce+24<=w2n nonce_data /\w2n nonce_data+64<=w2n code /\
w2n code+24<=w2n code_data /\w2n code_data+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
installed_builder_list caller out ad 16 l balance_data 4 40 /\
installed_builder_list caller out ad 24 nonce nonce_data 4 16 /\installed_builder_list caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(fields_frame_tail_addr s t 40 4 16 _ l ad ret M H High A Old ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Run)as(u & fin & bd & nonce & P1 & First & Rest & Mem & KA1).
pose proof First as(Mu & Hu & Au & Hd1 & Span1 & _);change(w2n bd+160<=w2n nonce<=w2n heap_limit)in Span1.
destruct(assigned_field_tail_ready u fin 16 4 24 _ nonce ad ret Mu Hu (proj2 Span1) Au ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Rest)as(v & nd & code & P2 & Second & More & _ & KA2).
pose proof Second as(Mv & Hv & Av & Hd2 & Span2 & _);change(w2n nd+64<=w2n code<=w2n heap_limit)in Span2.
destruct(assigned_field_tail_ready v fin 24 2 32 ensure_publish code ad ret Mv Hv (proj2 Span2) Av ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) More)as(caller & cd & stop & P3 & Third & Last & HA & KA3).
pose proof Third as(Mc & Hc & Ac & Hd3 & Span3 & _);change(w2n cd+48<=w2n stop<=w2n heap_limit)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_ & _ & _ & _ & _ & F1 & _);destruct Second as(_ & _ & _ & _ & _ & F2 & _);destruct Third as(_ & _ & _ & _ & _ & F3 & _).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_ & _ & _ & _ & _ & _ & B);pose proof Second as(_ & _ & _ & _ & _ & _ & Nn);pose proof Third as(_ & _ & _ & _ & _ & _ & C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:installed_builder_list v out ad 16 l bd 4 40)by(eapply keep_previous_builder_field;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.

Theorem ensure_account_publish_frame_ready {F}(s t:state 64 F)ad tab1 ret:
mapped s ->heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(ensure_fields,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) tab2 l1 l2 l3 d1 d2 d3 stop,heap_aligned caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached ensure_fields s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->fresh_builder_account caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(table_stage_frame_tail_addr s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia) Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem & KA1).
destruct(assigned_table_stage_tail_addr u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1) Au AdU ltac:(lia) ltac:(lia) Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2 & KA2).
destruct(ensure_list_frame_publication_ready v fin1 ad l1 ret Mv Hv (proj2 Space2) AdV ltac:(lia) Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & HA & KA3 & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:stored_record_table v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(carry_empty_builder_table u v ad tab1 tab2 l1 0 [8] Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->stored_record_table v ad tab l1(Build_record_table off 32 32 4) ->
stored_record_table caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(carry_empty_builder_table v caller ad tab l1 stop off [16;24;32] Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite frame_slot_offset in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i [<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qz164d.

Module Qz164e.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition prot_regions(rows:word 64->table_instance->Prop)(R X:word 64->N->Prop):word 64->N->Prop:=
fun b n=>R b n \/X b n \/exists rec r,rows rec r /\(instance_segments r b n \/(b=rec /\n=24)).
Definition acc_vals(rows:word 64->table_instance->Prop)(v:word 64):=exists r,rows v r.
Definition accounts_inv {F}(s:state 64 F) heap acc rows R X:=
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc /\accounts_state s heap acc(prot_regions rows R X)(acc_vals rows).

Lemma xgroup_add_row {F} X(s0 s:state 64 F) heap stop rows R ad r:
xgroup_state X s0 s heap rows R ->w2n heap<=w2n ad ->88<=w2n ad ->w2n ad+40<=w2n(table_address r) ->w2n ad+24<=w2n stop ->
memory s ad=Word(table_address r) ->memaddrs s ad ->reusable_storage_state s stop r R ->outside_regions R ad ->
(forall c k,instance_segments r c k ->w2n(table_address r)<=w2n c) ->
(forall b n,R b n ->w2n b+n<=w2n heap) ->w2n heap<=w2n stop ->
xgroup_state X s0 s stop(fun rec q=>rows rec q \/(rec=ad /\q=r))R.
Proof.
intros(G & XS & Fz) Le Floor Gap Room Cell Dom St Out Segs Below HS.
split;[exact(group_add_row s heap stop rows R ad r G Le Floor Gap Room Cell Dom St Out Segs Below HS)|split;[|exact Fz]].
intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|]]]].
intros rec q[H|(-> & ->)];[exact(Rw rec q H)|].
split;[intros c k Seg;pose proof(Segs c k Seg);left;lia|left;lia].
Qed.

(* A step that keeps every protected region (R, X, group segments, records) and memory domain. *)
Lemma xgroup_prot_frame {F} X(s0 s t:state 64 F) heap stop rows R:
xgroup_state X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,prot_regions rows R X b n ->contained_word b n a ->memory t a=memory s a) ->
xgroup_state X s0 t stop rows R.
Proof.
intros((Rows & Pairs) & XS & Fz) Le Dom Be Same.
split;[split;[|exact Pairs]|split].
- intros rec r H;destruct(Rows rec r H)as(G & Ma & (B32 & Row & Ap & Ow) & Out & B1 & B2).
assert(Seg:forall c k a,instance_segments r c k ->contained_word c k a ->memory t a=memory s a)
by(intros c k a S Ca;apply(Same c k a);[right;right;exists rec,r;split;[exact H|left;exact S]|exact Ca]).
split;[rewrite(Same rec 24 rec);[exact G|right;right;exists rec,r;split;[exact H|right;split;reflexivity]|unfold contained_word;lia]|].
split;[rewrite Dom;exact Ma|split;[|split;[exact Out|lia]]].
split;[exact B32|split;[exact(raise_row_bound t heap stop r(truncate_row_segments s t heap r Row Dom Be Seg)Le)|split;[exact Ap|]]].
exact(owned_terminal_segments s t heap r _ _ Row Dom Seg Ow).
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|exact Rw]]]].
- intros b n a Xb Ca;rewrite(Same b n a);[exact(Fz b n a Xb Ca)|right;left;exact Xb|exact Ca].
Qed.

Lemma prot_bounds {F} X(s0 s:state 64 F) heap rows R out:
xgroup_inv X s0 s heap rows R out ->forall b n,prot_regions rows R X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap.
Proof.
intros(((Rows & _) & XS & _) & (Below & _)) b n[Rb|[Xb|(rec & r & H & [Seg|(-> & ->)])]].
- exact(Below b n Rb).
- destruct(XS b n Xb)as(B1 & B2 & B3 & _);lia.
- destruct(Rows rec r H)as(_ & _ & (_ & Row & _) & _);exact(row_segment_bounds s heap r b n Row Seg).
- destruct(Rows rec r H)as(_ & _ & _ & _ & B1 & B2);lia.
Qed.

Lemma accounts_below {F}(s:state 64 F) heap acc owns vals:accounts_state s heap acc owns vals ->w2n acc+88<=w2n heap.
Proof.
intros[(ks & ns & ord & half & Lay & _ & _ & _ & _ & _ & _ & End & _)|((ks & ns & ord & half & pos & next & _ & ((Lay & _) & _) & _ & _ & _ & _ & _ & _ & End) & _)];
pose proof Lay as((TR & NR & OR) & _);lia.
Qed.
Lemma return_var {F}(st t:state 64 F) x v:evaluate(panLang.Return(Var Local x),st)=(Some(panSem.Return v),t) ->FLOOKUP(locals st)x=Some v.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(locals st)x)as[w|];[destruct(_<=?_)|];intro E;injection E as E _;congruence.
Qed.
Example setter_keeps_accounts:keeps_key(strlit "bal_accounts")after_builder_name(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

(* The allocating branch of bal_ensure_account on the group with a writable accounts table. *)
Theorem xgroup_ensure_allocate {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\acc_vals rows' ptr /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv(Acc & Base & AS) M K Q Fit Run.
pose proof Inv as(G & Reg);pose proof Reg as(Below & Data & Disj & Formed & Ro & Hp & Al & Limit).
pose proof(accounts_below s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1 & _ & O3).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & CallA & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_ => destruct(heap_alloc_return en z (n2w 40) val (proj1 M) eq_refl CallA)as(p & Ptr & Grow & Lim2 & -> & Mem & Gz) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold heap_ptr_at in Hp';rewrite Hp' in Ptr;injection Ptr as <-.
set(tab1:=heap_next heap(n2w 40)) in *.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ CallA M).
assert(He:heap_ptr_at entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite local_after_set by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ & _ & BeZ & _).
destruct(ensure_account_publish_frame_ready entry u heap tab1 _ Me He ltac:(unfold sourceBase in *;lia) Lim2 ltac:(apply aligned_align)(bind_same _ _ _) Grow Tail)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & HA & KA & At & Pub & FrU & Mc & AdC & Hc & Bd1 & Bd2 & Bd3 & Bd4 & Bd5 & Bd6 & Bd7 & (Bd8 & Bd9) & Before & Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries & Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Me) Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(xgroup_state_step X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1 & _).
destruct T1 as((Dom0 & Cell0) & T88 & Empty1).
destruct(empty_storage_row caller stop tab1 R no_segments ltac:(unfold sourceBase in *;lia) Empty1
ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks & ns & ord & half & St & Segs).
set(rn:=fresh_row tab1 ks ns ord half) in *.
assert(Cell:memory caller heap=Word(table_address rn)).
{ unfold gas_cell in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(xgroup_add_row X s0 caller heap stop rows R heap rn G1(N.le_refl _) ltac:(lia) ltac:(change(w2n heap+40<=w2n tab1);lia) ltac:(lia)
Cell DomH St ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia) Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb)))) ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap /\q=rn)) in *.
pose proof(HA stop Hc)as AlC.
assert(RegC:storage_regions_inv caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold contained_word in Ca;lia. }
assert(InvC:xgroup_inv X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:accounts_state caller stop acc(prot_regions rows' R X)(acc_vals rows')).
{ apply(accounts_state_frame_extend s caller heap stop acc _ _ _ _ AS ltac:(lia) DomC BeC);[|intros v(r & H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec & r & [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold ensure_publish in Pub.
destruct(returning_sequence(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid & CallP & Back).
destruct(call_none _ _ _ _ CallP)as(b2 & ls2 & rt2 & v2 & z2 & EntryP & BodyP & ->).
pose proof EntryP as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mc),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in * end.
destruct(accounts_publish en2 z2 stop acc(prot_regions rows' R X)(acc_vals rows')key heap v2 ASc(prot_bounds X s0 caller stop rows' R out InvC)
ltac:(intros a0 Qa;destruct(Q a0 Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[right;left;exact Xb|exact Ca]) Fit Hc AlC Bd9 ltac:(lia) Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity) BodyP)as(stop2 & Ht2 & At2 & Bound2 & AS2 & Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2 & _ & Be2 & _).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as <-.
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(function_body guestFn_htab_set,en2)(proj1 Mc) setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:state_frame(set_locals(locals caller)z2)=state_frame z2)by reflexivity.
exists stop2,rows';split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:state_frame u=state_frame z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(xinv_frame X s0 z2);[transitivity(state_frame u);[reflexivity|exact Fin]|].
split;[exact(xgroup_prot_frame X s0 caller z2 stop stop2 rows' R G2 ltac:(lia) Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:accounts_inv z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)stop2 acc rows' R X);
replace(state_frame T)with(state_frame z2)by(rewrite <-Fin;reflexivity) end.
exact AI.
Qed.

Example ensure_body_exact:function_body guestFn_bal_ensure_account=
DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]
(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)ensure_allocate).
Proof. vm_compute;reflexivity. Qed.
Lemma return_value_eval {F}(st t:state 64 F) e w:evaluate(panLang.Return e,st)=(Some(panSem.Return w),t) ->eval st e=Some w.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval st e)as[x|];[destruct(_<=?_)|];intro E;injection E as E _;congruence. Qed.
Lemma accounts_outer {F}(s:state 64 F) heap acc rows R X:
accounts_state s heap acc(prot_regions rows R X)(acc_vals rows) ->outer_values s acc(acc_vals rows).
Proof.
intros[(ks & ns & ord & half & _ & _ & Empty & _)|(Owned & Rows)];[left;exact Empty|].
exact(live_outer_values s acc heap 20 24 _ _ Owned Rows).
Qed.

(* The whole bal_ensure_account(addr) on the account storage group. *)
Theorem xgroup_ensure_account {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\acc_vals rows' ptr /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc & Base & AS).
rewrite ensure_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
pose proof(accounts_outer s heap acc rows R X AS)as Outer.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by exact(xinv_frame X s0 s s1 heap rows R out F1 Inv).
assert(A1:accounts_inv s1 heap acc rows R X)by(change(accounts_inv(state_frame s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(K1:has_word s1(strlit "addr")key)by(unfold has_word,s1;rewrite local_after_set by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(return_value_eval _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(return_frame _ _ _ _ Gd)as Fu.
exists heap,rows;split;[lia|split;[intros rec r H;exact H|split;[exact Own|split]]].
+ apply(xinv_frame X s0 s1);[exact Fu|exact I1].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap acc rows R X);
replace(state_frame T)with(state_frame s1)by(rewrite <-Fu;reflexivity) end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(xgroup_ensure_allocate X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q Fit Tail)as(heap' & rows' & Le & Incl & Own & I2 & A2).
exists heap',rows';split;[exact Le|split;[exact Incl|split;[exact Own|split]]].
+ apply(xinv_frame X s0 u);[reflexivity|exact I2].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap' acc rows' R X);
replace(state_frame T)with(state_frame u)by reflexivity end.
exact A2.
Qed.
End Qz164e.

Module Qz164f.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Import Qz164e Qz1648.


Import Qz3a3 Qz19b Qz3a4 Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3.
Import Qz4cf Qz2b2 Qz4b9 Qz45 Qz48.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* bal_accounts with its arrays named. *)
Definition accounts_at {F}(s:state 64 F)(heap acc:word 64)(owns:word 64->N->Prop)(vals:word 64->Prop)(ks ns ord:word 64) half:=
let cap:=2*half in
(insertion_table_layout s acc ks ns ord(n2w 0)20 24 cap /\node_header s acc(n2w 0)(n2w 1)cap 24 /\root_known_empty s acc /\1<=half /\
aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\separated_segments owns acc 24 ks ns ord cap) \/
(exists pos next,separated_segments owns acc 24 ks ns ord cap /\ready_routed_table s acc ks ns ord 20 24 cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\
owned_terminal_table s acc(n2w 20*n2w 8)%w vals).
Lemma accounts_at_intro {F}(s:state 64 F) heap acc owns vals:
accounts_state s heap acc owns vals ->exists ks ns ord half,accounts_at s heap acc owns vals ks ns ord half.
Proof.
intros[(ks & ns & ord & half & A)|((ks & ns & ord & half & pos & next & A) & Rows)];exists ks,ns,ord,half;[left;exact A|right].
destruct A as(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9);exists pos,next;exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 Rows))))))))).
Qed.
Lemma accounts_at_elim {F}(s:state 64 F) heap acc owns vals ks ns ord half:
accounts_at s heap acc owns vals ks ns ord half ->accounts_state s heap acc owns vals.
Proof.
intros[A|(pos & next & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & Rows)];[left;exists ks,ns,ord,half;exact A|right].
split;[exists ks,ns,ord,half,pos,next;exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8 A9))))))))|exact Rows].
Qed.


Lemma accounts_at_segments {F}(s:state 64 F) heap acc owns vals ks ns ord half:
sourceBase<=w2n acc ->accounts_at s heap acc owns vals ks ns ord half ->
forall c k,table_segment acc ks ns ord(2*half)24 c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n heap /\(forall b n,owns b n ->segment_apart c k b n).
Proof.
intros Base A c k Seg.
assert(Pack:exists pos,insertion_table_layout s acc ks ns ord pos 20 24(2*half) /\1<=half /\w2n ord+(2*half+1)*8<=w2n heap /\separated_segments owns acc 24 ks ns ord(2*half)).
{ destruct A as[(L & _ & _ & Mn & _ & _ & _ & E & Sp)|(pos & next & Sp & ((L & _) & _) & _ & _ & Mn & _ & _ & _ & E & _)];
[exists(n2w 0);exact(conj L(conj Mn(conj E Sp)))|exists pos;exact(conj L(conj Mn(conj E Sp)))]. }
destruct Pack as(pos & L & Mn & E & Sp).
pose proof(table_segments_fit s acc ks ns ord pos 20 24(2*half)heap L E c k Seg)as Fit.
pose proof L as((TR & NR & OR) & KF & KN & _).
split;[unfold table_segment in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia|].
split;[unfold table_segment in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia|split;[exact Fit|]].
intros b n Ob;destruct(Sp b n Ob)as(H1 & H2 & H3 & H4).
unfold table_segment in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold segment_apart in *;lia.
Qed.

(* Only the four segments need to be unchanged; owns' must stay apart from them. *)
Lemma accounts_at_frame {F}(s t:state 64 F) heap stop acc owns owns' vals vals' ks ns ord half:
accounts_at s heap acc owns vals ks ns ord half ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall c k a,table_segment acc ks ns ord(2*half)24 c k ->contained_word c k a ->memory t a=memory s a) ->
separated_segments owns' acc 24 ks ns ord(2*half) ->(forall v,vals v ->vals' v) ->
accounts_at t stop acc owns' vals' ks ns ord half.
Proof.
intros A Le Dom Be Same Sep' Incl.
assert(Hdr:forall a,w2n acc<=w2n a ->w2n a+8<=w2n acc+88 ->memory t a=memory s a)
by(intros a L H;apply(Same acc 88 a);[left;split;reflexivity|unfold contained_word;lia]).
destruct A as[(L & Hd & Em & Mn & Ak & An & Ao & E & Sp)|(pos & next & Sp & Ready & Nx & Tw & Mn & Ak & An & Ao & E & Rows)].
- left.
destruct(empty_header_frame s t heap stop acc 20 24 owns ltac:(exists ks,ns,ord,half;exact(conj L(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj E Sp))))))))) Le Dom Hdr)
as(ks' & ns' & ord' & h' & L' & Hd' & Em' & Mn' & Ak' & An' & Ao' & E' & Spx).
assert(Ek:ks'=ks /\ns'=ns /\ord'=ord /\h'=half).
{ pose proof L as(_ & _ & _ & _ & _ & _ & _ & K32 & N40 & _ & O48);pose proof L' as(_ & _ & _ & _ & _ & _ & _ & K32' & N40' & _ & O48').
destruct K32 as[_ A1];destruct K32' as[_ A2];destruct N40 as[_ B1];destruct N40' as[_ B2];destruct O48 as[_ C1];destruct O48' as[_ C2].
destruct(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))as[_ D1];destruct(Hd' 80 _(or_intror(or_intror(or_introl eq_refl))))as[_ D2].
unfold gas_cell in *;rewrite Hdr in A2,B2,C2,D2 by(rewrite frame_slot_offset by(pose proof(w2n_lt ns);destruct L as((TR & _) & _);lia);lia).
rewrite A1 in A2;rewrite B1 in B2;rewrite C1 in C2;rewrite D1 in D2.
injection A2 as ->;injection B2 as ->;injection C2 as ->.
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in D2;cbn beta iota in D2.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite !w2n_n2w in D2;change(dimword 64)with 18446744073709551616 in D2.
destruct L as((TR & NR & OR) & _);change(w2n heap_limit)with 2952790016 in OR.
pose proof L' as((_ & _ & OR') & _);change(w2n heap_limit)with 2952790016 in OR'.
rewrite !N.mod_small in D2 by lia;lia. }
destruct Ek as(-> & -> & -> & ->);exact(conj L'(conj Hd'(conj Em'(conj Mn'(conj Ak'(conj An'(conj Ao'(conj E' Sep')))))))).
- right;exists pos,next;split;[exact Sep'|].
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(W:table_key_width 20)by(left;left;reflexivity).
assert(Ready2:ready_routed_table t acc ks ns ord 20 24(2*half)pos next).
{ apply(frame_routed_table s t acc ks ns ord 20 24 3(2*half)pos next Ready ltac:(lia) Ak eq_refl W Dom Be).
intros b len a Seg Cw;exact(Same b len a Seg Cw). }
split;[exact Ready2|repeat split;try assumption;try lia].
pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s acc ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Incl.
assert(C:forall k,k+8<=32 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k Bk;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Same ns((2*half+1)*32));[right;right;left;split;reflexivity|].
unfold contained_word;rewrite(bounded_node_field ns i(n2w k)(2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O.
split;lia. }
apply(Records i v I);unfold node_link in Tag,Val|-*;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

Definition widen_ok(heap:word 64)(rows:word 64->table_instance->Prop)(R Y:word 64->N->Prop):=
forall b n,Y b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap /\(forall b' n',R b' n' ->segment_apart b n b' n') /\
forall rec r,rows rec r ->(forall c k,instance_segments r c k ->segment_apart b n c k) /\segment_apart b n rec 24.
Lemma x_widen {F} X Y(s0 s:state 64 F) heap rows R out:
xgroup_inv X s0 s heap rows R out ->widen_ok heap rows R Y ->xgroup_inv(fun b n=>X b n \/Y b n)s s heap rows R out.
Proof.
intros((G & XS & _) & Reg) W;split;[split;[exact G|split]|exact Reg].
- intros b n[Xb|Yb];[exact(XS b n Xb)|exact(W b n Yb)].
- intros b n a _ _;reflexivity.
Qed.
Lemma x_narrow {F} X Y(s0 s1 z:state 64 F) heap rows R out:
xgroup_inv(fun b n=>X b n \/Y b n)s1 z heap rows R out ->frozen X s0 s1 ->xgroup_inv X s0 z heap rows R out.
Proof.
intros((G & XS & Fz) & Reg) F0;split;[split;[exact G|split]|exact Reg].
- intros b n Xb;exact(XS b n(or_introl Xb)).
- intros b n a Xb Ca;rewrite(Fz b n a(or_introl Xb)Ca);exact(F0 b n a Xb Ca).
Qed.




Lemma apart_flip b n c k:segment_apart b n c k ->segment_apart c k b n.
Proof. unfold segment_apart;lia. Qed.
Lemma separated_from_parts(owns:word 64->N->Prop) acc ks ns ord cap:
(forall b n,owns b n ->forall c k,table_segment acc ks ns ord cap 24 c k ->segment_apart c k b n) ->separated_segments owns acc 24 ks ns ord cap.
Proof.
intros H b n O;unfold table_outside_segment.
split;[apply apart_flip,(H b n O);left;split;reflexivity|split;[apply apart_flip,(H b n O);right;left;split;reflexivity|split;[apply apart_flip,(H b n O);right;right;left;split;reflexivity|apply apart_flip,(H b n O);right;right;right;split;reflexivity]]].
Qed.
Example write_lookup_keeps_accounts:keeps_key(strlit "bal_accounts")after_builder_name write_lookup=true.
Proof. vm_compute;reflexivity. Qed.

(* The whole add_storage_write(addr, slot, idx, new_value) on the account storage group. *)



Example remove_keeps_accounts:keeps_key(strlit "bal_accounts")after_builder_name(function_body guestFn_remove_storage_write)=true.
Proof. vm_compute;reflexivity. Qed.

(* remove_storage_write with the writable accounts table carried along. *)
Theorem xgroup_remove_with_accounts {F} X(s0 s z:state 64 F) heap rows R out acc key slot idx ret:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(function_body guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->
xgroup_inv X s0 z heap rows R out /\accounts_inv z heap acc rows R X.
Proof.
intros Inv(Acc & Base & AS) M K SL I Run.
destruct(accounts_at_intro _ _ _ _ _ AS)as(ks & ns & ord & half & AT).
set(Y:=table_segment acc ks ns ord(2*half)24).
assert(W:widen_ok heap rows R Y).
{ intros c k Seg;destruct(accounts_at_segments s heap acc _ _ ks ns ord half Base AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(x_widen X Y s0 s heap rows R out Inv W)as Inv'.
pose proof(xgroup_remove_storage_write _ s s z rows heap R out acc key slot idx ret Inv' M Acc(accounts_outer s heap acc rows R X AS)K SL I Run)as I4.
pose proof Inv as((_ & _ & Fz) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
split;[exact(x_narrow X Y s0 s z heap rows R out I4 Fz)|].
destruct accounts_key_preserved as(Entries & Good).
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(function_body guestFn_remove_storage_write,s)(proj1 M)remove_keeps_accounts _ _ Run)as GA.
split;[rewrite GA;exact Acc|split;[exact Base|]].
apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
apply(accounts_at_frame s z heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)Dom Be);[intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca)| |intros v H;exact H].
destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sp)|(pos & next & Sp & _)];exact Sp.
Qed.
End Qz164f.

Module Qz1650.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz146a Qz9dc Qz5f6 Qz154 Qz5f7 Qz50 Qz659 Qz65a Qz19d Qz5 Qz3 Qz7e Qz1a3.

Definition builder_storage_changes :=
[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write"].
Definition builder_storage_readers := [strlit "htab_item";strlit "u256_eq"].
Definition builder_storage_call f :=
(listed_builder_call builder_storage_readers f ||
listed_builder_call builder_storage_changes f)%bool.




Lemma builder_storage_readers_preserve {F} root (start:state 64 F) P :
code start=guest_table ->
returning_frame_calls root start P (listed_builder_call builder_storage_changes) ->
returning_frame_calls root start P builder_storage_call.
Proof.
intros Code Writes f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold builder_storage_call in IsCall.
apply Bool.orb_true_iff in IsCall as [Read|Write].
2:{ exact(Writes f vs cmd ls rt Write Lookup on off result At Exec Kept). }
unfold listed_builder_call in Read.
apply existsb_exists in Read as (name & Listed & Name).
apply bool_decide_spec in Name;subst name.
change(List.In f [strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:state_frame off=state_frame on);[|now rewrite Frame].
destruct Listed as [<-|[<-|[]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item).
exact(pure_frame (function_body guestFn_htab_item) eq_refl on off _
(path_code _ _ Code _ _ At) Exec).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq).
exact(pure_frame (function_body guestFn_u256_eq) eq_refl on off _
(path_code _ _ Code _ _ At) Exec).
Qed.
End Qz1650.

Module Qz1651.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Import Qz164e Qz1648.


Import Qz3a3 Qz19b Qz3a4 Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3.
Import Qz4cf Qz2b2 Qz4b9 Qz45 Qz48.
Import Qz164f Qz1650 Qz9dc Qz65a Qz146a.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The frame predicate carried by the builder storage scan. *)



Example add_decl:exists ps sh,FLOOKUP guest_table(strlit "add_storage_write")=Some(ps,(function_body guestFn_add_storage_write,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Example remove_decl_full:exists ps sh,FLOOKUP guest_table(strlit "remove_storage_write")=Some(ps,(function_body guestFn_remove_storage_write,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.

(* The storage changes called from storage_outer_tail keep the storage frame predicate. The
   per-call key provenance (address and slot cells inside the protected tx tables X) is the
   entry premise at each reached add/remove; idx_start_storage is a separate frame obligation. *)



(* Hence the whole storage outer tail keeps the predicate along normal exits. *)
End Qz1651.

Module Qz1652.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Import Qz164e Qz1648.


Import Qz3a3 Qz19b Qz3a4 Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3.
Import Qz4cf Qz2b2 Qz4b9 Qz45 Qz48.
Import Qz164f Qz1650 Qz9dc Qz65a Qz146a.

Import Qz1651 Qz4eb.
Import list.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Section U256Steps.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).

(* Writes confined to an interval inside one non-header protected region. *)
Theorem xgroup_inv_interval_write(s t:state 64 F) rows heap R out b len lo n:
xgroup_inv X s0 s heap rows R out ->R b len ->len<>24 ->w2n b<=lo ->lo+n<=w2n b+len ->
memaddrs t=memaddrs s ->be t=be s ->globals t=globals s ->(forall x,outside_interval lo n x ->memory t x=memory s x) ->
xgroup_inv X s0 t heap rows R out.
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) Rb Len Lo Hi Dom Endian Glob Same.
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Heads:forall l,R l 24 ->forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros l Rl off I;apply Same.
destruct(Below l 24 Rl)as(_ & _ & L3).
assert(Off:w2n(l+n2w off)%w=w2n l+off)by(apply header_cells_word;[cbn in I;lia|change(dimword 64)with 18446744073709551616;lia]).
destruct(Disj l 24 b len Rl Rb)as[(_ & E)|Ap];[congruence|].
unfold outside_interval,segment_apart in *;rewrite Off;cbn in I;lia. }
split;[|split;[exact Below|split;[|split;[exact Disj|split;[|split;[exact Ro|split;[unfold heap_ptr_at;rewrite Glob;exact Hp|split;[exact Al|exact Limit]]]]]]]].
- apply(xgroup_frame_regions X s0 s t heap heap rows R R State(N.le_refl _)Dom Endian(fun _ _ H=>H)(fun _ _ H=>or_introl H)).
intros x Bx Out;apply Same;pose proof(Out b len Rb)as O;unfold outside_bytes,outside_interval in *;lia.
- intros l d u c Rl Sl;apply(Data l d u c Rl).
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept t s out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off I;symmetry;exact(Heads l Rl off I).
- intros l Rl;destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
exact(Heads l Rl).
Qed.

Theorem xgroup_write_upsert_u256(s u:state 64 F) rows heap R out l idx nv ret:
xgroup_inv X s0 s heap rows R out ->mapped s ->R l 24 ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
evaluate(write_upsert,s)=(Some(panSem.Return ret),u) ->
exists stop R',w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\xgroup_inv X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z2 & u6 & Args & Look & Body & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact M.
assert(Ie:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(xgroup_inv_upsert X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)
as(stop & base & slots & ptr & -> & Grow & Inv2 & Rb & Start & End & Slots & Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in *.
assert(I6:xgroup_inv X s0 s6 stop rows(upsert_regions R heap base slots)out)by(apply(xinv_frame X s0 z2);[reflexivity|exact Inv2]).
assert(He:has_word s6(strlit "e")ptr)by(unfold has_word,s6;apply local_at_set).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite local_after_set by discriminate;exact V).
clearbody s6.
destruct(returning_sequence(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))) _ _ _ eq_refl Tail)as(u7 & Store & Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(increment_eval s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_ & Below6 & _).
destruct(Below6 base(slots*40)Rb)as(_ & _ & B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(bounded_store_effect _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite frame_slot_offset by lia;lia) Width Store)as(GlobS & Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite frame_slot_offset by lia;reflexivity).
pose proof(xgroup_inv_interval_write s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia) ltac:(lia) ltac:(lia) Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(upsert_regions R heap base slots);split;[exact Grow|split;[exact Incl|]].
apply(xinv_frame X s0 u7);[reflexivity|exact I7].
Qed.

Theorem xgroup_write_lookup_u256(s z:state 64 F) rows rec0 r heap R out key idx nv ret:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qz9fd.table_stride r)key 32 ->
evaluate(write_lookup,s)=(Some(panSem.Return ret),z) ->
exists stop R' r',w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\table_address r'=tab /\xgroup_inv X s0 z stop(replace_row rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:state_frame s2=state_frame s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite local_after_set by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite local_after_set by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(returning_sequence write_choice write_upsert _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0070.Qz15f5.loc]in Choice.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
- (* missing row *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:has_word s2(strlit "t")tab)by(unfold has_word;rewrite Os2 by discriminate;exact T).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word;rewrite Os2 by discriminate;exact K).
destruct(xgroup_write_miss_resident X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)
as(stop1 & R1 & r1 & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(xgroup_write_upsert_u256 u3 u2(replace_row rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop & R' & Grow & Incl & I4).
exists stop,R',r1;split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(xinv_frame X s0 u2);[reflexivity|exact I4].
- (* existing row: l := m.1 *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap rows R out)by(apply(xinv_frame X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply local_at_set).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
clearbody s3.
destruct(xgroup_write_upsert_u256 s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop & R' & Grow & Incl & I4).
exists stop,R',r;split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(xinv_frame X s0 u2);[reflexivity|exact(xreplace_row_self_inv X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End U256Steps.
End Qz1652.

Module Qz1653.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Import Qz13da Qz131 Qz6f Qz1b Qz13db.
Import Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz10a8 Qz141b Qz10a9 Qz14ce.
Import Qz15e7 Qz15eb.
Import Qz15ec Qz15ed Qz13de Qz15ea.
Import alignment.
Import Qz9fd Qze1d Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee Qze55 Qz9fa Qz9f7 Qze0f Qz15a Qz53e.

Import Qz10a8 Qz13de Qz141a.
Import Qzfe4 Qz141b Qz10a9 Qzfe6 Qz157 Qz159 Qz13e1 Qz14c9 Qz14ad Qz6af.
Import Qz67a Qz680 Qz67d Qz5c4 Qz696 Qz68e Qz69e Qz186 Qz5c5.
Import Qz5bb Qz17c Qz183 Qz141f Qz19d Qz5f5 Qz1d.
Import Qz638 Qz64b Qz649 Qz1523 Qz15e8.

Import Qz15f0.

Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz50 Qz4c Qz4d Qz49.
Import Qz63 Qz2a0 Qzca Qzfb8 Qz7e Qz39b Qz67b Qz66d Qz68d Qz687 Qz689 Qz161.
Import Qz68b Qz69a Qz681 Qz885 Qz15e7 Qz15e9 Qz15ea Qz15eb Qz15f5.
Import SourceSemantics.
Import extra.
Import Qz15f0 Qz131 Qz689 Qzfb8 Qz2a0 Qz885 Qz687 Qz68d.

Import Qz67d.
Import Qz15f6.
Import Qzefd Qz657 Qz356 Qz40a Qze20 Qzf11.



Import Qz15f9.

Import Qzc Qz10 Qz160 Qz17b Qz170 Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64.
Import Qze5 Qz17e Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184.
Import Qz185 Qz518 Qz519 Qz7 Qz18 Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d.
Import Qz553 Qz54c Qz560 Qz561 Qz545 Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c.
Import Qz53f Qz543 Qz548 Qz535 Qz563 Qz564 Qz565 Qz566 Qz567 Qz576.
Import Qz56b Qz56d Qz577 Qz56f Qz570 Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583.
Import Qz599 Qz58e Qz589 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qze2f Qze21 Qze30 Qze07 Qze32 Qz5b9 Qze33 Qz52a Qz52b Qz569.
Import Qze31 Qze34 Qze06 Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e.
Import Qz163 Qz524 Qz523 Qz16d Qz525 Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe.
Import Qzd6c Qze04 Qzded Qzd6b Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25.
Import Qzda9 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qze39 Qze14 Qze3a Qz66e Qz679 Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189.
Import Qz5a7 Qz5a8 Qz53b Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17.
Import Qze0a Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qzdea Qz15de Qz15df.
Import Qz1648 Qz681 Qz6b0.

Import Qz51 Qz52 Qz3e Qz2f9 Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6 Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653.
Import Qz655 Qz5e0 Qz5c6 Qz656 Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67e Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682.
Import Qz6ae.
Import Qz1649 Qz15f7.

Import Qz164a.

Import Qz683 Qz699 Qz666 Qz67c.
Import Qz164b.

Import Base.
Import Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c Qz630 Qzc2c Qz1420 Qz9ff.
Import Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635 Qz963 Qz2ae Qz2a6 Qz123.
Import Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660 Qz4be Qz46c.
Import Qz164c Qz164b Qz164a Qz1649.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427 Qz2b7 Qz2b8 ProtectedGlobal.
Import Qz31 Qz13df Qz1a2 Qz4d0 Qz130.
Import Qz661 Qz686 Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196.
Import Qz164e Qz1648.


Import Qz3a3 Qz19b Qz3a4 Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3.
Import Qz4cf Qz2b2 Qz4b9 Qz45 Qz48.
Import Qz164f Qz1650 Qz9dc Qz65a Qz146a.

Import Qz1651 Qz4eb.
Import list.

Import Qz1652.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* x_resident without alignment of the key: only the keys array is aligned. *)
Lemma x_resident_any {F} X(s0 s:state 64 F) heap rows R out rec r key:
xgroup_inv X s0 s heap rows R out ->rows rec r ->
(forall a,query_words key 32 a ->exists b n,X b n /\contained_word b n a) ->
resident_table_query(table_address r)heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(Qz9fd.table_stride r)key 32.
Proof.
intros(((Rows & _) & XS & _) & (_ & _ & _ & _ & _ & _ & _ & Limit)) H Q.
destruct(Rows rec r H)as(_ & _ & (B32 & Row & _ & _) & _).
pose proof Row as((_ & _ & Wide & (_ & Aks & _ & _ & End & pos & next & live & slots & Lay & _)) & _).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR,Limit.
assert(Cell:forall a,query_words key 32 a ->w2n a+8<=w2n heap /\forall c k,instance_segments r c k ->outside_array a c k).
{ intros a Qa;destruct(Q a Qa)as(b & n & Xb & Ca);destruct(XS b n Xb)as(B1 & B2 & B3 & _ & Rw);destruct(Rw rec r H)as(Sg & _).
split;[unfold contained_word in Ca;lia|intros c k Seg;pose proof(Sg c k Seg)as Ap;unfold segment_apart,contained_word,outside_array in *;lia]. }
apply aligned_iff in Aks.
assert(Q0:query_words key 32(byte_align(byte_offset key 0)))by(exists 0;split;[lia|reflexivity]).
assert(W0:w2n(byte_align(byte_offset key 0))=w2n key/8*8).
{ unfold byte_align;rewrite w2n_align,byte_offset_value by(pose proof(w2n_lt key);lia);rewrite N.add_0_r;reflexivity. }
destruct(Cell _ Q0)as(K8 & _);rewrite W0 in K8.
assert(Kd:w2n key<w2n key/8*8+8)by(pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia));lia).
assert(Fit:w2n key+32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Wj:forall j,j<32 ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8)by(intros j J;exact(query_cell_address key 32 j Fit J)).
assert(Top:w2n key+32<=w2n heap).
{ assert(Q31:query_words key 32(byte_align(byte_offset key 31)))by(exists 31;split;[lia|reflexivity]).
destruct(Cell _ Q31)as(T8 & _);rewrite Wj in T8 by lia.
pose proof(N.div_mod(w2n key+31)8 ltac:(lia));pose proof(N.mod_lt(w2n key+31)8 ltac:(lia));lia. }
split;[intros a Qa;destruct(Cell a Qa)as(A8 & Out);split;[exact A8|exact(Out _ 88(or_introl(conj eq_refl eq_refl)))]|split;[exact Top|split]].
- set(len:=(array_capacity(table_arrays_at r)+1)*Qz9fd.table_stride r) in *.
set(ks:=array_keys(table_arrays_at r)) in *.
change(w2n ks mod 2^3=0)in Aks;change(2^3)with 8 in Aks.
assert(Lm:len mod 8=0).
{ unfold len,Qz9fd.table_stride;rewrite N.mul_comm,<-N.mul_assoc,N.mul_comm,N.Div0.mod_mul;reflexivity. }
assert(Lp:0<len)by(unfold len;unfold Qz9fd.table_stride in *;nia).
destruct(classical_dec(w2n key+32<=w2n ks \/w2n ks+len<=w2n key))as[Ok|Bad];[exact Ok|exfalso].
destruct(N.le_gt_cases(w2n ks)(w2n key))as[Lo|Hi].
+ destruct(Cell _ Q0)as(_ & Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold outside_array in O.
rewrite W0 in O.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia)).
pose proof(N.div_mod(w2n ks)8 ltac:(lia));pose proof(N.div_mod len 8 ltac:(lia)).
assert(D1:w2n ks/8<=w2n key/8)by(apply N.Div0.div_le_mono;lia).
assert(D3:(w2n ks+len)/8=w2n ks/8+len/8).
{ replace(w2n ks+len)with((w2n ks/8+len/8)*8)by lia;rewrite N.div_mul by lia;reflexivity. }
lia.
+ set(j:=w2n ks-w2n key).
assert(J:j<32)by(unfold j;lia).
assert(Wq:query_words key 32(byte_align(byte_offset key j)))by(exists j;split;[exact J|reflexivity]).
destruct(Cell _ Wq)as(_ & Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold outside_array in O.
rewrite Wj in O by exact J;unfold j in O.
replace(w2n key+(w2n ks-w2n key))with(w2n ks)in O by lia.
pose proof(N.div_mod(w2n ks)8 ltac:(lia));lia.
- intros a Qa;destruct(Cell a Qa)as(_ & Out).
split;[exact(Out _ 88(or_introl(conj eq_refl eq_refl)))|split;[exact(Out _ _(or_intror(or_introl(conj eq_refl eq_refl))))|split;[exact(Out _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|exact(Out _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))]]].
Qed.

Theorem xgroup_add_storage_any {F} X(s0 s z:state 64 F) heap rows R out acc key slot idx nv ret:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
evaluate(function_body guestFn_add_storage_write,s)=(Some(panSem.Return ret),z) ->
exists heap' rows' R',w2n heap<=w2n heap' /\(forall b n,R b n ->R' b n) /\(forall rec,(exists r,rows rec r) ->exists r,rows' rec r) /\
xgroup_inv X s0 z heap' rows' R' out /\accounts_inv z heap' acc rows' R' X.
Proof.
intros Inv AI M K SL I V Shp QK FitK QS Run.
rewrite write_body_shape in Run;cbv[ProofBatch0070.Qz15f5.loc]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Call1 & Tail & ->).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ien:xgroup_inv X s0 en heap rows R out)by exact(xinv_frame X s0 s en heap rows R out eq_refl Inv).
assert(Aen:accounts_inv en heap acc rows R X)by(change(accounts_inv(state_frame en)heap acc rows R X);exact AI).
destruct(xgroup_ensure_account X s0 en z1 heap rows R out acc key w Ien Aen M eq_refl QK FitK Call1)as(heap1 & rows1 & Le1 & Inc1 & (r & Hr) & I1 & A1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in * end.
assert(I2:xgroup_inv X s0 s2 heap1 rows1 R out)by exact(xinv_frame X s0 z1 s2 heap1 rows1 R out eq_refl I1).
assert(A2:accounts_inv s2 heap1 acc rows1 R X)by(change(accounts_inv(state_frame s2)heap1 acc rows1 R X);exact A1).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "ad" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s2;rewrite local_after_set by exact Nk;reflexivity).
assert(M2:mapped s2)by(split;[change(code z1=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ Call1))))))));exact(proj1 M)|
change(memaddrs z1=ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Call1));exact(proj2 M)]).
clearbody s2.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
pose proof I2 as(((Rows2 & _) & _ & _) & _);destruct(Rows2 w r Hr)as(Gr & Mr & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ad2 in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read.
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s3:=set_var(strlit "t")(Val(Word(table_address r)))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap1 rows1 R out)by exact(xinv_frame X s0 s2 s3 heap1 rows1 R out eq_refl I2).
assert(A3:accounts_inv s3 heap1 acc rows1 R X)by(change(accounts_inv(state_frame s3)heap1 acc rows1 R X);exact A2).
assert(M3:mapped s3)by exact M2.
assert(T3:has_word s3(strlit "t")(table_address r))by(unfold has_word,s3;apply local_at_set).
assert(K3:has_word s3(strlit "slot")slot)by(unfold has_word,s3;rewrite local_after_set,Os2 by discriminate;exact SL).
assert(Id3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(V3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
clearbody s3.
destruct A3 as(Acc3 & Base3 & AS3);destruct(accounts_at_intro _ _ _ _ _ AS3)as(ks & ns & ord & half & AT).
set(Y:=table_segment acc ks ns ord(2*half)24).
assert(W:widen_ok heap1 rows1 R Y).
{ intros c k Seg;destruct(accounts_at_segments s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(x_widen X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(x_resident_any _ s3 s3 heap1 rows1 R out w r slot I3' Hr
ltac:(intros a Qa;destruct(QS a Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(xgroup_write_lookup_u256 _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)
as(stop & R' & r' & Le & InclR & Addr & I4).
pose proof I3 as((_ & _ & Fz3) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
pose proof(x_narrow X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4 & _ & Be4 & _).
set(rows2:=replace_row rows1 w r') in *.
assert(AT4:accounts_at last stop acc(prot_regions rows2 R' X)(acc_vals rows2)ks ns ord half).
{ apply(accounts_at_frame s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply separated_from_parts;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_ & _ & _ & ApR & ApRows).
destruct O as[Rb|[Xb|(rec & q & H & [S'|(-> & ->)])]].
+ exact(ApR b0 n0 Rb).
+ destruct(accounts_at_segments s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_ & _ & _ & Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+ exact(proj1(ApRows rec q H)b0 n0 S').
+ exact(proj2(ApRows rec q H)).
- intros v(q & Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries & Good).
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(write_lookup,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,rows2,R';split;[lia|split;[exact InclR|split]].
- intros rec(q & Hq);destruct(classical_dec(rec=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact(Inc1 rec q Hq)]].
- split.
+ apply(xinv_frame X s0 last);[reflexivity|exact I5].
+ assert(AI4:accounts_inv last stop acc rows2 R' X)by(split;[rewrite GA;exact Acc3|split;[exact Base3|exact(accounts_at_elim _ _ _ _ _ _ _ _ _ AT4)]]).
lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)stop acc rows2 R' X);
replace(state_frame T)with(state_frame last)by reflexivity end.
exact AI4.
Qed.
End Qz1653.

Module Qz1654.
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
Import alignment.
Import Ast.
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9.
Import Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162 Qz7e Qz19d Qz1c8.
Import Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d Qz63c Qz63b Qz5f6 Qz1a3.
Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz5c4 Qz161 Qz186 Qz17c Qz652 Qz654.
Import Qz653 Qz50 Qz655 Qz525 Qz5e0 Qz40a Qz5c6 Qz562 Qz656 Qz657 Qz356 Qz5d0.
Import Qz658 Qz52c Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d.
Import Qz67b Qz67a Qz66d Qz67e Qzdb Qz15c Qz183 Qz67f Qz157 Qz538 Qz15a Qz53e.
Import Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680 Qz98f Qz69b Qz679 Qz67c Qz990.
Import Qz69e Qz681 Qzcd7 Qz6b0.
Import Qz6b1 Qz889 Qz6af Qz3a8 Qz5f Qz5d1 Qz6b5 Qz2a0 Qz49 Qza6 Qzcd8.
Import Qzcd9 Qz2f5 Qz6ae Qzcda Qz5c3 Qzd5f Qz1436 Qz143f Qzd66 Qzc30 Qz9fd.
Import Qzc2d Qz9f7 Qz1227 Qzd6c Qz13e7 Qzd63 Qz1441 Qz9fa Qzd78 Qzd65 Qz14ed Qz1519.
Import Qz195 Qz15f Qz8c Qz885 Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qz154.
Import Qz31 Qz13de Qz13df Qz7f Qz172 Qz95b Qz10a8 Qz684 Qz13e1 Qzc2c Qz1a2 Qz13e2.
Import Qza8 Qz2b8 Qzef3 Qz13e3 Qz459 Qz2ff Qz13e4 Qz13e5 Qz47b Qz1457 Qz13e6.
Import Qz2f4 Qz431 Qz14a2 Qz31f Qz320 Qz14fd Qz1517 Qz65c Qz1518 Qz14a3 Qz145b Qz1458.
Import Qz1445 Qz1456 Qze1d Qz1453 Qz68d Qzdd5 Qz191 Qz145c Qz1446 Qzefd Qzf80 Qzcf7.
Import Qze58 Qze20 Qze55 Qze57 Qzdea ProtectedGlobal Qz94 Qz4a Qz72 Qz357.
Import Qz95 Qz105 Qz77 Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9.
Import Qzc Qz7b Qz387 Qz249 Qzd7 Qze6 Qz3b6 Qz37f Qz386 Qz61.
Import Qz2 Qz3b7 Qze5 Qz3b8 Qz3b9 Qz123 Qz7 Qz29f Qz3bb Qz3ae Qz33d.
Import Qz64 Qzca Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c3.
Import Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce Qz3cd.
Import Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430 Qz3f7.
Import Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317 Qz318.
Import Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz3a5 Qz2b7 Qz31b Qz31d Qz31e.
Import Qz19b Qz5d5 Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz630.
Import Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz10 Qzd8.
Import Qza18 Qz14f Qz10a5 Qz13dc Qz13dd Qzfe6 Qz141a Qz10a9 Qz141b Qzfe4 Qz141c Qz141d.
Import Qz141e Qz1421 Qz1422 Qz1425 Qz6c Qz71 Qz8b Qz5e Qz97 Qz67.
Import Qz43 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz659 Qz65a Qz65b Qz660 Qz4be Qz46c.
Import Qz685 Qz661 Qz686 Qz662 Qz687 Qz688 Qz153 Qz689 Qz5ed Qz586 Qz68a Qz15b.
Import Qz5a8 Qz68b Qz68c Qz196 Qz993 Qz649 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz163 Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3.
Import Qz9c4 Qz9ed Qz9ef Qz9f0 Qz9ee Qz66e Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1.
Import Qzefa Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).

(* The live bal_idx_stor table: a ready instance at the global's address with 60-byte keys, apart
   from the protected regions and from the 64-byte key buffer. *)
Definition storage_index_live {F}(s:state 64 F) hp buf(owns:word 64->N->Prop):=
exists r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\table_bytes r=60 /\
instance_ready s hp r /\apart_from(with_builder_buffer owns buf)r.
Definition index_live_at {F}(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n h0<=w2n hp<=w2n heap_limit /\storage_index_live s hp buf owns.
Definition owns_kept {F}(owns:word 64->N->Prop)(s t:state 64 F):=
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.

Lemma index_live_frame {F} h0 buf owns(s t:state 64 F):
state_frame t=state_frame s ->index_live_at h0 buf owns s ->index_live_at h0 buf owns t.
Proof.
intros Fr(hp & H & A & Rg & r & G & W & (L & Wd & Wide & C) & Ap).
exists hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact A|split;[exact Rg|]]].
exists r;split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address r)));rewrite Fr;exact G|].
split;[exact W|split;[|exact Ap]].
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ C (N.le_refl _) Wd eq_refl).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Fr;reflexivity.
- change(be(state_frame t)=be(state_frame s));rewrite Fr;reflexivity.
- intros b n cell _ _;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Fr;reflexivity.
Qed.

(* bal_init installs bal_idx_stor as an empty live table apart from everything below the entry heap
   and from the key buffer. *)



Example storage_allocation_keeps_index:
forallb(Qz2f5.entry_ok(builder_index_name true)builder_fill_member)(functions guestAst)=true /\
keeps_key(builder_index_name true)builder_fill_member(index_record_alloc true)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example storage_set_heap_observer:
forallb(excluded_entry setter_header Qz43b.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma storage_setter_heap_range {F}(initial s en:state 64 F):
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial(index_record_alloc true)s ->
heap_in_range s ->reached(index_record_alloc true)s setter en ->heap_in_range en.
Proof.
intros M Base Root Range At.
assert(Rel:releases_in_range_from(index_record_alloc true)s 0).
{ intros p u args body ls sh w R;exact(source_release_marks initial M Base p u args body ls sh w(reached_trans _ _ _ _ _ _ Root R)). }
refine(generic_heap_observer(index_record_alloc true)s 0(path_code _ _(proj1 M)_ _ Root)
(eq_trans(path_base_address _ _ _ _ Root)Base)Rel setter_header storage_set_heap_observer Range ltac:(reflexivity) setter en At eq_refl(N.le_0_l _)).
Qed.

Section Live.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1d.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Reader:forall(vs:list(panSem.v 64)) b ls rt(u v:state 64 F)val,lookup_code guest_table(strlit "get_pre_tx_storage")vs=Some(b,(ls,rt)) ->
reached root start b u ->evaluate(b,u)=(Some(panSem.Return val),v) ->index_live_at h0 buf owns u ->
index_live_at h0 buf owns v /\owns_kept owns u v.

Definition live_ok p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
index_live_at h0 buf owns s ->evaluate(p,s)=(Some(panSem.Return rv),t) ->index_live_at h0 buf owns t /\owns_kept owns s t.

Lemma buffer_fit:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.




Lemma live_alloc:live_ok(index_record_alloc true).
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp & H & A & (Lo & Max) & r & Name & Width & Ready & Apart).
destruct(builder_index_allocation_returned_setter true s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source true s en C Site)as(tab & key & val & Table & T & Kk & V).
rewrite(proj2(reached_keeps_key _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key true s en buf C K Site)as Arg.
destruct(observed_output_floor table_set_entry_observer(index_record_alloc true)s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(storage_setter_heap_range initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K buffer_fit Site a);unfold contained_word in Cell;unfold segment_apart in Ap2;lia. }
assert(Bounds:forall b len,with_builder_buffer owns buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl buffer_fit T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away2 & _ & Words).
assert(Glob:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true)).
{ exact(run_keeps_key _ _(proj1 storage_allocation_keeps_index)(index_record_alloc true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top;split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
exists(replace_arrays r arrays);split;[rewrite Glob;exact Name|split;[exact Width|split;[|exact Away2]]].
change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K buffer_fit Site x);unfold contained_word in Cell;unfold segment_apart in Ap2;lia.
Qed.

Lemma live_read_bind:live_ok(builder_read_bind true).
Proof.
intros s t rv At K Live Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & _).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
rewrite(proj1 Ms)in Look.
assert(EnLive:index_live_at h0 buf owns(set_locals ls(dec_clock s)))by exact(index_live_frame h0 buf owns s _ eq_refl Live).
destruct(Reader vs b ls rt _ mid val Look Enter Get EnLive)as(MidLive & K1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(PreLive:index_live_at h0 buf owns pre)by exact(index_live_frame h0 buf owns mid pre eq_refl MidLive).
assert(KB:has_word pre(strlit "kb")buf).
{ unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact K]. }
destruct(live_alloc pre last rv Post KB PreLive Tail)as(Fin & K2).
split;[exact(index_live_frame h0 buf owns last t Exit Fin)|].
intros b' len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a).
rewrite(K2 b' len a O Cell);change(memory mid a=memory s a);rewrite(K1 b' len a O Cell);reflexivity.
Qed.

Lemma live_lookup retshape args g e:
live_ok(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(builder_read_bind true))).
Proof.
intros s t rv At K Live Run.
pose proof(path_mapped _ _ _ _ M Root)as Mst.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(path_code _ _(proj1 Mst)_ _ At)in Look;lookup_merge_table_body Look(function_body guestFn_htab_get).
pose proof(get_return_frame _ mid val(path_code _ _(proj1 Mst)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
pose proof(index_live_frame h0 buf owns s pre Fr Live)as New.
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit & Body)].
- split;[exact(index_live_frame h0 buf owns pre t(eq_trans Exit Hit)New)|].
intros b len a _ _;rewrite(f_equal(fun x=>memory x a)(eq_trans Exit Hit):memory t a=memory pre a);exact(Same a).
- assert(KB:has_word pre(strlit "kb")buf).
{ unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact K]. }
destruct(live_read_bind pre last rv Visit KB New Body)as(Fin & Kept).
split;[exact(index_live_frame h0 buf owns last t Exit Fin)|].
intros b len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(Kept b len a O Cell);exact(Same a).
Qed.
End Live.

(* idx_start_storage keeps bal_idx_stor live and every protected cell, given the same for its
   get_pre_tx_storage call. *)
End Qz1654.

Module Qz1655.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import Qzd63 Qzdfd Qzd6b Qz67b Qz9ff Qza15 Qz60f Qzb33 Qz46 Qzb34 Qzb1e Qz5.
Import Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5.
Import Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4 Qz99a Qz99b.
Import Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz17 Qz1a2 Qz7 Qz51 Qz7f Qz1a3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b.
Import Qz31f Qz316 Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183.
Import Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz437 Qzdb Qz63 Qz9e6 Qz436.
Import Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a.
Import Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0.
Import Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qz31c Qzc6d Qzc76 Qzc77 Qz5f Qzc78.
Import Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf.
Import Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6.
Import Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c.
Import Qzd5d Qzce4 Qzce6 Qzce5 Qz50 Qz9ec Qzc2f Qzd5e Qzc30 Qz9fd Qzced Qzcda.
Import Qzd5f Qzd54 Qzd57 Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qz66d Qzd64.
Import Qzd65 Qz993 Qzd66 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz43d Qz31a Qz319 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18 Qzde7 Qzd77 Qzdea Qzd6c Qz1445 Qze55 Qze1d.
Import Qze58 Qz1446 Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80 Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz65a Qz5f7 Qz654 Qzefd.
Import Qz0 Qz196 Qz39b Qz63d Qz2f0 Qz97e Qz3c Qz52 Qz3e Qz2f9 Qz4c.
Import Qz15d Qz3a7 Qz70 Qz159 Qz4d Qz1c8 Qz63a Qz638 Qz63c Qz650.
Import Qz651 Qz64b Qz5c5 Qz161 Qz186 Qz17c Qz652 Qz653 Qz525 Qz5e0 Qz5c6 Qz562.
Import Qz656 Qz657 Qz356 Qz5d0 Qz658 Qz52c Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67d Qz67a Qz67e Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e.
Import Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680 Qz98f Qz69b Qz679 Qz67c Qz990.
Import Qz69e Qzcd7 Qz3a8.
Import Qz5d1 Qz49 Qza6 Qzcd8 Qzcd9 Qz6ae Qz5c3 Qz1436 Qz143f Qz1227 Qz13e7.
Import Qz1441 Qz9fa Qzd78 Qz14ed Qz1519 Qz195 Qz15f Qz885 Qza4 Qz60 Qz13da Qz131.
Import Qz6f Qz1b Qz13db Qz154 Qz31 Qz13de Qz13df Qz172 Qz95b Qz10a8 Qz684 Qz13e1.
Import Qzc2c Qz13e2 Qza8 Qz2b8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz13e5 Qz47b Qz1457.
Import Qz13e6 Qz14a2 Qz320 Qz14fd Qz1517 Qz65c Qz1518 Qz14a3 Qz145b Qz1458 Qz68d Qzdd5.
Import Qz145c Qzcf7 Qze20 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105.
Import Qz77 Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz249 Qzd7 Qze6 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7.
Import Qze5 Qz3b8 Qz3b9 Qz123 Qz29f Qz3bb Qz3ae Qz33d Qz64 Qzca Qz3bc.
Import Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c3 Qz3c4 Qz3c5 Qz3c6.
Import Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342.
Import Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz400.
Import Qz434 Qz432 Qz317 Qz318 Qz43b Qz43c Qz4cb Qz2b7 Qz31b Qz31d Qz31e Qz5d5.
Import Qz5dc Qz5d6 Qz5dd Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz3d Qz5a Qz12 Qz10.
Import Qzd8 Qza18 Qz14f Qz10a5 Qz13dc Qz13dd Qzfe6 Qz141a Qz10a9 Qz141b Qzfe4 Qz141c.
Import Qz141d Qz141e Qz1421 Qz1422 Qz1425 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz43 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65.
Import Qza1 Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz659 Qz65b Qz660 Qz685 Qz661.
Import Qz686 Qz662 Qz687 Qz688 Qz153 Qz689 Qz5ed Qz586 Qz68a Qz15b Qz5a8.
Import Qz68b Qz68c Qz649 Qz972 Qz5c9 Qz5cd Qz5c7 Qz163 Qz994 Qz974 Qz4d2.
Import Qz9b6 Qz9b8 Qz4d1 Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5.
Import Qz9f6 Qz4c1 Qzefa Qz1444 Qz1654 Qz160 Qz17b Qz170 Qz7d Qz107 Qz17e.
Import Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz184 Qz185 Qz517 Qz518.
Import Qz16f Qz520 Qz51e Qz16e Qz524 Qz523 Qz16d Qz52b Qz16c Qz533 Qz51c.
Import Qz9fb Qz9f8 Qz9f9 Qz9fe Qzdee Qz599 Qze04 Qzded Qzd7b Qz543 Qz564.
Import Qze05 Qze06 Qze07 Qze09 Qz544 Qz328 Qzdeb Qze0f Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qze39 Qze3c Qze44 Qze48.
Import Qze1f Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz18 Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qz58e Qz589.
Import Qze0b Qze0d Qze0e Qzda9 Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13.
Import Qze1c Qzfd7 Qz62f Qz34b Qz2f7 Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1.
Import Qz10db Qz10dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).




(* get_pre_tx_storage keeps every cell of a protected region set P that lies above the block
   scratch, below the entry heap, apart from the block read table, and apart from every storage
   cache table the witness read writes. *)



Definition reader_protected(owns:word 64->N->Prop)buf ix(b:word 64)n:=with_builder_buffer owns buf b n \/instance_segments ix b n.

Example storage_index_global_closed:
forallb(Qz2f5.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name true)after_builder_name get_body=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Hence the reader keeps bal_idx_stor live and every owned cell, the reader premise of
   storage_index_live_body. *)
End Qz1655.

Module Qz1656.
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
Import alignment.
Import Ast.
Import Parameters.

Import SourceSemantics.
Import Base.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




(* The storage frame predicate together with a live bal_idx_stor instance laid out apart from the
   storage regions, the records, X, the key buffer and the accounts table. *)






Lemma joint_ready_frame {F}(s z:state 64 F)heap heap' ix:
instance_ready s heap ix ->w2n heap<=w2n heap' ->memaddrs z=memaddrs s ->be z=be s ->
(forall b n a,instance_segments ix b n ->contained_word b n a ->memory z a=memory s a) ->instance_ready z heap' ix.
Proof.
intros(L & Wd & Wide & C)Grow Dom Be Same;split;[exact L|split;[exact Wd|split;[exact Wide|]]].
exact(table_contents_frame s z heap heap' _ _ _(table_lanes ix)_ C Grow Wd eq_refl Dom Be Same).
Qed.

(* add_storage_write keeps the joint layout. *)



(* remove_storage_write keeps the joint layout. *)
End Qz1656.

Module Qz1657.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import Qzd63 Qzdfd Qzd6b Qz67b Qz9ff Qza15 Qz60f Qzb33 Qz46 Qzb34 Qzb1e Qz5.
Import Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5.
Import Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4 Qz99a Qz99b.
Import Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz17 Qz1a2 Qz7 Qz51 Qz7f Qz1a3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b.
Import Qz31f Qz316 Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183.
Import Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz437 Qzdb Qz63 Qz9e6 Qz436.
Import Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a.
Import Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0.
Import Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qz31c Qzc6d Qzc76 Qzc77 Qz5f Qzc78.
Import Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf.
Import Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6.
Import Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c.
Import Qzd5d Qzce4 Qzce6 Qzce5 Qz50 Qz9ec Qzc2f Qzd5e Qzc30 Qz9fd Qzced Qzcda.
Import Qzd5f Qzd54 Qzd57 Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qz66d Qzd64.
Import Qzd65 Qz993 Qzd66 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz43d Qz31a Qz319 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18 Qzde7 Qzd77 Qzdea Qzd6c Qz1445 Qze55 Qze1d.
Import Qze58 Qz1446 Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80 Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz65a Qz5f7 Qz654 Qzefd.
Import Qz0 Qz196 Qz39b Qz63d Qz2f0 Qz97e Qz3c Qz52 Qz3e Qz2f9 Qz4c.
Import Qz15d Qz3a7 Qz70 Qz159 Qz4d Qz1c8 Qz63a Qz638 Qz63c Qz650.
Import Qz651 Qz64b Qz5c5 Qz161 Qz186 Qz17c Qz652 Qz653 Qz525 Qz5e0 Qz5c6 Qz562.
Import Qz656 Qz657 Qz356 Qz5d0 Qz658 Qz52c Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67d Qz67a Qz67e Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e.
Import Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680 Qz98f Qz69b Qz679 Qz67c Qz990.
Import Qz69e Qzcd7 Qz3a8.
Import Qz5d1 Qz49 Qza6 Qzcd8 Qzcd9 Qz6ae Qz5c3 Qz1436 Qz143f Qz1227 Qz13e7.
Import Qz1441 Qz9fa Qzd78 Qz14ed Qz1519 Qz195 Qz15f Qz885 Qza4 Qz60 Qz13da Qz131.
Import Qz6f Qz1b Qz13db Qz154 Qz31 Qz13de Qz13df Qz172 Qz95b Qz10a8 Qz684 Qz13e1.
Import Qzc2c Qz13e2 Qza8 Qz2b8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz13e5 Qz47b Qz1457.
Import Qz13e6 Qz14a2 Qz320 Qz14fd Qz1517 Qz65c Qz1518 Qz14a3 Qz145b Qz1458 Qz68d Qzdd5.
Import Qz145c Qzcf7 Qze20 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105.
Import Qz77 Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz249 Qzd7 Qze6 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7.
Import Qze5 Qz3b8 Qz3b9 Qz123 Qz29f Qz3bb Qz3ae Qz33d Qz64 Qzca Qz3bc.
Import Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c3 Qz3c4 Qz3c5 Qz3c6.
Import Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342.
Import Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz400.
Import Qz434 Qz432 Qz317 Qz318 Qz43b Qz43c Qz4cb Qz2b7 Qz31b Qz31d Qz31e Qz5d5.
Import Qz5dc Qz5d6 Qz5dd Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz3d Qz5a Qz12 Qz10.
Import Qzd8 Qza18 Qz14f Qz10a5 Qz13dc Qz13dd Qzfe6 Qz141a Qz10a9 Qz141b Qzfe4 Qz141c.
Import Qz141d Qz141e Qz1421 Qz1422 Qz1425 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz43 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65.
Import Qza1 Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz659 Qz65b Qz660 Qz685 Qz661.
Import Qz686 Qz662 Qz687 Qz688 Qz153 Qz689 Qz5ed Qz586 Qz68a Qz15b Qz5a8.
Import Qz68b Qz68c Qz649 Qz972 Qz5c9 Qz5cd Qz5c7 Qz163 Qz994 Qz974 Qz4d2.
Import Qz9b6 Qz9b8 Qz4d1 Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5.
Import Qz9f6 Qz4c1 Qzefa Qz1444 Qz1654 Qz160 Qz17b Qz170 Qz7d Qz107 Qz17e.
Import Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz184 Qz185 Qz517 Qz518.
Import Qz16f Qz520 Qz51e Qz16e Qz524 Qz523 Qz16d Qz52b Qz16c Qz533 Qz51c.
Import Qz9fb Qz9f8 Qz9f9 Qz9fe Qzdee Qz599 Qze04 Qzded Qzd7b Qz543 Qz564.
Import Qze05 Qze06 Qze07 Qze09 Qz544 Qz328 Qzdeb Qze0f Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qze39 Qze3c Qze44 Qze48.
Import Qze1f Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz18 Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qz58e Qz589.
Import Qze0b Qze0d Qze0e Qzda9 Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13.
Import Qze1c Qzfd7 Qz62f Qz34b Qz2f7 Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1.
Import Qz10db Qz10dc Qz1655.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Lemma ready_frame {F}(s t:state 64 F)hp ix:state_frame t=state_frame s ->instance_ready s hp ix ->instance_ready t hp ix.
Proof.
intros Fr(L & W & Wide & C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Fr;reflexivity.
- change(be(state_frame t)=be(state_frame s));rewrite Fr;reflexivity.
- intros b n cell _ _;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Fr;reflexivity.
Qed.

(* Every segment of a ready instance lies at or above its header. *)
Lemma ready_segments_above {F}(s:state 64 F)hp ix:
instance_ready s hp ix ->forall b n,instance_segments ix b n ->w2n(table_address ix)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Shape)b n Seg.
assert(L:exists pos,insertion_table_layout s(table_address ix)(array_keys(table_arrays_at ix))(array_nodes(table_arrays_at ix))
(array_order(table_arrays_at ix))pos(table_bytes ix)(Qz9fd.table_stride ix)(array_capacity(table_arrays_at ix))).
{ destruct Shape as[(L & _ & _)|(pos & next & ((L & _) & _) & _)];[exists(n2w 0)|exists pos];exact L. }
destruct L as(pos & (TR & NR & OR) & K & KR & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Section Fixed.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out:word 64)(r ix:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1d.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n heap_limit.
Hypothesis Width:table_bytes ix=60.
Hypothesis Sep:apart_from(with_builder_buffer owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en get_body getter ->
in_index hp bs bo out r getter ->has_word getter(strlit "addr")addr ->
FLOOKUP(globals getter)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready getter hp ix ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
index_live_at h0 buf owns mid /\owns_kept owns getter mid.
























End Fixed.

(* At a system-reached idx_start_storage entry, bal_idx_stor stays live and every owned cell is
   kept. The get_pre_tx_storage reader is discharged at its actual call site; what remains are
   entry-state facts: the read row and its cache premise (as in returning_builder_index), the live
   index instance, its separation from the read table, its position above the block scratch, and
   the witness cache sites for the protected regions. *)
End Qz1657.

Module Qz1658.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc31 Qz1451 Qz9ac Qz9ad Qz9ae Qz5f Qz4b Qz162 Qz9fd Qz9f7 Qz67b Qz183 Qzdb Qz2f5 Qz17 Qz5 Qz3 Qzc2d Qz46.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma witness_cache_pointer_eval {F}(s:state 64 F)hp ws item:
witness_storage_cache s hp ws item ->eval s cache_source=Some(ValWord(table_address item)).
Proof.
intros(Name & (Domain & WordAt) & _).
unfold cache_source;cbn[eval extra.OPT_MMAP];rewrite Name.
change(mem_load One(ws+n2w 32)%w(memaddrs s)(memory s)(structs s)=
Some(ValWord(table_address item))).
cbn[mem_load mem_load_f];destruct(classical_dec _)as[Read|Not];[exact(f_equal(fun x=>Some(Val x))WordAt)|contradiction].
Qed.

Theorem decoder_retains_witness_cache {F}(s t:state 64 F)hp fp sp ws item ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
sourceBase<=w2n ws ->witness_storage_cache s hp ws item ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws item.
Proof.
intros M A O WsLow (Binding & (Domain & WordAt) & Size & Older & Ready) Run.
destruct(public_decoder_heap_floor s t hp fp sp ret M A O Run)as(stop & Ptr & Grow & Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Frame:forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;apply(public_decoder_old_heap s t hp fp sp ret a M A O Run Fit).
intro Bad;rewrite Bad in Low;change(88<=24)in Low;lia. }
destruct decoder_keeps_ws as(C & Safe).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(run_keeps_key _ _ C (function_body guestFn_decode_witness_to_mpt,s)(proj1 M) Safe _ _ Run);exact Binding|].
split.
- split;[now rewrite Dom|unfold gas_cell in *;rewrite Frame;[exact WordAt| |]].
+ rewrite frame_slot_offset by(pose proof(w2n_lt(table_address item));lia).
unfold sourceBase in WsLow;lia.
+ assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes item) _
Contents Grow Width eq_refl Dom Endian _).
intros b len a Region Cell.
pose proof(table_contents_segments s hp _ _ _ _ Contents Base Wide b len Region)as(Low & _ & Fit).
unfold contained_word in Cell;apply Frame;lia.
Qed.
End Qz1658.

Module Qz1659.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc31 Qz1658 Qz13d8 Qz1451 Qz1454 Qz13d7 Qz320 Qz46c Qz654 Qz31f Qz65b Qz65a Qz2f4 Qz19d Qz50 Qz5 Qz3 Qz7e Qz1 Qz9fd Qz162 Qz1444.













Definition separated_witness_cache {F}(s:state 64 F)ws tab regions :=
exists hp item,heap_ptr_at s hp /\table_address item=tab /\
witness_storage_cache s hp ws item /\apart_from regions item.

Theorem reached_cache_layout_supplies_storage_sites {F}(suffix:state 64 F)regions:
code suffix=guest_table ->
(forall cache,reached after_storage_mark suffix cache_body cache ->
exists ws tab,separated_witness_cache cache ws tab regions /\
forall en,reached cache_body cache (function_body guestFn_htab_set)en ->
separated_witness_cache en ws tab regions) ->
storage_cache_sites suffix regions.
Proof.
intros Code Owned cache en tab Origin Read At T.
destruct(storage_cache_dominates_setter suffix en Code At)as(entry & Entry & Path).
pose proof(path_code _ _ Code _ _ Entry)as CodeEntry.
destruct(Owned entry Entry)as(ws & target & Current & AtSetter).
destruct(scoped_storage_cache_setter_source entry en CodeEntry Path)as(ptr & key & value & Pointer & Arg & _).
destruct(Current)as(h & q & H & Address & Cache & Split).
pose proof(witness_cache_pointer_eval entry h ws q Cache)as ByRecord.
rewrite Address,Pointer in ByRecord;injection ByRecord as <-.
unfold has_word in T,Arg;rewrite T in Arg;injection Arg as <-.
destruct(AtSetter en Path)as(hp & item & Ptr & Name & Prev & Apart).
exists hp,item;split;[exact Ptr|split;[exact Name|split;[|exact Apart]]].
apply(fresh_instance_is_reusable en hp item).
exact(proj2(proj2(proj2(proj2 Prev)))).
Qed.
End Qz1659.

Module Qz165a.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz248 Qz5 Qz7e Qz19d Qz2f4 Qz431 Qz50 Qz65a Qz659.

Section Prefix.
Context (mark:prog 64->bool) (closed:funname->bool).

Definition checked_mark_terminal (p:prog 64) :=
match p with
| Call None f _|Call(Some(_,None))f _=>closed f
| Seq head tail=>excludes_site mark closed head && excludes_site mark closed tail
| _=>false end.

Fixpoint checked_marked_prefix p :=
if mark p then checked_mark_terminal p else
match p with
| Dec _ _ _ q=>checked_marked_prefix q
| Seq head tail=>excludes_site mark closed head && checked_marked_prefix tail
| DecCall _ _ f _ q=>closed f && checked_marked_prefix q
| _=>false end.

Hypothesis Table:forallb(excluded_entry mark closed)(functions guestAst)=true.

Local Lemma excluded_path_has_no_mark {F} p(s:state 64 F)q u:
code s=guest_table ->excludes_site mark closed p=true ->reached p s q u ->mark q=true ->False.
Proof. intros C E At Mark;pose proof(excluded_reach _ _ Table _ _ _ _ C E At);congruence. Qed.

Local Lemma marked_prefix_stops {F} p(s:state 64 F)q u:
code s=guest_table ->checked_mark_terminal p=true ->reached p s q u ->mark q=true ->
caller_path mark q u p s.
Proof.
intros C E At Mark;destruct(reach_first _ _ _ _ At)as[(-> & ->)|(v & st & Step & Rest)];[now constructor|].
exfalso;destruct Step;cbn[checked_mark_terminal]in E;try discriminate E.
- apply Bool.andb_true_iff in E as[Head _].
exact(excluded_path_has_no_mark _ _ _ _ C Head Rest Mark).
- apply Bool.andb_true_iff in E as[_ Tail].
eapply excluded_path_has_no_mark;[|exact Tail|exact Rest|exact Mark].
rewrite(evaluate_code_invariant _ _ _ _ H);exact C.
- assert(Allowed:closed f=true).
{ destruct kind as[[dst hh]|];[destruct hh|];try discriminate E;exact E. }
exact(excluded_path_has_no_mark body (set_locals ls(dec_clock s)) _ _ C
(excluded_body _ _ Table _ _ _ _ _ _ C H Allowed)Rest Mark).
Qed.

Theorem checked_mark_is_caller_prefix {F} p(s:state 64 F)q u:
checked_marked_prefix p=true ->code s=guest_table ->reached p s q u ->mark q=true ->
caller_path mark q u p s.
Proof.
revert s;induction p;intros start Check Code At Mark;
cbn[checked_marked_prefix]in Check;destruct(mark _)eqn:Here in Check;
try solve[exact(marked_prefix_stops _ _ _ _ Code Check At Mark)];try discriminate Check.
all:destruct(reach_first _ _ _ _ At)as[(Eq & Id)|(v & st & Edge & Rest)];
[rewrite <-Eq in Mark;congruence|].
- inversion Edge;subst.
eapply after_dec;[exact Here|eassumption|reflexivity|exact(IHp (set_var m val start) Check Code Rest Mark)].
- apply Bool.andb_true_iff in Check as[Head Tail].
inversion Edge;subst.
+ exfalso;eapply excluded_path_has_no_mark;eassumption.
+ eapply after_seq;try eassumption.
apply IHp2;[exact Tail| |exact Rest|exact Mark].
lazymatch goal with Run:evaluate(_,_)= (None,_)|-_ =>
rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code
end.
- apply Bool.andb_true_iff in Check as[Allowed Tail].
inversion Edge;subst.
+ exfalso;eapply excluded_path_has_no_mark;[| |exact Rest|exact Mark];[exact Code|].
eapply excluded_body;[exact Table|exact Code|eassumption|exact Allowed].
+ eapply after_bind;try eassumption;try reflexivity.
apply IHp;[exact Tail| |exact Rest|exact Mark].
lazymatch goal with Run:evaluate(_,_)=(Some(panSem.Return _),?fin)|-_ =>
change(code fin=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code
end.
Qed.
End Prefix.

Section Frame.
Context {F:Type}(mark:prog 64->bool)(allow:funname->bool)
(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).

Hypothesis Code:code start=guest_table.
Hypothesis Calls:returning_frame_calls root start P allow.

Theorem checked_caller_prefix_frame target u p s:
caller_path mark target u p s ->
checked_frame_control (fun _=>false) allow (before_mark mark p)=true ->
reached root start p s ->P(state_frame s) ->P(state_frame u).
Proof.
intros Path;induction Path as[On|k sh e q st v Off E Val Path IH|
a q st mid Off Run Path IH|k sh f args q st body ls rt v mid Off Entry Run Val Ret Path IH].
- intros _ _ Initial;exact Initial.
- cbn[before_mark];rewrite Off;intros Check At Initial.
apply IH;[exact Check|eapply reached_child;[exact At|apply dec_run;assumption]|exact Initial].
- cbn[before_mark];rewrite Off;cbn[checked_frame_control];intros Check At Initial.
apply Bool.andb_true_iff in Check as[Head Tail].
apply IH;[exact Tail|eapply reached_child;[exact At|apply seq_right_run;exact Run]|].
exact(checked_normal_frame_control root start P Code (fun _=>false) allow Calls
ltac:(intros;discriminate) a Head st mid None
(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) Run Logic.I Initial).
- cbn[before_mark];rewrite Off;cbn[checked_frame_control];intros Check At Initial.
apply Bool.andb_true_iff in Check as[Allowed Tail].
apply IH;[exact Tail|eapply reached_child;[exact At|eapply continuation_run;eassumption]|].
assert(Entered:reached root start body(set_locals ls(dec_clock st))).
{ eapply reached_child;[exact At|eapply bound_run;exact Entry]. }
destruct Entry as(vs & _ & Lookup & _);rewrite(path_code _ _ Code _ _ At)in Lookup.
exact(Calls f vs body ls rt Allowed Lookup _ _ v Entered Run Initial).
Qed.
End Frame.
End Qz165a.

Module Qz165b.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1659 Qz13d8 Qz1451 Qz165a Qz248 Qz191 Qz154a Qz2f4 Qz320 Qz46c Qz654 Qz31f Qz50 Qz65a Qz19d Qz431 Qz7e Qz5 Qz3 Qz46b.

Definition witness_cache_read_call f :=
(bool_decide(f=strlit "htab_get") || bool_decide(f=strlit "decode_witness_to_mpt"))%bool.

Local Definition cache_publish :=
match cache_tail with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ tail))=>tail|_=>Skip end.
Local Definition cache_publish_call :=
match cache_publish with Seq head _=>head|_=>Skip end.
Local Definition cache_publish_return :=
match cache_publish with Seq _ tail=>tail|_=>Skip end.
Local Definition cache_publication_gate (p:prog 64):=
match p with
| Seq(Call _ f [Var Local tab;Var Local key;_])(panLang.Return(Var Local arg))=>
bool_decide(f=strlit "htab_set" /\tab=strlit "t" /\key=strlit "root" /\arg=strlit "node")
| _=>false end.

Local Example cache_publication_sites :
guest_sites cache_publication_gate cache_body=[cache_publish;cache_publish].
Proof. vm_compute;reflexivity. Qed.

Local Example cache_publication_prefix_checked :
forallb(excluded_entry cache_publication_gate cache_helper)(functions guestAst)=true /\
checked_marked_prefix cache_publication_gate cache_helper cache_body=true /\
excludes_before_gate cache_publication_gate cache_writer cache_helper cache_body=true /\
checked_frame_control (fun _=>false) witness_cache_read_call
(before_mark cache_publication_gate cache_body)=true /\
checked_marked_prefix cache_writer cache_helper cache_publish_call=true /\
excludes_site cache_writer cache_helper cache_publish_return=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem witness_cache_frame_before_setter {F}(cache en:state 64 F)P:
code cache=guest_table ->
returning_frame_calls cache_body cache P witness_cache_read_call ->
P(state_frame cache) ->
reached cache_body cache (function_body guestFn_htab_set)en ->
P(state_frame en).
Proof.
intros Code Calls Initial At.
destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents
cache_body cache en (function_body guestFn_htab_set) Code eq_refl eq_refl At eq_refl)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
assert(Write:cache_writer site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name. }
destruct cache_publication_prefix_checked as(Closed & PathCheck & Gate & CutCheck & CallCheck & RetCheck).
destruct(reaches_through_gate cache_publication_gate cache_writer cache_helper
(proj1 cache_operands_checked) cache_body cache site caller Code Gate Site Write)
as(p & gate & Marker & Visit & Local).
pose proof(checked_mark_is_caller_prefix cache_publication_gate cache_helper Closed
cache_body cache p gate PathCheck Code Visit Marker)as Path.
pose proof(checked_caller_prefix_frame cache_publication_gate witness_cache_read_call
cache_body cache P Code Calls _ _ _ _ Path CutCheck (reached_root _ _) Initial)as Kept.
pose proof(reached_selected cache_publication_gate cache_body cache gate p Code Visit Marker)as Known.
rewrite cache_publication_sites in Known.
assert(Target:p=cache_publish)by(destruct Known as[<-|[<-|[]]];reflexivity).
subst p.
change(reached(Seq cache_publish_call cache_publish_return)gate site caller)in Local.
destruct(reach_first _ _ _ _ Local)as[(Eq & Id)|(q & st & Step & Rest)];[rewrite <-Eq in Write;discriminate Write|].
pose proof(path_code _ _ Code _ _ Visit)as GateCode.
inversion Step;subst.
- lazymatch type of Rest with reached _ ?st _ _ =>
pose proof(checked_mark_is_caller_prefix cache_writer cache_helper (proj1 cache_operands_checked)
cache_publish_call st site caller CallCheck GateCode Rest Write)as Stop end.
unfold cache_publish_call,cache_publish,cache_tail,cache_body in Stop.
cbn[function_body guestFn_ws_storage_trie body]in Stop.
inversion Stop;subst;exact Kept.
- lazymatch goal with Run:evaluate(cache_publish_call,_)=(None,?st)|-_ =>
pose proof(excluded_reach _ _ (proj1 cache_operands_checked) _ st _ _
(eq_trans(evaluate_code_invariant _ _ _ _ Run)GateCode) RetCheck Rest)as No end.
congruence.
Qed.
End Qz165b.

Module Qz165c.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc31 Qz9fd Qzc2d Qz67e Qz67b Qz66d Qz2f5 Qz1451 Qz162 Qz4b Qz1 Qz46 Qz183 Qzdb Qz17 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_cache_regions ws (owns:word 64->N->Prop) b len :=
(b=ws /\len=40) \/owns b len.

Example cache_setter_retains_ws :
forallb(Qz2f5.entry_ok (strlit "ws") cache_helper)(functions guestAst)=true /\
keeps_key (strlit "ws") cache_helper (function_body guestFn_htab_set)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem witness_cache_setter_retains_regions {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sourceBase<=w2n ws ->witness_storage_cache s hp ws item ->apart_from owns item ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32 (witness_cache_regions ws owns) key ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws(replace_arrays item arrays) /\apart_from owns(replace_arrays item arrays) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low (Ws & (Domain & Pointer) & Width & Older & Ready) Away Bounds (Fit & Cover) T K V Run.
set(regions:=witness_cache_regions ws owns).
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
assert(Apart:apart_from regions item).
{ intros b len c n [(-> & ->)|Own] Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(instance_span s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
assert(Group:instance_group s hp regions[item]).
{ split;[intros r [<-|[]];exact(conj Ready Apart)|intros p q [<-|[]] [<-|[]];congruence]. }
assert(Query:forall a,query_words key(table_bytes item)a ->
exists b len,other_segments regions [] b len /\contained_word b len a).
{ intros a Kind;rewrite Width in Kind;destruct(Cover a Kind)as(b & len & R & Cell).
exists b,len;exact(conj(or_introl R)Cell). }
destruct(insert_in_table_group s t hp regions item [] key value ret Group
(fun _ In=>ltac:(contradiction)) RegionBounds Query ltac:(now rewrite Width)
H A Limit M T K V Run)as(stop & arrays & Ptr & Align & Span & Final & Keep).
destruct(proj1 Final(replace_arrays item arrays)(or_introl eq_refl))as(New & SeparatedRanges).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & _).
exists stop,arrays;split;[exact Ptr|split;[exact Align|split;[exact Span|]]].
split.
- split.
+ rewrite(run_keeps_key _ _ (proj1 cache_setter_retains_ws) (function_body guestFn_htab_set,s)
(proj1 M)(proj2 cache_setter_retains_ws) _ _ Run);exact Ws.
+ split;[split;[now rewrite Dom|]|exact(conj Width(conj Older New))].
unfold gas_cell in *;rewrite(Keep ws 40 _ (or_introl(or_introl(conj eq_refl eq_refl)))).
* exact Pointer.
* unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b len c n O St;exact(SeparatedRanges b len c n(or_intror O) St)|].
intros b len a O Cell;exact(Keep b len a(or_introl(or_intror O))Cell).
Qed.
End Qz165c.

Module Qz165d.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz13d8 Qz1451 Qz67e Qz67b Qz1 Qz9fd Qz5f7 Qz13d7 Qz65a Qz17 Qz5 Qz7e Qz2ff Qz162 Qz5f Qz50 Qz3 Qz68d Qz19d Qz1a3 Qz1454 Qz1453 Qz9fa Qz9f7 Qz186 Qzd6c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz62f Qz60f Qz9ff Qz1d.
Theorem cache_reader_frames_at_decoder {F}(cache:state 64 F)ws tab regions:
mapped cache ->sourceBase<=w2n ws ->
(forall en,reached cache_body cache (function_body guestFn_decode_witness_to_mpt) en ->guest_arenas en) ->
returning_frame_calls cache_body cache
(fun s=>separated_witness_cache s ws tab regions) witness_cache_read_call.
Proof.
intros M Low Arenas f vs p ls rt Call Lookup en fin rv At Run Keep.
unfold witness_cache_read_call in Call;apply Bool.orb_true_iff in Call as[Eq|Eq];
apply bool_decide_spec in Eq;subst f.
- lookup_merge_table_body Lookup (function_body guestFn_htab_get).
rewrite(get_return_frame en fin rv (path_code _ _ (proj1 M) _ _ At) Run);exact Keep.
- lookup_merge_table_body Lookup (function_body guestFn_decode_witness_to_mpt).
destruct Keep as(hp & item & H & Address & Own & Apart).
destruct(Arenas _ At)as(h & fp & sp & P & O).
change(heap_ptr_at en hp)in H;unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
destruct(decoder_retains_witness_cache en fin h fp sp ws item rv (path_mapped _ _ _ _ M At)
P O Low Own Run)as(stop & Ptr & Grow & Cache).
exists stop,item;exact(conj Ptr(conj Address(conj Cache Apart))).
Qed.

Theorem initialized_decoder_cache_sites {F}(start suffix:state 64 F)regions lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start after_storage_mark suffix ->lower<=clock(snd(evaluate(after_storage_mark,suffix))) ->
mapped suffix ->
(forall cache,reached after_storage_mark suffix cache_body cache ->
exists ws tab,sourceBase<=w2n ws /\separated_witness_cache cache ws tab regions) ->
storage_cache_sites suffix regions.
Proof.
intros Map Base U P Seen Time M Layout;apply(reached_cache_layout_supplies_storage_sites suffix regions(proj1 M)).
intros cache At;destruct(Layout cache At)as(ws & tab & Low & Ready).
pose proof(path_mapped _ _ _ _ M At)as Mc.
exists ws,tab;split;[exact Ready|].
intros en Path;apply(witness_cache_frame_before_setter cache en
(fun s=>separated_witness_cache s ws tab regions)(proj1 Mc));[|exact Ready|exact Path].
apply(cache_reader_frames_at_decoder cache ws tab regions Mc Low).
intros u Site;pose proof(reached_trans _ _ _ _ _ _ At Site)as Inner.
apply(consumer_arenas start u (function_body guestFn_decode_witness_to_mpt) lower Map Base U P eq_refl(reached_trans _ _ _ _ _ _ Seen Inner)).
pose proof(reached_return_time _ _ _ _ Inner)as Bound;pose proof(evaluate_clock (function_body guestFn_decode_witness_to_mpt) u)as ClockBound.
destruct(evaluate(function_body guestFn_decode_witness_to_mpt,u))as[res fin]eqn:R;specialize(ClockBound res fin eq_refl);exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ Bound ClockBound)).
Qed.
End Qz165d.

Module Qz165e.
Import Qz165d.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qzd63 Qzdfd Qzd6b Qz67b Qz9ff Qza15 Qz60f Qzb33 Qz46 Qzb34 Qzb1e Qz5.
Import Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5.
Import Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4 Qz99a Qz99b.
Import Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz17 Qz1a2 Qz7 Qz51 Qz7f Qz1a3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b.
Import Qz31f Qz316 Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183.
Import Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz437 Qzdb Qz63 Qz9e6 Qz436.
Import Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a.
Import Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0.
Import Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qz31c Qzc6d Qzc76 Qzc77 Qz5f Qzc78.
Import Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf.
Import Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6.
Import Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c.
Import Qzd5d Qzce4 Qzce6 Qzce5 Qz50 Qz9ec Qzc2f Qzd5e Qzc30 Qz9fd Qzced Qzcda.
Import Qzd5f Qzd54 Qzd57 Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qz66d Qzd64.
Import Qzd65 Qz993 Qzd66 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz43d Qz31a Qz319 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18 Qzde7 Qzd77 Qzdea Qzd6c Qz1445 Qze55 Qze1d.
Import Qze58 Qz1446 Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80 Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz65a Qz5f7 Qz654 Qzefd.
Import Qz0 Qz196 Qz39b Qz63d Qz2f0 Qz97e Qz3c Qz52 Qz3e Qz2f9 Qz4c.
Import Qz15d Qz3a7 Qz70 Qz159 Qz4d Qz1c8 Qz63a Qz638 Qz63c Qz650.
Import Qz651 Qz64b Qz5c5 Qz161 Qz186 Qz17c Qz652 Qz653 Qz525 Qz5e0 Qz5c6 Qz562.
Import Qz656 Qz657 Qz356 Qz5d0 Qz658 Qz52c Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67d Qz67a Qz67e Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e.
Import Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680 Qz98f Qz69b Qz679 Qz67c Qz990.
Import Qz69e Qzcd7 Qz3a8.
Import Qz5d1 Qz49 Qza6 Qzcd8 Qzcd9 Qz6ae Qz5c3 Qz1436 Qz143f Qz1227 Qz13e7.
Import Qz1441 Qz9fa Qzd78 Qz14ed Qz1519 Qz195 Qz15f Qz885 Qza4 Qz60 Qz13da Qz131.
Import Qz6f Qz1b Qz13db Qz154 Qz31 Qz13de Qz13df Qz172 Qz95b Qz10a8 Qz684 Qz13e1.
Import Qzc2c Qz13e2 Qza8 Qz2b8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz13e5 Qz47b Qz1457.
Import Qz13e6 Qz14a2 Qz320 Qz14fd Qz1517 Qz65c Qz1518 Qz14a3 Qz145b Qz1458 Qz68d Qzdd5.
Import Qz145c Qzcf7 Qze20 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105.
Import Qz77 Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz249 Qzd7 Qze6 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7.
Import Qze5 Qz3b8 Qz3b9 Qz123 Qz29f Qz3bb Qz3ae Qz33d Qz64 Qzca Qz3bc.
Import Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c3 Qz3c4 Qz3c5 Qz3c6.
Import Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342.
Import Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz400.
Import Qz434 Qz432 Qz317 Qz318 Qz43b Qz43c Qz4cb Qz2b7 Qz31b Qz31d Qz31e Qz5d5.
Import Qz5dc Qz5d6 Qz5dd Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz3d Qz5a Qz12 Qz10.
Import Qzd8 Qza18 Qz14f Qz10a5 Qz13dc Qz13dd Qzfe6 Qz141a Qz10a9 Qz141b Qzfe4 Qz141c.
Import Qz141d Qz141e Qz1421 Qz1422 Qz1425 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz43 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65.
Import Qza1 Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz659 Qz65b Qz660 Qz685 Qz661.
Import Qz686 Qz662 Qz687 Qz688 Qz153 Qz689 Qz5ed Qz586 Qz68a Qz15b Qz5a8.
Import Qz68b Qz68c Qz649 Qz972 Qz5c9 Qz5cd Qz5c7 Qz163 Qz994 Qz974 Qz4d2.
Import Qz9b6 Qz9b8 Qz4d1 Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5.
Import Qz9f6 Qz4c1 Qzefa Qz1444 Qz1654 Qz160 Qz17b Qz170 Qz7d Qz107 Qz17e.
Import Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz184 Qz185 Qz517 Qz518.
Import Qz16f Qz520 Qz51e Qz16e Qz524 Qz523 Qz16d Qz52b Qz16c Qz533 Qz51c.
Import Qz9fb Qz9f8 Qz9f9 Qz9fe Qzdee Qz599 Qze04 Qzded Qzd7b Qz543 Qz564.
Import Qze05 Qze06 Qze07 Qze09 Qz544 Qz328 Qzdeb Qze0f Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qze39 Qze3c Qze44 Qze48.
Import Qze1f Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz18 Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qz58e Qz589.
Import Qze0b Qze0d Qze0e Qzda9 Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13.
Import Qze1c Qzfd7 Qz62f Qz34b Qz2f7 Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1.
Import Qz10db Qz10dc Qz1655 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad.
Import Qz315 Qz323 Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe.
Import Qz12f9 Qzc99 Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

(* The cells the witness storage cache depends on: the ws record and the cache table segments. *)
Definition cache_cells(ws:word 64)item(b:word 64)n:=(b=ws /\n=40) \/instance_segments item b n.

Lemma witness_cache_segment_frame {F}(s t:state 64 F)hp stop ws item:
witness_storage_cache s hp ws item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall b n a,cache_cells ws item b n ->contained_word b n a ->memory t a=memory s a) ->
witness_storage_cache t stop ws item.
Proof.
intros(Ws & (D & W) & Size & Older & (L & Wd & Wide & C))Grow Dom Be G Keep.
split;[rewrite G;exact Ws|split;[split|split;[exact Size|split;[exact Older|]]]].
- rewrite Dom;exact D.
- unfold gas_cell in *;rewrite(Keep ws 40);[exact W|left;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(table_address item));lia);lia.
- split;[exact L|split;[exact Wd|split;[exact Wide|]]].
exact(table_contents_frame s t hp stop _ _ _(table_lanes item)_ C Grow Wd eq_refl Dom Be(fun b n a Seg Cell=>Keep b n a(or_intror Seg)Cell)).
Qed.
Lemma witness_cache_frame_eq {F}(s t:state 64 F)hp ws item:
state_frame t=state_frame s ->witness_storage_cache s hp ws item ->witness_storage_cache t hp ws item.
Proof.
intros Fr Cache;apply(witness_cache_segment_frame s t hp hp ws item Cache(N.le_refl _)).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Fr;reflexivity.
- change(be(state_frame t)=be(state_frame s));rewrite Fr;reflexivity.
- change(FLOOKUP(globals(state_frame t))(strlit "ws")=FLOOKUP(globals(state_frame s))(strlit "ws"));rewrite Fr;reflexivity.
- intros b n a _ _;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Fr;reflexivity.
Qed.

(* get_pre_tx_storage keeps a protected region set P, with the storage cache sites for P derived
   from the cache layout at the reader entry: the witness storage cache instance is apart from P
   and from the block read table, and reaches each ws_storage_trie entry unchanged. *)






Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1d.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64.
Hypothesis CacheBuf:forall b n,cache_cells ws item b n ->segment_apart b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n heap_limit.
Hypothesis Width:table_bytes ix=60.
Hypothesis Sep:apart_from(with_builder_buffer owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en get_body getter ->
in_index hp bs bo out r getter ->has_word getter(strlit "addr")addr ->
FLOOKUP(globals getter)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready getter hp ix ->
witness_storage_cache getter hp ws item ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
index_live_at h0 buf owns mid /\owns_kept owns getter mid.
























End Cached.

(* storage_index_system_live with the reader_protected cache-site premise replaced by its
   provenance: the witness storage cache instance at the idx_start_storage entry is apart from
   the protected regions, the read table and the key buffer, and the instance reaches each
   ws_storage_trie entry unchanged. *)
End Qz165e.

Module Qz165f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz1469 Qz146a Qz5f6 Qz661 Qz4be Qz662 Qz12c0 Qz663 Qz154 Qz50 Qz2f4 Qz5 Qz3 Qz19d Qz7e Qz1a3 Qz1d.

Definition storage_item_seq :=
match storage_scan_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_item_if :=
match storage_item_seq with Seq p _=>p|_=>Skip end.
Definition storage_item_index :=
match storage_item_if with If _ p _=>p|_=>Skip end.
Definition storage_item_advance :=
match storage_item_seq with Seq _ q=>q|_=>Skip end.
Definition storage_item_guard : exp 64 :=
Cmp NotEqual (RField 0(Var Local(strlit "e"))) (Const(n2w 0)).
Definition storage_item_args : list(exp 64) :=
[Var Local(strlit "inner");Var Local(strlit "j")].
Definition storage_index_marker (p:prog 64):=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "idx_start_storage")|_=>false end.
Definition storage_item_index_route := [binding_tail;seq_first;conditional_yes].

Example storage_item_index_checked :
unique_route storage_item_index_route storage_index_marker storage_scan_body storage_item_index /\
scope_route storage_item_index_route storage_index_marker builder_incorporation_call.
Proof. vm_compute;repeat split;reflexivity. Qed.




Lemma storage_item_scan_shape :
storage_scan_body=DecCall(strlit "e")(Comb[One;One;One])(strlit "htab_item")
storage_item_args storage_item_seq.
Proof. reflexivity. Qed.

Lemma storage_item_seq_shape : storage_item_seq=Seq storage_item_if storage_item_advance.
Proof. reflexivity. Qed.

Lemma storage_item_if_shape : storage_item_if=If storage_item_guard storage_item_index Skip.
Proof. reflexivity. Qed.

Local Abbreviation item_body:=(function_body guestFn_htab_item).
Local Opaque guest_table guestAst.

Theorem scoped_storage_index_from_item {F} scope(initial b caller:state 64 F):
scope_route storage_item_index_route storage_index_marker scope ->
code initial=guest_table ->reached Qz1d.entry_call initial scope b ->
reached scope b storage_item_index caller ->
exists x en finish slot value,
reached scope b storage_scan_body x /\
(exists ls rt,Qz7e.entry_call x(strlit "htab_item")storage_item_args item_body ls rt /\
en=set_locals ls(dec_clock x)) /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);slot;value])),finish) /\
eval caller(RField 1(Var Local(strlit "e")))=Some slot /\
eval caller(RField 2(Var Local(strlit "e")))=Some value /\
state_frame caller=state_frame x /\
(forall k,k<>strlit "e" ->FLOOKUP(locals caller)k=FLOOKUP(locals x)k).
Proof.
intros Scope Code Root Site.
pose proof(path_code _ _ Code _ _ Root)as C.
pose proof(proj1 storage_item_index_checked)as Route.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ Route Scope Code Root Site)
as(x & At & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & Id & End).
change(Some storage_item_seq=Some p1)in A1;injection A1 as <-.
change(Some storage_item_if=Some p2)in A2;injection A2 as <-.
change(Some storage_item_index=Some p3)in A3;injection A3 as <-;subst y3.
rewrite storage_item_if_shape in B3;inversion B3;subst.
rewrite storage_item_seq_shape in B2;inversion B2;subst.
rewrite storage_item_scan_shape in B1;inversion B1;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(path_code _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof H as Call;destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;[injection Look as DeclBody Binds ReturnShape;subst body|discriminate Look] end.
match goal with Exec:evaluate(?p,?entry)=(Some(panSem.Return ?result),?z) |- _=>
pose proof Exec as Evaluated
end.
assert(Cx:code(set_locals ls(dec_clock x))=guest_table)by exact(path_code _ _ C _ _ At).
pose proof(pure_frame item_body eq_refl _ _ _ Cx Evaluated)as Frame.
destruct(item_result_fields _ _ _ Evaluated)as[Empty|(slot & value & Nonempty)].
+ lazymatch type of Empty with ?result=empty_item=>subst result end.
lazymatch goal with Test:eval _ storage_item_guard=Some(ValWord ?w) |- _=>
cbn[storage_item_guard eval set_var set_locals locals empty_item]in Test;
rewrite FLOOKUP_UPDATE in Test;
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as <-
end.
lazymatch goal with Branch:(if _ then storage_item_index else Skip)=storage_item_index |- _=>
change(Skip=storage_item_index)in Branch;vm_compute in Branch;discriminate Branch
end.
+ lazymatch type of Nonempty with ?result=_=>subst result end.
exists x,(set_locals ls(dec_clock x)),u,slot,value.
split;[exact At|split;[exists ls;eexists;split;[exact Call|reflexivity]|]].
split;[eassumption|split;[|split]].
* cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* split;[exact Frame|].
intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence.
Qed.
End Qz165f.

Module Qz1660.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz165f Qz146a Qz5f6 Qz34f Qz4d1 Qz46b Qz320 Qz2f4 Qz31f Qz50 Qz196 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.

Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Definition storage_index_head(p:prog 64):=
match p with
|Dec k _ _ (Seq _ (Seq _ (Seq _ (DecCall _ _ f (Var Global tab::_) _))))=>
bool_decide(k=strlit "kb" /\f=strlit "htab_get" /\tab=strlit "bal_idx_stor")
|_=>false end.

Example storage_index_caller_checked:
origins_checked storage_index_head no_origin (message_named(strlit "idx_start_storage")) /\
excludes_site(disallowed_parent storage_index_head no_origin)(fun _=>true)storage_outer_tail=true /\
storage_index_head storage_outer_tail=false /\storage_index_head index_body=true /\
route_sites(strlit "idx_start_storage")=[storage_item_index] /\
FLOOKUP guest_table(strlit "idx_start_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(index_body,Comb[One;One;One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Theorem storage_index_caller {F}(initial s en:state 64 F):
code initial=guest_table ->reached Qz1d.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s index_body en ->
exists caller addr key,
reached storage_outer_tail s storage_item_index caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord key) /\
has_word en(strlit "addr")addr /\has_word en(strlit "key")key /\state_frame en=state_frame caller.
Proof.
intros Code Root At.
destruct storage_index_caller_checked as((Decl & Parents) & Allowed & Off & Mark & Only & Fn).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents storage_outer_tail s en index_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[addr ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[key ->]end.
exists caller,addr,key;exact(conj Site(conj Addr(conj Key(conj eq_refl(conj eq_refl eq_refl))))).
Qed.
End Qz1660.

Module Qz1661.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz146a Qz1469 Qz5f6 Qz661 Qz4be Qz662 Qz12c0 Qz663 Qz154 Qz50 Qz2f4 Qz5 Qz3 Qz19d Qz7e Qz1a3 Qz1d Qz17.

Definition storage_outer_item_seq :=
match storage_outer_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_outer_item_if :=
match storage_outer_item_seq with Seq p _=>p|_=>Skip end.
Definition storage_outer_item_inner :=
match storage_outer_item_if with If _ p _=>p|_=>Skip end.
Definition storage_outer_advance :=
match storage_outer_item_seq with Seq _ q=>q|_=>Skip end.
Definition storage_outer_item_guard : exp 64 :=
Cmp NotEqual (RField 0(Var Local(strlit "s2"))) (Const(n2w 0)).
Definition storage_outer_item_args : list(exp 64) :=
[Var Local(strlit "outer");Var Local(strlit "i")].
Definition storage_inner_marker (p:prog 64):=
match p with Dec k _ _ _=>bool_decide(k=strlit "icap")|_=>false end.
Definition storage_outer_inner_route := [binding_tail;seq_first;conditional_yes;declaration_tail].

Example storage_outer_inner_checked :
unique_route storage_outer_inner_route storage_inner_marker storage_outer_body builder_storage_scan /\
scope_route storage_outer_inner_route storage_inner_marker builder_incorporation_call.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example storage_outer_scan_scope:
scope_route storage_outer_inner_route storage_inner_marker storage_outer_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma storage_outer_body_shape :
storage_outer_body=DecCall(strlit "s2")(Comb[One;One;One])(strlit "htab_item")
storage_outer_item_args storage_outer_item_seq.
Proof. reflexivity. Qed.

Lemma storage_outer_item_seq_shape :
storage_outer_item_seq=Seq storage_outer_item_if storage_outer_advance.
Proof. reflexivity. Qed.

Lemma storage_outer_item_if_shape :
storage_outer_item_if=If storage_outer_item_guard storage_outer_item_inner Skip.
Proof. reflexivity. Qed.

Lemma storage_outer_item_inner_shape :
storage_outer_item_inner=Dec(strlit "inner")One(RField 2(Var Local(strlit "s2")))builder_storage_scan.
Proof. reflexivity. Qed.

Local Abbreviation item_body:=(function_body guestFn_htab_item).
Local Opaque guest_table guestAst.

Theorem scoped_storage_inner_table_from_outer {F} scope(initial b scan:state 64 F):
scope_route storage_outer_inner_route storage_inner_marker scope ->
code initial=guest_table ->reached Qz1d.entry_call initial scope b ->
reached scope b builder_storage_scan scan ->
exists x en finish addr inner,
reached scope b storage_outer_body x /\
(exists ls rt,Qz7e.entry_call x(strlit "htab_item")storage_outer_item_args item_body ls rt /\
en=set_locals ls(dec_clock x)) /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);addr;inner])),finish) /\
eval scan(RField 1(Var Local(strlit "s2")))=Some addr /\
FLOOKUP(locals scan)(strlit "inner")=Some inner /\
state_frame scan=state_frame x.
Proof.
intros Scope Code Root Site.
pose proof(path_code _ _ Code _ _ Root)as C.
pose proof(proj1 storage_outer_inner_checked)as Route.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ Route Scope Code Root Site)
as(x & At & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3
& p4 & y4 & A4 & B4 & Id & End).
change(Some storage_outer_item_seq=Some p1)in A1;injection A1 as <-.
change(Some storage_outer_item_if=Some p2)in A2;injection A2 as <-.
change(Some storage_outer_item_inner=Some p3)in A3;injection A3 as <-.
change(Some builder_storage_scan=Some p4)in A4;injection A4 as <-;subst y4.
rewrite storage_outer_item_inner_shape in B4;inversion B4;subst.
rewrite storage_outer_item_if_shape in B3;inversion B3;subst.
rewrite storage_outer_item_seq_shape in B2;inversion B2;subst.
rewrite storage_outer_body_shape in B1;inversion B1;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(path_code _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof H as Call;destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;[injection Look as DeclBody Binds ReturnShape;subst body|discriminate Look] end.
match goal with Exec:evaluate(?p,?entry)=(Some(panSem.Return ?result),?z) |- _=>
pose proof Exec as Evaluated
end.
assert(Cx:code(set_locals ls(dec_clock x))=guest_table)by exact(path_code _ _ C _ _ At).
pose proof(pure_frame item_body eq_refl _ _ _ Cx Evaluated)as Frame.
destruct(item_result_fields _ _ _ Evaluated)as[Empty|(addr & inner & Nonempty)].
+ lazymatch type of Empty with ?result=empty_item=>subst result end.
lazymatch goal with Test:eval _ storage_outer_item_guard=Some(ValWord ?w) |- _=>
cbn[storage_outer_item_guard eval set_var set_locals locals empty_item]in Test;
rewrite FLOOKUP_UPDATE in Test;
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as <-
end.
lazymatch goal with Branch:(if _ then storage_outer_item_inner else Skip)=storage_outer_item_inner |- _=>
change(Skip=storage_outer_item_inner)in Branch;rewrite storage_outer_item_inner_shape in Branch;discriminate Branch
end.
+ lazymatch type of Nonempty with ?result=_=>subst result end.
match goal with Field:eval _ (RField 2(Var Local(strlit "s2")))=Some ?v |- _=>
cbn[eval set_var set_locals locals]in Field;rewrite FLOOKUP_UPDATE in Field;injection Field as <-
end.
exists x,(set_locals ls(dec_clock x)),u,addr,inner.
split;[exact At|split;[exists ls;eexists;split;[exact Call|reflexivity]|]].
split;[eassumption|split;[|split]].
* cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
* cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* exact Frame.
Qed.
End Qz1661.

Module Qz1662.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz165f Qz1661 Qz146a Qz1469 Qz1509 Qz65c Qz154a Qz46b Qz2f4 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.

Definition storage_inner_item_marker(p:prog 64):=
match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_item" /\k=strlit "inner")
|_=>false end.

Example storage_inner_bindings_checked:
forallb(excluded_entry storage_inner_item_marker builder_children)(functions guestAst)=true /\
forallb(excluded_entry storage_index_marker builder_children)(functions guestAst)=true /\
excludes_before_gate storage_inner_marker storage_inner_item_marker builder_children storage_outer_tail=true /\
excludes_before_gate storage_inner_marker storage_index_marker builder_children storage_outer_tail=true /\
local_path_check(strlit "inner")builder_children builder_storage_scan=true /\
local_path_check(strlit "s2")builder_children builder_storage_scan=true /\
guest_sites storage_inner_marker Qz1d.entry_call=[builder_storage_scan] /\
storage_inner_item_marker storage_scan_body=true /\storage_index_marker storage_item_index=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma initialized_storage_inner_site {F}(initial s:state 64 F)p:
code initial=guest_table ->reached Qz1d.entry_call initial p s ->
storage_inner_marker p=true ->p=builder_storage_scan.
Proof.
intros Code At Mark.
pose proof(reached_selected storage_inner_marker Qz1d.entry_call initial s p Code At Mark)as Member.
destruct storage_inner_bindings_checked as(_ & _ & _ & _ & _ & _ & Sites & _).
rewrite Sites in Member;destruct Member as[<-|[]];reflexivity.
Qed.
End Qz1662.

Module Qz1663.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1661 Qz146a Qz146c Qz1437 Qz183 Qz1509 Qz65c Qz2f4 Qz431 Qz1 Qz5 Qz3 Qz19d Qz7e Qz1a3.

Definition storage_outer_binding_marker(p:prog 64):=
match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_item" /\k=strlit "outer")
|_=>false end.

Example storage_outer_binding_checked:
forallb(excluded_entry storage_outer_binding_marker builder_children)(functions guestAst)=true /\
local_path_check(strlit "outer")builder_children prep_storage_scan=true /\
storage_outer_binding_marker storage_outer_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem captured_storage_outer_table {F}(s x:state 64 F)tx tab:
code s=guest_table ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
leaf_table_slot s tx 32 tab ->
reached storage_outer_tail s storage_outer_body x ->has_word x(strlit "outer")tab.
Proof.
intros Code Ts Slot At.
rewrite storage_tail_shape in At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(p & u & Edge & Rest)].
- assert(Ne:Dec(strlit "outer")One outer_table_arg prep_storage_scan<>storage_outer_body)
by(rewrite storage_outer_body_shape;discriminate).
congruence.
- inversion Edge;subst.
match goal with Read:eval s outer_table_arg=Some ?v |- _=>
change(eval s(field_load "ts" 32)=Some v)in Read;
rewrite(field_load_value s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-
end.
destruct storage_outer_binding_checked as(Closed & Path & Mark).
unfold has_word.
rewrite(checked_local_at_site _ _ _ _ (set_var(strlit "outer")(ValWord tab)s) Closed Code Path _ _ Rest Mark).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1663.

Module Qz1664.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz663 Qz183 Qz15c Qz153 Qz15b Qz157 Qz159 Qz1 Qz49 Qz162 Qz3 Qz9fd Qz9f7 Qz5c5 Qz599 Qz53e Qz5bb Qz186.
Open Scope N_scope.
Local Opaque evaluate.

Definition item_value_address : exp 64 :=
Op Add [table_arg 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)].

Lemma item_tail_reads_node_value {F}(s t:state 64 F) tab ord index leaf nodes ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 48 ord ->memory s(order_slot ord index)=Word leaf ->
leaf_table_slot s tab 40 nodes ->
evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t) ->
exists key,ret=panSem.RStruct [ValWord(n2w 1);key;Val(memory s(node_field_word nodes leaf(n2w 8)))].
Proof.
intros T I O Cell (Domain & Ptr) Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl & u & Read & First & ->).
change(eval s(panLang.Load One item_leaf_address)=Some vl)in Read.
pose proof(item_ordinal_read _ _ _ _ _ T I O Cell vl Read)as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ First)as(stride & u2 & _ & Second & ->).
set(b:=set_var(strlit "stride")stride a)in *.
destruct(returned_decl _ _ _ _ _ _ _ Second)as(key & u3 & _ & Third & ->).
set(c:=set_var(strlit "keyp")key b)in *.
destruct(returned_decl _ _ _ _ _ _ _ Third)as(v & u4 & ReadValue & Return & ->).
assert(Tc:has_word c(strlit "t")tab)
by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|exact T]]]).
assert(Lc:has_word c(strlit "leaf")leaf)
by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(Address:eval c item_value_address=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ unfold item_value_address;cbn[eval extra.OPT_MMAP].
rewrite(header_read_at c tab 40 nodes Tc Domain Ptr),Lc.
unfold node_field_word.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=
Some(ValWord(nodes+(leaf*n2w 32+n2w 8))%w)).
now rewrite(proj1 WORD_ADD_0). }
change(eval c(panLang.Load One item_value_address)=Some v)in ReadValue.
cbn[eval]in ReadValue;rewrite Address in ReadValue.
change(mem_load One(node_field_word nodes leaf(n2w 8))(memaddrs s)(memory s)(structs s)=Some v)
in ReadValue.
cbn[mem_load mem_load_f]in ReadValue.
destruct(classical_dec _)in ReadValue;[injection ReadValue as <-|discriminate ReadValue].
rewrite evaluate_eqn in Return;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Return.
unfold c in Return;cbn[set_var set_locals locals]in Return;rewrite !FLOOKUP_UPDATE in Return.
cbn in Return;destruct(_<=?_)in Return;[injection Return as <- _|discriminate Return].
exists key;reflexivity.
Qed.

Theorem storage_item_returns_live_row {F}(s t:state 64 F) tab count keys stride ord index leaf nodes ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 24 count ->leaf_table_slot s tab 32 keys ->
leaf_table_slot s tab 8 stride ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/
(w2n index<w2n count /\ret=panSem.RStruct [ValWord(n2w 1);ValWord(keys+leaf*stride)%w;
Val(memory s(node_field_word nodes leaf(n2w 8)))]).
Proof.
intros T I Count Keys Stride Order Cell Nodes Run.
destruct(item_return_cases _ _ _ _ _ _ T I Count Run)as[Empty|(Index & Tail)];[now left|right].
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T I Keys Stride Order Cell Tail)as(value & Key).
destruct(item_tail_reads_node_value _ _ _ _ _ _ _ _ T I Order Cell Nodes Tail)as(key & Value).
split;[exact Index|rewrite Key in Value;injection Value as <- ->;exact Key].
Qed.
End Qz1664.

Module Qz1665.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5f6 Qz146a Qz1469 Qz165f Qz1661 Qz1664 Qz9f7 Qz9fd Qz662 Qz663 Qz183 Qz157 Qz15c Qz153 Qzdb Qz50 Qz196 Qz665 Qz1434 Qz67e Qz67b Qz66e Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma storage_item_local_parameters {F}(x:state 64 F) table_name index_name ls rt:
code x=guest_table ->
Qz7e.entry_call x(strlit "htab_item")
[Var Local table_name;Var Local index_name](function_body guestFn_htab_item)ls rt ->
exists tab i,has_word x table_name tab /\
FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros Code (vals & Args & Look & Clock);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)table_name)as[a|]eqn:Base in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)index_name)as[v|]eqn:Idx in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite Code,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
injection Look as <- <-;apply Bool.andb_true_iff in Shape as(_ & Scan);apply bool_decide_spec in Scan.
inversion Scan;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[tab ->]end.
match goal with H:snd (_,One)=shape_of v |- _=>destruct(shaped_one v(eq_sym H))as(i & ->)end.
exists tab,i;split;[exact Base|split;reflexivity].
Qed.

Lemma storage_item_call_words {F}(x:state 64 F) table_name index_name ls rt tab:
code x=guest_table ->has_word x table_name tab ->
Qz7e.entry_call x(strlit "htab_item")
[Var Local table_name;Var Local index_name](function_body guestFn_htab_item)ls rt ->
exists i,FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros Code Tab Call.
destruct(storage_item_local_parameters x table_name index_name ls rt Code Call)as(ptr & i & Ptr & Arg & Ord).
unfold has_word in Tab,Ptr;rewrite Tab in Ptr;injection Ptr as <-.
exists i;exact(conj Arg Ord).
Qed.
End Qz1665.

Module Qz1666.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1660 Qz165f Qz1661 Qz1662 Qz1663 Qz1665 Qz1664 Qz146a Qz1469 Qz9fd Qz9f7 Qz183 Qz15c Qz157 Qz67e Qz50 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.




Definition storage_row_selected {F}(s:state 64 F) outer ptr : Prop :=
let r:=table_arrays_at outer in
exists count index leaf,
leaf_table_slot s(table_address outer)24 count /\w2n index<w2n count /\
memory s(order_slot(array_order r)index)=Word leaf /\
memory s(node_field_word(array_nodes r)leaf(n2w 8))=Word ptr.
End Qz1666.

Module Qz1667.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz165f Qz146a Qz5f6 Qz34f Qz4d1 Qz46b Qz320 Qz2f4 Qz31f Qz50 Qz196 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.

Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Qz1660 Qz165f Qz1464 Qz661 Qz4be Qz1469.

Definition add_site:prog 64:=match storage_item_index with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ a _)))=>a|_=>Skip end.
Definition add_body:=function_body guestFn_add_storage_write.
Example add_site_checked:
origins_checked storage_write_entry no_origin(message_named(strlit "add_storage_write")) /\
excludes_site(disallowed_parent storage_write_entry no_origin)(fun _=>true)storage_outer_tail=true /\
storage_write_entry storage_outer_tail=false /\storage_write_entry add_body=true /\
route_sites(strlit "add_storage_write")=[add_site] /\
FLOOKUP guest_table(strlit "add_storage_write")=
Some([(strlit "addr",One);(strlit "slot",One);(strlit "idx",One);(strlit "new_value",Comb[One;One;One;One])],(add_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Theorem scoped_add_entry_caller {F} scope(initial s en:state 64 F):
excludes_site(disallowed_parent storage_write_entry no_origin)(fun _=>true)scope=true ->storage_write_entry scope=false ->
code initial=guest_table ->reached Qz1d.entry_call initial scope s ->
reached scope s add_body en ->
exists caller addr slot idx nv,
reached scope s add_site caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
has_word en(strlit "addr")addr /\has_word en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
FLOOKUP(locals en)(strlit "new_value")=Some nv /\shape_of nv=Comb[One;One;One;One] /\state_frame en=state_frame caller.
Proof.
intros Allowed Off Code Root At.
destruct add_site_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents scope s en add_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd (strlit "addr",One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[addr ->]end.
match goal with H:snd (strlit "slot",One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[slot ->]end.
match goal with H:snd (strlit "idx",One)=shape_of ix |- _=>destruct(shaped_one ix(eq_sym H))as[idx ->]end.
exists caller,addr,slot,idx,pv;split;[exact Site|split;[exact Addr|split;[exact Key|]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|reflexivity]]]]].
match goal with H:snd (strlit "new_value",_)=shape_of pv |- _=>exact(eq_sym H)end.
Qed.

Theorem add_entry_caller {F}(initial s en:state 64 F):
code initial=guest_table ->reached Qz1d.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s add_body en ->
exists caller addr slot idx nv,
reached storage_outer_tail s add_site caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
has_word en(strlit "addr")addr /\has_word en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
FLOOKUP(locals en)(strlit "new_value")=Some nv /\shape_of nv=Comb[One;One;One;One] /\state_frame en=state_frame caller.
Proof. exact(scoped_add_entry_caller storage_outer_tail initial s en (proj1(proj2 add_site_checked)) (proj1(proj2(proj2 add_site_checked)))). Qed.

Definition add_mark(p:prog 64):bool:=match p with Call _ f _=>bool_decide(f=strlit "add_storage_write")|_=>false end.
Definition add_route:=[binding_tail;seq_first;conditional_yes;binding_tail;declaration_tail;binding_tail;conditional_yes].
Example add_route_checked:
unique_route add_route add_mark storage_scan_body add_site /\scope_route add_route add_mark storage_outer_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma bind_child_locals {F}(s u:state 64 F) k sh f args q b key:
child_run(DecCall k sh f args q)s b u ->key<>k ->(forall bd ls rt,Qz7e.entry_call s f args bd ls rt ->b=bd ->False) ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
intros Run Nk NotBody;inversion Run;subst.
- exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>exact(NotBody _ _ _ E eq_refl)end.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.



(* The add call is reached only through the idx_start_storage site of the same item, with
   s2 and e unchanged. *)
Theorem scoped_add_site_from_index {F} scope(initial s caller:state 64 F):
scope_route add_route add_mark scope ->
code initial=guest_table ->reached Qz1d.entry_call initial scope s ->
reached scope s add_site caller ->
exists c,reached scope s storage_item_index c /\
FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals c)(strlit "s2") /\
FLOOKUP(locals caller)(strlit "e")=FLOOKUP(locals c)(strlit "e").
Proof.
intros SR Code Root Site.
pose proof(path_code _ _ Code _ _ Root)as C.
destruct add_route_checked as(UR & _).
destruct(recover_scoped_route _ _ _ _ _ _ _ _ UR SR Code Root Site)
as(x & At & b1 & u1 & D1 & R1 & b2 & u2 & D2 & R2 & b3 & u3 & D3 & R3 & b4 & u4 & D4 & R4 & b5 & u5 & D5 & R5 & b6 & u6 & D6 & R6 & b7 & u7 & D7 & R7 & Eb & Eu).
subst u7.
change(Some storage_item_seq=Some b1)in D1;injection D1 as <-.
change(Some storage_item_if=Some b2)in D2;injection D2 as <-.
change(Some storage_item_index=Some b3)in D3;injection D3 as <-.
assert(Site3:reached scope s storage_item_index u3)
by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact At|exact R1]|exact R2]|exact R3]).
exists u3;split;[exact Site3|].
pose proof(path_code _ _ C _ _ Site3)as C3.
lazymatch type of R4 with child_run ?p _ _ _=>pose(P4:=p)end.
vm_compute in D4;injection D4 as E4;subst b4.
vm_compute in D5;injection D5 as E5;subst b5.
vm_compute in D6;injection D6 as E6;subst b6.
vm_compute in D7;injection D7 as E7;subst b7.
assert(NotIdx:forall b ls rt vs,Qz7e.entry_call u3(strlit "idx_start_storage")vs b ls rt ->b=index_body).
{ intros b ls rt vs(vs' & _ & Look & _);unfold lookup_code in Look;rewrite C3 in Look.
destruct storage_index_caller_checked as(_ & _ & _ & _ & _ & Fn);rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _;reflexivity|discriminate Look]. }
assert(Sh4:exists sh args rem,storage_item_index=DecCall(strlit "pre_v")sh(strlit "idx_start_storage")args(Dec(strlit "post_v")(Comb[One;One;One;One])
(panLang.Load(Comb[One;One;One;One])(RField 2(Var Local(strlit "e"))))
(DecCall(strlit "eq2")One(strlit "u256_eq")[Var Local(strlit "pre_v");Var Local(strlit "post_v")]
(If(Cmp asm.Equal(Var Local(strlit "eq2"))(Const(n2w 0)))add_site rem)))).
{ do 3 eexists;vm_compute;reflexivity. }
destruct Sh4 as(sh & args & rem & E).
pose proof R4 as R4o;rewrite E in R4.
assert(K4:forall key,key<>strlit "pre_v" ->FLOOKUP(locals u4)key=FLOOKUP(locals u3)key).
{ intros key Nk;apply(bind_child_locals _ _ _ _ _ _ _ _ key R4 Nk).
intros bd ls rt En Eq;rewrite(NotIdx bd ls rt _ En)in Eq;vm_compute in Eq;discriminate Eq. }
assert(K5:forall key,key<>strlit "post_v" ->FLOOKUP(locals u5)key=FLOOKUP(locals u4)key).
{ intros key Nk;inversion R5;subst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(C5:code u5=guest_table).
{ assert(Site5:reached scope s _ u5)by(eapply reached_child;[eapply reached_child;[exact Site3|exact R4o]|exact R5]).
exact(path_code _ _ C _ _ Site5). }
assert(K6:forall key,key<>strlit "eq2" ->FLOOKUP(locals u6)key=FLOOKUP(locals u5)key).
{ intros key Nk;apply(bind_child_locals _ _ _ _ _ _ _ _ key R6 Nk).
intros bd ls rt(vs & _ & Look & _) Eq;unfold lookup_code in Look;rewrite C5 in Look.
destruct(FLOOKUP guest_table(strlit "u256_eq"))as[[ps[bd' sh']]|]eqn:L in Look;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as Ebd _ _|discriminate Look].
vm_compute in L;injection L as _ Ebd' _;subst;vm_compute in Eq;discriminate Eq. }
assert(K7:caller=u6)by(inversion R7;subst;reflexivity).
rewrite K7.
split;[rewrite K6,K5,K4 by discriminate;reflexivity|rewrite K6,K5,K4 by discriminate;reflexivity].
Qed.






Definition remove_site:prog 64:=match storage_item_index with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ _ b)))=>b|_=>Skip end.
Definition remove_body:=function_body guestFn_remove_storage_write.
Definition remove_entry(p:prog 64):=match p with
|DecCall _ _ f _(Seq _(Dec k _ _ _))=>bool_decide(f=strlit "htab_get" /\k=strlit "t")|_=>false end.
Example remove_site_checked:
origins_checked remove_entry no_origin(message_named(strlit "remove_storage_write")) /\
excludes_site(disallowed_parent remove_entry no_origin)(fun _=>true)storage_outer_tail=true /\
remove_entry storage_outer_tail=false /\remove_entry remove_body=true /\
route_sites(strlit "remove_storage_write")=[remove_site] /\
FLOOKUP guest_table(strlit "remove_storage_write")=
Some([(strlit "addr",One);(strlit "slot",One);(strlit "idx",One)],(remove_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem remove_entry_caller {F}(initial s en:state 64 F):
code initial=guest_table ->reached Qz1d.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s remove_body en ->
exists caller addr slot idx,
reached storage_outer_tail s remove_site caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
has_word en(strlit "addr")addr /\has_word en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
state_frame en=state_frame caller.
Proof.
intros Code Root At.
destruct remove_site_checked as((Decl & Parents) & Allowed & Off & Mark & Only & Fn).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents storage_outer_tail s en remove_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "remove_storage_write")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "remove_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "remove_storage_write"=strlit "remove_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd (strlit "addr",One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[addr ->]end.
match goal with H:snd (strlit "slot",One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[slot ->]end.
match goal with H:snd (strlit "idx",One)=shape_of ix |- _=>destruct(shaped_one ix(eq_sym H))as[idx ->]end.
exists caller,addr,slot,idx;split;[exact Site|split;[exact Addr|split;[exact Key|]]].
split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Qz1667.

Module Qz1668.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Import Qz13e6 Qz149e.
Section Separated.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Fit:w2n buf+64<=dimword 64.
Hypothesis Away:(w2n a+8<=w2n buf \/w2n buf+64<=w2n a).
Hypothesis Writers:forall f (vs:list(panSem.v 64)) body ls rt en u val,
(Qz13e6.index_pre_reader f \/f=strlit "htab_set") ->lookup_code guest_table f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(index_record_alloc storage)u ->
exists hp,heap_ptr_at u hp /\w2n a+8<=w2n hp<=w2n heap_limit.
Local Abbreviation pending := (pending_index root start a buf).






End Separated.
End Qz1668.

Module Qz1669.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

(* The cells the bal_idx_stor setter must keep: the protected storage regions and the accounts table. *)
Definition index_owns rows(R X:word 64->N->Prop)acc ks ns ord half(b:word 64)n:=
prot_regions rows R X b n \/table_segment acc ks ns ord(2*half)24 b n.




(* The joint layout at an idx_start_storage entry gives the index setter's ownership facts. *)



(* After the index step, the joint layout holds again with the relocated index instance. *)



(* idx_start_storage keeps the joint layout at a system-reached entry. Its premises are the joint
   witnesses at the entry, and the read-row and witness-cache premises of storage_index_cached_live
   for the index ownership index_owns. *)



(* Seeding the joint layout: the storage frame witnesses and a live index instance apart from the
   protected cells (index_owns) and the key buffer. *)
End Qz1669.

Module Qz166a.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668 Qz1669.
Import Qzd61 Qzd62.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition empty_rows:word 64->table_instance->Prop:=fun _ _=>False.
Definition out_region(out b:word 64)(n:N):=b=out /\n=96.

Lemma layout_segment_span {F}(s:state 64 F)tab ks ns ord pos size stride cap c k:
insertion_table_layout s tab ks ns ord pos size stride cap ->table_segment tab ks ns ord cap stride c k ->
w2n tab<=w2n c /\w2n c+k<=w2n ord+(cap+1)*8.
Proof.
intros((TR & NR & OR) & K & KR & _)Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

(* The empty storage group at the bal_init exit: no storage tables, the 96-byte output region as
   the only storage region, X older than bal_init and apart from it. *)
Lemma empty_xgroup_inv {F} X(t:state 64 F)stop out:
heap_ptr_at t stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->88<=w2n out ->w2n out+96<=w2n stop ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n stop /\segment_apart b n out 96) ->
xgroup_inv X t t stop empty_rows(out_region out)out.
Proof.
intros H Al Lim Lo Hi XB.
split;[split;[split;[intros rec r[]|intros rec r rec' r' []]|split]|].
- intros b n Xb;destruct(XB b n Xb)as(B1 & B2 & B3 & B4);split;[exact B1|split;[exact B2|split;[exact B3|split]]].
+ intros b' n'(-> & ->);exact B4.
+ intros rec r[].
- intros b n a _ _;reflexivity.
- split;[intros b n(-> & ->);lia|split;[intros l d u c(_ & Bad);discriminate Bad|split;[|split;[intros l(_ & Bad);discriminate Bad|]]]].
+ intros b n b' n'(-> & ->)(-> & ->);left;split;reflexivity.
+ split;[split;reflexivity|split;[exact H|split;[exact Al|exact Lim]]].
Qed.

(* The joint storage/index layout with an empty storage group at any state where the bal_init
   tables are still as installed (initialized_builder_tables from lo, key buffer buf below the heap):
   the accounts table, the storage index and the key buffer are laid out in that order above lo,
   apart from the output region and X, which are older. *)



(* bal_init gives that layout at its exit. *)



(* The same layout at a state with the lead's prepared block tables (e.g. the first system
   transaction's entry), for an output region and X older than the block arena bound. *)
End Qz166a.

Module Qz166b.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668 Qz1669.
Import Qzd61 Qzd62 Qz166a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition no_regions(b:word 64)(n:N):Prop:=False.

(* The joint layout before the system output packet exists: no storage tables and no storage
   regions; the accounts table, bal_idx_stor and X all end at or below the floor, the index is
   apart from the protected cells and the key buffer. *)



(* Seeding at a state where the bal_init tables are intact, with X older than them. *)



(* The packet-free layout survives any step that keeps the bal globals, the memory domain and
   byte order, the cells of the accounts and index tables, and an aligned heap no lower. *)



(* Once the packet is allocated at or above the floor and below the heap, the full joint layout
   holds with the packet as the only storage region. *)
End Qz166b.

Module Qz166c.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668 Qz1669.
Import Qzd61 Qzd62 Qz166a.
Import Qz166b Qz45a Qz1551 Qz1c5 Qz1bf Qz1c2 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* pre_joint with the table segments also bounded below by lo: then only the slab [lo,floor)
   needs to be kept between the seed and the system packet. *)
Definition slab_joint {F}(X:word 64->N->Prop)(buf lo floor:word 64)(st:state 64 F):=
exists heap acc ks ns ord half ix,heap_ptr_at st heap /\aligned 3 heap /\w2n floor<=w2n heap /\w2n heap<=w2n heap_limit /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n floor) /\
FLOOKUP(globals st)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc /\
accounts_at st heap acc(prot_regions empty_rows no_regions X)(acc_vals empty_rows)ks ns ord half /\
(forall c k,table_segment acc ks ns ord(2*half)24 c k ->w2n lo<=w2n c /\w2n c+k<=w2n floor) /\
FLOOKUP(globals st)(builder_index_name true)=Some(ValWord(table_address ix)) /\table_bytes ix=60 /\
instance_ready st heap ix /\(forall c k,instance_segments ix c k ->w2n lo<=w2n c /\w2n c+k<=w2n floor) /\
apart_from(with_builder_buffer(index_owns empty_rows no_regions X acc ks ns ord half)buf)ix.




Theorem slab_joint_at {F}(t:state 64 F)lo buf stop X:
initialized_builder_tables t lo buf builder_rows ->sourceBase<=w2n lo ->
heap_ptr_at t stop ->aligned 3 stop ->w2n buf+64<=w2n stop ->w2n stop<=w2n heap_limit ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n lo) ->
slab_joint X buf lo buf t.
Proof.
intros Init Low Ptr At BH Top XB.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1 & GA & R1 & E1 & stop2 & _ & R2 & _ & stop3 & GI & R3 & E3 & Last).
destruct E1 as(ks & ns & ord & half & Lay & Hd & Em & Mn & Ak & An & Ao & End & _).
assert(Older:forall b n,prot_regions empty_rows no_regions X b n ->w2n b+n<=w2n lo).
{ intros b n[[]|[Xb|(rec & r & [] & _)]];destruct(XB b n Xb)as(_ & _ & B3);exact B3. }
assert(AT:accounts_at t stop lo(prot_regions empty_rows no_regions X)(acc_vals empty_rows)ks ns ord half).
{ left;split;[exact Lay|split;[exact Hd|split;[exact Em|split;[exact Mn|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
apply separated_from_parts;intros b n O c k A.
destruct(layout_segment_span t lo ks ns ord _ 20 24 _ c k Lay A)as(A1 & A2).
pose proof(Older b n O);unfold segment_apart;lia. }
destruct E3 as(ks' & ns' & ord' & half' & Lay' & Hd' & Em' & Mn' & Ak' & An' & Ao' & End' & _).
set(ix:=Build_table_instance stop2 60 8(Build_table_arrays ks' ns' ord' half')).
assert(Ready:instance_ready t stop ix).
{ split;[cbn;unfold sourceBase in *;lia|split;[left;right;right;right;reflexivity|split;[cbn;lia|]]].
refine(conj Mn'(conj Ak'(conj An'(conj Ao'(conj _(or_introl(conj Lay'(conj Hd' Em')))))))).
change(w2n ord'+(2*half'+1)*8<=w2n stop);lia. }
assert(IxSpan:forall c k,instance_segments ix c k ->w2n stop2<=w2n c /\w2n c+k<=w2n stop3).
{ intros c k S;destruct(layout_segment_span t stop2 ks' ns' ord'(n2w 0)60 64(2*half')c k Lay' S)as(S1 & S2);split;[exact S1|lia]. }
exists stop,lo,ks,ns,ord,half,ix.
split;[exact Ptr|split;[exact At|split;[lia|split;[exact Top|split]]]].
{ intros b n Xb;destruct(XB b n Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]]. }
split;[exact GA|split;[exact Low|split;[exact AT|split]]].
{ intros c k A;destruct(layout_segment_span t lo ks ns ord _ 20 24 _ c k Lay A)as(A1 & A2);split;lia. }
split;[exact GI|split;[reflexivity|split;[exact Ready|split]]].
{ intros c k S;destruct(IxSpan c k S)as(S1 & S2);split;lia. }
intros b n c k[[P|A]|(-> & ->)]S;destruct(IxSpan c k S)as(S1 & S2);unfold segment_apart.
- pose proof(Older b n P);lia.
- destruct(layout_segment_span t lo ks ns ord _ 20 24 _ b n Lay A)as(A1 & A2);lia.
- lia.
Qed.

(* Only the slab [lo,floor) has to be kept. *)
Theorem slab_joint_frame {F} X buf lo floor(s t:state 64 F):
slab_joint X buf lo floor s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall hp,heap_ptr_at s hp ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) ->
(forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
slab_joint X buf lo floor t.
Proof.
intros(heap & acc & ks & ns & ord & half & ix & H & Al & FH & Lim & XB & GA & Base & AT & ASpan & GI & W & Ready & ISpan & Sep)
Dom Be KA KI Heap Keep.
destruct(Heap heap H)as(stop & Ht & At & (Grow & Top)).
exists stop,acc,ks,ns,ord,half,ix;split;[exact Ht|split;[exact At|split;[lia|split;[exact Top|split;[exact XB|]]]]].
split;[rewrite KA;exact GA|split;[exact Base|split;[|split;[exact ASpan|split;[rewrite KI;exact GI|split;[exact W|split;[|split;[exact ISpan|exact Sep]]]]]]]].
- apply(accounts_at_frame s t heap stop acc _ _ _ _ ks ns ord half AT Grow Dom Be);[| |intros v V;exact V].
+ intros c k a A Cell;destruct(ASpan c k A)as(A1 & A2);apply Keep;unfold contained_word in Cell;lia.
+ destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sp)|(pos & next & Sp & _)];exact Sp.
- apply(joint_ready_frame s t heap stop ix Ready Grow Dom Be).
intros c k a S Cell;destruct(ISpan c k S)as(S1 & S2);apply Keep;unfold contained_word in Cell;lia.
Qed.

(* The driver keeps the slab when each finish and dispatch step does. *)
End Qz166c.

Module Qz166d.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668 Qz1669.
Import Qzd61 Qzd62 Qz166a.
Import Qz166b Qz45a Qz1551 Qz1c5 Qz1bf Qz1c2 Qz1c6.
Import Qz166c Qz996.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Slab equality between two states. *)
Definition slab_kept {F}(lo floor:word 64)(s t:state 64 F):=
forall a:word 64,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a.

Lemma slab_kept_trans {F} lo floor(s u t:state 64 F):slab_kept lo floor s u ->slab_kept lo floor u t ->slab_kept lo floor s t.
Proof. intros A B a L R;rewrite(B a L R);exact(A a L R). Qed.



(* The three frame shapes of the catalog chain each keep the slab. *)







(* bal_idx_stor and bal_accounts are assigned only by bal_init; the system transaction keeps them. *)
Example system_keeps_builder_globals:
forallb(Qz2f5.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name true)after_builder_name(function_body guestFn_process_unchecked_system_transaction)=true /\
keeps_key(strlit "bal_accounts")after_builder_name(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma system_reached_builder_globals {F}(first u:state 64 F)p:
code first=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)first p u ->
FLOOKUP(globals u)(builder_index_name true)=FLOOKUP(globals first)(builder_index_name true) /\
FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals first)(strlit "bal_accounts").
Proof.
intros C At;destruct system_keeps_builder_globals as(E & KI & KA);destruct accounts_key_preserved as(EA & _).
split;[exact(proj2(reached_keeps_key _ _ E _ _ _ _ C KI At))|exact(proj2(reached_keeps_key _ _ EA _ _ _ _ C KA At))].
Qed.
End Qz166d.

Module Qz166e.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668 Qz1669.
Import Qzd61 Qzd62 Qz166a.
Import Qz166b Qz45a Qz1551 Qz1c5 Qz1bf Qz1c2 Qz1c6.
Import Qz166c Qz996.

Import option.

Import Qz166d Qz19f Qzb Qz23 Qz20 Qz32 Qz27 Qz34 Qz13 Qz8 Qza Qz9.
Import Qz2a Qz3f Qz40 Qz62 Qz42 Qz6b Qz6e Qz41 Qz47 Qz4e Qz322 Qz34e.
Import Qz34f Qz469 Qz46a Qz2c9 Qz4ba Qz2cd Qz4d4 Qz4bb Qz2c7 Qz4d5 Qz199 Qz4d3.
Import Qzae8 Qz73d Qzaeb Qzaec Qz241 Qz243 Qz38d Qz38e Qz38c Qz96 Qz18d.
Import Qz18c Qz390 Qz393 Qz395 Qz391 Qz396 Qz397 Qz398 Qz399 Qz39a Qz39c Qz39e.
Import Qz39d Qz18f Qz5cf Qz6ac Qz5d4 Qz5df Qz5d3 Qz5e2 Qz74c Qz78e Qz3dc.
Import Qz5f4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A store at a fixed offset from a local base keeps every word below the base, the locals and
   the globals. *)
Lemma store_below {F}(s t:state 64 F)e v key off base r:
mapped s ->fixed_offset key e=Some off ->has_word s key base ->w2n base+off<dimword 64 ->
evaluate(Store e v,s)=(r,t) ->
locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
intros M Addr K Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(fixed_address _ _ _ _ _ Addr K)in E.
destruct(eval s v);[|injection E as _ <-;auto 8].
cbn[ValWord]in E;rewrite(proj2 M)in E;destruct(mem_stores _ _ _ _)as[m|]eqn:W;[|injection E as _ <-;auto 8].
injection E as _ <-;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]]].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W).
Qed.

Definition setup_from_te:=match function_body guestFn_process_unchecked_system_transaction with
|Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.



Definition floor_checks p:=check_marks [] p=true /\writes_other_heap p=true /\excludes_site mem_init_mark after_memory_init p=true.
Example te_new_floor:floor_checks(function_body guestFn_te_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example msg_new_floor:floor_checks(function_body guestFn_msg_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example htab_new_floor:floor_checks(function_body guestFn_htab_new).
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Walk.
Context {F:Type}(x:state 64 F)(lo floor:word 64).
Hypothesis Lo88:88<=w2n lo.

Definition setup_inv(st:state 64 F):=mapped st /\be st=be x /\slab_kept lo floor x st /\allocated_through(w2n floor)(globals st).

Lemma inv_store st u e v key off base r:
setup_inv st ->fixed_offset key e=Some off ->has_word st key base ->w2n floor<=w2n base ->w2n base+off<dimword 64 ->
evaluate(Store e v,st)=(r,u) ->setup_inv u /\locals u=locals st.
Proof.
intros(M & B & Sl & H)Addr K Fl Room Run.
destruct(store_below st u e v key off base r M Addr K Room Run)as(L & G & D & Be & C & Keep).
split;[|exact L].
split;[split;[rewrite C;exact(proj1 M)|rewrite D;exact(proj2 M)]|split;[rewrite Be;exact B|split;[|rewrite G;exact H]]].
intros a A1 A2;rewrite Keep by lia;exact(Sl a A1 A2).
Qed.

(* A te_new / msg_new / htab_new call keeps the invariant; its result lies at or above the floor. *)
Lemma inv_alloc st body ls mid ret:
setup_inv st ->List.In body[function_body guestFn_te_new;function_body guestFn_msg_new;function_body guestFn_htab_new] ->
evaluate(body,set_locals ls(dec_clock st))=(Some(panSem.Return ret),mid) ->
setup_inv mid /\(List.In body[function_body guestFn_te_new;function_body guestFn_msg_new] ->exists m,ret=ValWord m /\w2n floor<=w2n m /\w2n m<=w2n heap_limit).
Proof.
intros(M & B & Sl & (h & Hh & Lo & Hi))In Run.
set(en:=set_locals ls(dec_clock st))in *.
assert(Ce:code en=guest_table)by exact(proj1 M).
assert(Floor:allocated_through(w2n floor)(globals mid)).
{ assert(Chk:floor_checks body)by(destruct In as[<-|[<-|[<-|[]]]];[exact te_new_floor|exact msg_new_floor|exact htab_new_floor]).
destruct Chk as(A1 & A2 & A3).
exact(returning_marked_heap_floor _ en mid _ ret Ce A1 A2 A3(ex_intro _ h(conj Hh(conj Lo Hi)))Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Cm:code mid=guest_table)by exact(proj1(mapped_preserved _ _ _ _ Run M)).
assert(Below:forall a,w2n a+8<=w2n h ->memory mid a=memory en a).
{ pose proof(w2n_lt heap_limit)as HL;change(w2n heap_limit)with 2952790016 in Hi.
destruct In as[<-|[<-|[<-|[]]]].
- destruct(new_environment_heap_prefix en mid ret Ce Run)as(m & Hm & _ & K).
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- destruct(new_message_heap_prefix en mid ret Ce Run)as(m & Hm & _ & K).
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- exact(constructor_heap_prefix en mid h ret M Hh ltac:(change(w2n heap_limit)with 2952790016;lia) Run). }
split.
- split;[exact(mapped_preserved _ _ _ _ Run M)|split;[rewrite Be;exact B|split;[|exact Floor]]].
intros a A1 A2;rewrite(Below a ltac:(lia));exact(Sl a A1 A2).
- intros Two;clear In.
destruct Two as[<-|[<-|[]]].
+ destruct(new_environment_heap_prefix en mid ret Ce Run)as(m & Hm & -> & _);exists m;split;[reflexivity|].
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-;exact(conj Lo Hi).
+ destruct(new_message_heap_prefix en mid ret Ce Run)as(m & Hm & -> & _);exists m;split;[reflexivity|].
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-;exact(conj Lo Hi).
Qed.
End Walk.

Ltac carry_store st u Lu:=
repeat match goal with H:has_word st ?k ?b |- _ =>
let H':=fresh "W" in assert(H':has_word u k b)by(unfold has_word in *;rewrite Lu;exact H);clear H end.
Ltac carry_bind st pre key:=
repeat match goal with H:has_word st ?k ?b |- _ =>
let H':=fresh "W" in
assert(H':has_word pre k b)by(unfold pre,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[Bad|_];[discriminate Bad|exact H]);clear H end.

Ltac setup_step x lo floor Lo88:=
lazymatch goal with
| Run:evaluate(Seq(Store(Op asm.Add[Var Local ?k;panLang.Const ?w])?v)?q,?st)=_,At:reached _ _ _ ?st,I:setup_inv x lo floor ?st |- _=>
let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in let Iu:=fresh "I" in let Lu:=fresh "Lu" in
destruct(returning_sequence(Store(Op asm.Add[Var Local k;panLang.Const w])v)q st _ _ eq_refl Run)as(u & S & T);
lazymatch goal with K:has_word st k ?base,B:w2n floor<=w2n ?base /\w2n ?base<=w2n heap_limit |- _=>
destruct(inv_store x lo floor Lo88 st u(Op asm.Add[Var Local k;panLang.Const w])v k(w2n w)base None I eq_refl K(proj1 B)
ltac:(pose proof(proj2 B);change(w2n heap_limit)with 2952790016 in *;rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia)S)as(Iu & Lu) end;
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';
carry_store st u Lu;clear I At Run S;rename Iu into I;rename At' into At;rename T into Run
| Run:evaluate(Seq panLang.Skip ?q,?st)=_,At:reached _ _ _ ?st |- _=>
let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in
destruct(returning_sequence panLang.Skip q st _ _ eq_refl Run)as(u & S & T);
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';
rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as <-;
clear At Run;rename At' into At;rename T into Run
| Run:evaluate(DecCall ?k _ ?f _ ?q,?st)=_,At:reached _ _ _ ?st,I:setup_inv x lo floor ?st,Fy:state_frame _=state_frame _ |- _=>
lazymatch f with strlit "process_message_call"=>fail | _=>idtac end;
let vs:=fresh "vs" in let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in
let mid:=fresh "mid" in let last:=fresh "last" in
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl);
rewrite(proj1(proj1 I))in Look;
first[lookup_merge_table_body Look(function_body guestFn_te_new)|lookup_merge_table_body Look(function_body guestFn_msg_new)|
lookup_merge_table_body Look(function_body guestFn_htab_new)];
let bd:=lazymatch type of Get with evaluate(?bd,_)=_=>bd end in
assert(InB:List.In bd[function_body guestFn_te_new;function_body guestFn_msg_new;function_body guestFn_htab_new])by(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]);
destruct(inv_alloc x lo floor Lo88 st bd ls mid v I InB Get)as(Imid & Res);clear InB;
let pre:=fresh "pre" in
lazymatch type of Tail with evaluate(_,?pre0)=_=>set(pre:=pre0)in * end;
assert(Ipre:setup_inv x lo floor pre)by exact Imid;
carry_bind st pre k;
first[let mm:=fresh "mm" in destruct(Res ltac:(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]))as(mm & -> & Fl & Hl);
let Kn:=fresh "W" in assert(Kn:has_word pre k mm)by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity]);
let Bn:=fresh "B" in assert(Bn:w2n floor<=w2n mm /\w2n mm<=w2n heap_limit)by exact(conj Fl Hl);clear Fl Hl|idtac];
pose proof(eq_trans Fy Exit)as Fy';
clear I Imid Res At Run Fy Exit Get Enter Look Args Cl;repeat match goal with H:FLOOKUP guest_table _=Some _ |- _=>clear H end;repeat match goal with p:list(decname*shape) |- _=>clear p end;repeat match goal with h:shape |- _=>clear h end;rename Ipre into I;rename Post into At;rename Tail into Run;rename Fy' into Fy
end.
(* From the te_new binding to the out:=process_message_call binding, the slab is kept and the
   heap stays above the floor. *)
Theorem setup_slab {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->setup_inv x lo floor x ->
evaluate(setup_from_te,x)=(Some(panSem.Return rv),y) ->
exists c q z,q=system_out_bind /\reached setup_from_te x q c /\setup_inv x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z.
Proof.
intros Lo88 I Run.
pose proof(reached_root setup_from_te x)as At.
assert(Fy:state_frame y=state_frame y)by reflexivity.
unfold setup_from_te in At,Run;cbn[function_body guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:setup_inv x lo floor ?c,Fy:state_frame y=state_frame ?zz |- _=>
exists c,q,zz;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|exact Fy]]]] end.
Qed.
End Qz166e.

Module Qz166f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz2ff Qz88a Qz6b0 Qz889 Qz6b1 Qz6b3 Qz8c.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f []=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(excluded_entry fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(excluded_entry fresh_tx_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach fresh_tx_site init_only fresh_tx_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Theorem fresh_tx_publishes_heap_base {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,heap_ptr_at s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[exact Ptr|split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.
End Qz166f.

Module Qz1670.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668 Qz1669.
Import Qzd61 Qzd62 Qz166a.
Import Qz166b Qz45a Qz1551 Qz1c5 Qz1bf Qz1c2 Qz1c6.
Import Qz166c Qz996.

Import option.

Import Qz166d Qz19f Qzb Qz23 Qz20 Qz32 Qz27 Qz34 Qz13 Qz8 Qza Qz9.
Import Qz2a Qz3f Qz40 Qz62 Qz42 Qz6b Qz6e Qz41 Qz47 Qz4e Qz322 Qz34e.
Import Qz34f Qz469 Qz46a Qz2c9 Qz4ba Qz2cd Qz4d4 Qz4bb Qz2c7 Qz4d5 Qz199 Qz4d3.
Import Qzae8 Qz73d Qzaeb Qzaec Qz241 Qz243 Qz38d Qz38e Qz38c Qz96 Qz18d.
Import Qz18c Qz390 Qz393 Qz395 Qz391 Qz396 Qz397 Qz398 Qz399 Qz39a Qz39c Qz39e.
Import Qz39d Qz18f Qz5cf Qz6ac Qz5d4 Qz5df Qz5d3 Qz5e2 Qz74c Qz78e Qz3dc.
Import Qz5f4.
Import Qz166e Qz88a Qz166f.
Import Qz998 Qz999 Qzae4 Qzae5 Qzae6 Qzcf8 Qzcfc Qzcff.
Import Qzd69 Qzcfd Qz464 Qza12 Qzcfe Qzd0a Qzd04 Qze6d Qzb06.
Import Qze6e Qzdf9 Qze6f Qze70 Qz1134.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* After state_fresh_tx, the block/transaction tables are separated from the whole builder arena
   [builder,tx), where builder is the base of the bal_init tables (from prepared_block_tables). *)
Theorem fresh_arena_tables {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables s bs pl rows n bo arr ->
exists builder buf tx log,initialized_builder_tables s builder buf builder_rows /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\w2n arr+128<=w2n builder /\w2n buf+64<=w2n tx /\
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderArena builder).
Proof.
intros M Base At Prior Saved Cut Run B0 Bs (hp & log & builder & buf & old & H & J & Buf & Builders & ArrBuilder & Space & Bind & Group & Unique & Bounds).
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists builder,buf,hp,log;split;[exact Builders|split;[exact Buf|split;[exact ArrBuilder|split;[exact Space|]]]].
exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[rewrite Bg;exact Bs|split;[exact T|]]]]]]].
split;[apply(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bind)|split;[exact Slots|]].
split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Group Unique ltac:(lia) Layout)|].
split.
- apply(extend_by_transaction s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
- intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.

(* get_code keeps the slab: the builder arena region of the active tables contains it, and it lies
   above the storage-key buffer. *)
Theorem get_code_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(lo floor:word 64):
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderArena builder) ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
w2n key+64<=w2n builder ->w2n builder<=w2n lo ->w2n floor<=w2n tx ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->slab_kept lo floor s t.
Proof.
intros key M G K KLo KHi KB BL FT Run a A1 A2;subst key.
apply(active_code_region_operand s t bs pl rows n bo arr tx log(BuilderArena builder)ret a M G K KLo KHi Run builder(w2n tx-w2n builder)).
- unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity.
- unfold contained_word;lia.
- right;lia.
Qed.
End Qz1670.

Module Qz1671.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668 Qz1669.
Import Qzd61 Qzd62 Qz166a.
Import Qz166b Qz45a Qz1551 Qz1c5 Qz1bf Qz1c2 Qz1c6.
Import Qz166c Qz996.

Import option.

Import Qz166d Qz19f Qzb Qz23 Qz20 Qz32 Qz27 Qz34 Qz13 Qz8 Qza Qz9.
Import Qz2a Qz3f Qz40 Qz62 Qz42 Qz6b Qz6e Qz41 Qz47 Qz4e Qz322 Qz34e.
Import Qz34f Qz469 Qz46a Qz2c9 Qz4ba Qz2cd Qz4d4 Qz4bb Qz2c7 Qz4d5 Qz199 Qz4d3.
Import Qzae8 Qz73d Qzaeb Qzaec Qz241 Qz243 Qz38d Qz38e Qz38c Qz96 Qz18d.
Import Qz18c Qz390 Qz393 Qz395 Qz391 Qz396 Qz397 Qz398 Qz399 Qz39a Qz39c Qz39e.
Import Qz39d Qz18f Qz5cf Qz6ac Qz5d4 Qz5df Qz5d3 Qz5e2 Qz74c Qz78e Qz3dc.
Import Qz5f4.
Import Qz166e Qz88a Qz166f.
Import Qz998 Qz999 Qzae4 Qzae5 Qzae6 Qzcf8 Qzcfc Qzcff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* The three named fragment obligations of the first-beacon slab path. *)
Definition slab_step_ok {F}(root:prog 64)(start base:state 64 F)lo floor(p:prog 64):=
forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->setup_inv base lo floor s ->setup_inv base lo floor t.
Definition slab_callee_ok {F}(root:prog 64)(start base:state 64 F)lo floor f:=
forall(vs:list(panSem.v 64))b ls rt e z v,lookup_code guest_table f vs=Some(b,(ls,rt)) ->reached root start b e ->
evaluate(b,e)=(Some(panSem.Return v),z) ->setup_inv base lo floor e ->setup_inv base lo floor z.

Lemma setup_inv_frame {F}(base s t:state 64 F)lo floor:state_frame t=state_frame s ->setup_inv base lo floor s ->setup_inv base lo floor t.
Proof.
intros Fr(M & B & Sl & H);split;[|split;[|split]].
- split;[change(code(state_frame t)=guest_table);rewrite Fr;exact(proj1 M)|change(memaddrs(state_frame t)=ordinaryDomain);rewrite Fr;exact(proj2 M)].
- change(be(state_frame t)=be base);rewrite Fr;exact B.
- intros a A1 A2;change(memory(state_frame t)a=memory base a);rewrite Fr;exact(Sl a A1 A2).
- change(allocated_through(w2n floor)(globals(state_frame t)));rewrite Fr;exact H.
Qed.
Lemma setup_inv_rebase {F}(base mid s:state 64 F)lo floor:setup_inv base lo floor mid ->setup_inv mid lo floor s ->setup_inv base lo floor s.
Proof.
intros(_ & B1 & S1 & _)(M & B2 & S2 & H);split;[exact M|split;[congruence|split;[|exact H]]].
intros a A1 A2;rewrite(S2 a A1 A2);exact(S1 a A1 A2).
Qed.
Lemma setup_inv_base {F}(s:state 64 F)lo floor base:setup_inv base lo floor s ->setup_inv s lo floor s.
Proof. intros(M & _ & _ & H);split;[exact M|split;[reflexivity|split;[intros a _ _;reflexivity|exact H]]]. Qed.

(* From the system transaction entry to system_incorporate_then_mark, the slab is kept, given
   the state_fresh_tx step, the ext_code_of callee and the process_message_call callee. *)



Example fresh_tx_floor:floor_checks(function_body guestFn_state_fresh_tx).
Proof. vm_compute;repeat split;reflexivity. Qed.

(* (O1a) discharged: state_fresh_tx keeps the slab (older words below its entry heap) and the
   heap floor. *)
Theorem fresh_tx_slab_ok {F}(start first:state 64 F)lower lo floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start sys_body first ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall s,reached sys_body first fresh_tx_call s ->lower<=clock s) ->88<=w2n lo ->
slab_step_ok sys_body first first lo floor fresh_tx_call.
Proof.
intros M Base Root U P Time Lo88 s t At Run I.
pose proof I as(Ms & B & Sl & (h & Hh & FlH & HiH)).
destruct(fresh_call_block_frame start s t lower M Base(reached_trans _ _ _ _ _ _ Root At)U P(Time s At)Run)
as(base & Hb & _ & (_ & Dom & Be & Older)).
unfold heap_ptr_at in Hb;rewrite Hh in Hb;injection Hb as <-.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & ret & u & Entry & Body & Fr & _).
pose proof Entry as(vs & _ & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct fresh_tx_floor as(C1 & C2 & C3).
change(evaluate(function_body guestFn_state_fresh_tx,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u))in Body.
pose proof(returning_marked_heap_floor(function_body guestFn_state_fresh_tx)(set_locals ls(dec_clock s))u _ ret(proj1 Ms)C1 C2 C3(ex_intro _ h(conj Hh(conj FlH HiH)))Body)as Hu.
split;[|split;[rewrite Be;exact B|split]].
- split;[change(code(state_frame t)=guest_table);rewrite Fr;exact(proj1(mapped_preserved _ _ _ _ Body Ms))|rewrite Dom;exact(proj2 Ms)].
- intros a A1 A2;rewrite(Older a ltac:(lia)ltac:(lia));exact(Sl a A1 A2).
- change(allocated_through(w2n floor)(globals(state_frame t)));rewrite Fr;exact Hu.
Qed.
End Qz1671.

Module Qz1672.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1568 Qz1134 Qz1521 Qz14f3 Qz14d5 Qzced Qz99a Qz99b Qz6b7 Qz2f5 Qzcef Qz147d Qzd56 Qz1569 Qz46b Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qzcfa Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Import Qzd66 Qzd64 Qzd63 Qz67b.
Import Qzd82 Qz889 Qz6b5 Qz6b0 Qzc30.
Import Qzde9 Qzea7 Qzf31 Qz166d Qz1670.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qz1560 Qz8c Qzdb Qz9fd Qz183 Qz66d Qz7 Qz159b Qza15 Qzb33 Qz46 Qzb34.
Import Qzb1e Qz191 Qz5f9 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz40a.
Import Qz5d9 Qz5db ProtectedGlobal Qz5f6 Qz2f4 Qz99c Qz46c Qz5f2 Qz9b3 Qz1a2 Qz51 Qz7f.
Import Qz516 Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f.
Import Qz316 Qz43a Qz9cc Qz6af Qz6b1 Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681.
Import Qz9c4 Qz63 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37.
Import Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qz31c Qzc6d Qzc76.
Import Qzc77 Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2.
Import Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzcda Qzd5f Qzd54 Qzd57 Qzc2d.
Import Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d Qz31a Qz319.
Import Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6.
Import Qz60 Qz159c Qz156a Qz159d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

(* Builder-generic twins of the catalog account frames: the same read-mark, block lookup and
   empty-account steps, carrying only the active block/transaction tables so that the system
   entry (arena builder, no catalog yet) can use them. *)
Section ArenaAccount.
Context (bs pl rows count bo arr tx log:word64)(builder:builder_region).
Local Definition act {F}(s:state 64 F):=active_block_transaction_tables s bs pl rows count bo arr tx log builder.
Local Abbreviation owns:=(plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).

Lemma act_frame {F}(s t:state 64 F):state_frame t=state_frame s ->act s ->act t.
Proof.
intros Fr G;change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Fr;exact G.
Qed.

Theorem arena_read_mark {F}(s t:state 64 F)(block:bool) addr:
mapped s ->act s ->96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
act t /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M Group Lo Near Addr Run.
set(row:=if block then account_index_table else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[account_index_table] else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,leaf_table_slot s base(record_offset row)(table_address r)).
{ destruct block;cbn[base specs]in *.
- destruct(row_binding_member s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(row_binding_member s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address r))).
{ destruct block;cbn[kind base row]in *.
- exact(withdrawal_field_value s "bs" bs 72 (table_address r) Bs Slot).
- exact(withdrawal_field_value s "ts" tx 8 (table_address r) Ts Slot). }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ge:active_block_transaction_tables en bs pl rows count bo arr tx log builder)by(exact Group).
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows count log bo arr builder tx addr 20 ltac:(lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set en last bs pl rows count bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|exact Keep].
Qed.

Theorem arena_optional_regions {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall b len a,owns b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->act s ->observe s ->96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->act en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->act t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->act x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->act y /\observe y).
{ intros x y block Map Tables SeenX Addr Mark.
destruct(arena_read_mark x y block addr Map Tables Lo Hi Addr Mark)as(New & Keep).
exact(conj New(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(act_frame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (act_frame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(act_frame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (act_frame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (act_frame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(act_frame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem arena_account_regions {F}(start s t:state 64 F) addr rv (observe:state 64 F->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
act s ->w2n sponge_frontier<=w2n bs ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall x y,(forall b len a,owns b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(function_body guestFn_get_account)s after_block_read en ->act en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last /\observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->act t /\observe t.
Proof.
intros M Base Site W Front Lo Hi A Preserve Seen Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:clock t<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ Ms Here)).
assert(Wit:forall u last r,reached opt en after_block_read u ->act u ->observe u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),last) ->clock z<=clock last ->act last /\observe last).
{ intros u last r At Au Ou Ev Tm;apply(Witness u last r(reached_trans _ _ _ _ _ _ Here At)Au Ou Ev);lia. }
destruct(arena_optional_regions en z addr v observe Preserve Me(act_frame s en eq_refl W)(Frames s en eq_refl Seen)Lo Hi eq_refl Wit Get)as(Z & SeenZ).
pose proof(act_frame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(act_frame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Qz1d.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof B as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _ & _ & _ & _ & _ & _ & Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base E Ptr Align High ltac:(lia) Call)as(top & Fr & _).
split.
- apply(act_frame mid t Result);exact(frame_block_tables b mid bs pl rows count bo arr tx log builder hp top B Fr).
- apply(Frames mid t Result).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R [Low HighWord];destruct(Range _ _ R)as(Bottom & _ & Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ArenaAccount.

Import Qzc77 Qz166e Qz1671 Qzd18.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(function_body guestFn_ext_code_of).

Example ext_code_floor:floor_checks ext_body.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* ext_code_of at the system entry keeps the slab [lo,floor) above the arena builder base:
   the account reads and get_code write only table records below it or the key buffer, and the
   witness lookup writes only above the entry heap. *)
Theorem arena_ext_code_slab input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sys_body first ->reached sys_body first ext_body e ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena bld) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n bld ->
w2n bld<=w2n lo ->w2n floor<=w2n tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word e(strlit "addr")addr ->
evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->slab_kept lo floor e z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
assert(Preserve:forall x y:state 64 HostMemory.HostMemory,
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderArena bld)tx)tx b len ->contained_word b len a ->memory y a=memory x a) ->
slab_kept lo floor e x ->slab_kept lo floor e y).
{ intros x y Keep Sx a A1 A2;rewrite(Keep bld(w2n tx-w2n bld)a);[exact(Sx a A1 A2)| |].
- left;unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity.
- unfold contained_word;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ e) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval e)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
assert(Wit:forall en fin v,reached(function_body guestFn_get_account)account_entry after_block_read en ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderArena bld) ->slab_kept lo floor e en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),fin) ->clock mid<=clock fin ->
active_block_transaction_tables fin bs pl rows n bo arr tx log(BuilderArena bld) /\slab_kept lo floor e fin).
{ intros en fin v At Ge Se Ev Tm.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Account At))as Sys.
destruct(initialized_system_nibble_order input ctxt s0 k first after_block_read en D Root Sys)as(owner & nib & Bq & NibEn & NibFit).
pose proof Ge as(_ & _ & _ & _ & _ & _ & _ & _ & BsG & _);rewrite BsG in Bq;injection Bq as <-.
assert(Startup:FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib)).
{ pose proof(initialized_system_nibble_origin input ctxt s0 k first after_block_read en D Root Sys)as O;rewrite NibEn in O;exact(eq_sym O). }
assert(Low:lower<=clock fin)by lia.
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en fin lower bs pl rows n bo arr tx log(BuilderArena bld)nib v D
(reached_trans _ _ _ _ _ _ Root Sys)NibEn NibFit U P Ge Front Ev Low).
- pose proof Ge as(hp & _ & _ & Ptr & _ & Limit & _ & TxEnd & _).
intros w A1 A2;rewrite<-(Se w A1 A2).
assert(Old:older_witness_word start floor w).
{ split;[lia|split;[lia|exists nib;split;[exact Startup|lia]]]. }
assert(Ceil:w2n floor<=w2n hp)by lia.
exact(returning_witness_keeps_older_word input ctxt s0 k first en fin lower hp floor w v D Root Sys U P Ptr Limit Ceil Old Ev Low). }
destruct(arena_account_regions bs pl rows n bo arr tx log(BuilderArena bld)start account_entry mid addr a(fun x=>slab_kept lo floor e x)
M Base(reached_trans _ _ _ _ _ _ Full Account)G Front Lo Near eq_refl Preserve(fun w _ _=>eq_refl)Wit Get)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
assert(Mc:mapped code_entry)by(exact(path_mapped _ _ _ _ Ms CodeSite)).
assert(Gc:active_block_transaction_tables code_entry bs pl rows n bo arr tx log(BuilderArena bld))
by(exact(act_frame bs pl rows n bo arr tx log(BuilderArena bld)mid code_entry eq_refl Mid)).
destruct(initialized_system_key_address input ctxt s0 k first _ code_entry D Root(reached_trans _ _ _ _ _ _ Site CodeSite))as(bs' & Bs' & Sk).
pose proof Gc as(_ & _ & _ & _ & _ & _ & _ & _ & Bc & _).
rewrite Bc in Bs';injection Bs' as <-.
pose proof(get_code_slab code_entry post bs pl rows n bo arr tx log bld v lo floor Mc Gc Sk KLo KHi KB BL FT CodeRun)as SlabCode.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
intros w A1 A2.
change(memory(state_frame z)w=memory e w);rewrite Final.
change(memory post w=memory e w);rewrite(SlabCode w A1 A2).
exact(SeenMid w A1 A2).
Qed.

(* The same, as a setup invariant step (heap floor through floor_checks). *)
Theorem arena_ext_code_setup input ctxt s0 k first base e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sys_body first ->reached sys_body first ext_body e ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena bld) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n bld ->
w2n bld<=w2n lo ->w2n floor<=w2n tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word e(strlit "addr")addr ->
evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->
setup_inv base lo floor e ->setup_inv base lo floor z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time(Me & Be & Sl & Al).
pose proof(arena_ext_code_slab input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv lo floor
D Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time)as Keep.
destruct ext_code_floor as(C1 & C2 & C3).
split;[exact(mapped_preserved _ _ _ _ Run Me)|split;[rewrite(evaluated_byte_order _ _ _ _ Run);exact Be|split]].
- exact(slab_kept_trans lo floor base e z Sl Keep).
- exact(returning_marked_heap_floor ext_body e z _ rv(proj1 Me)C1 C2 C3 Al Run).
Qed.
End Qz1672.

Module Qz1673.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1672 Qz1670 Qz166d Qz166e Qz1671 Qz996 Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz8c Qz684 Qz50 Qz1a3 Qz1d Qz17 Qzc2c Qz1569 Qz60f Qz9ff Qza12 Qz162.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99a Qz99b Qz6b7 Qz2f5 Qzcef.
Import Qz147d Qzd56 Qz46b Qz1567 Qz1557 Qzae9 Qz1471 Qz437 Qz1566 Qz154e Qz1543 Qz1545.
Import Qz14e9 Qz14e7 Qz14be Qz151c Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz29d Qz22.
Import Qz436 Qz9e3 Qz1544 Qze63 Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz2ff Qzd66.
Import Qz67b Qzd82 Qz889 Qz6b5 Qz6b0 Qzc30 Qzde9 Qzea7 Qzf31 Qz1560 Qzdb Qz9fd.
Import Qz183 Qz66d Qz7 Qz159b Qza15 Qzb33 Qz46 Qzb34 Qzb1e Qz191 Qz5f9 Qz5da.
Import Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz5f6.
Import Qz2f4 Qz99c Qz46c Qz5f2 Qz9b3 Qz1a2 Qz51 Qz7f Qz516 Qz9b4 Qz9bf Qz9c8.
Import Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz4b Qz31f Qz316 Qz43a Qz9cc Qz6af.
Import Qz6b1 Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz63 Qz9e6 Qz9e5 Qz9ed.
Import Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14.
Import Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90.
Import Qzb8f Qz7fa Qzbd1 Qzbd4 Qz31c Qzc6d Qzc76 Qzc77 Qz5f Qzc78 Qzca2 Qzca3.
Import Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83.
Import Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25.
Import Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5.
Import Qzc2f Qzd5e Qzd5f Qzd54 Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65.
Import Qzd75 Qz6b3 Qzde6 Qz43d Qz31a Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5.
Import Qz891 Qzea6 Qz60 Qz159c Qz156a Qz159d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(function_body guestFn_ext_code_of).

Lemma builder_tables_base {F}(s:state 64 F)a b x y:
initialized_builder_tables s a x builder_rows ->initialized_builder_tables s b y builder_rows ->a=b.
Proof.
cbn[builder_rows initialized_builder_tables].
intros(s1 & G1 & _)(s2 & G2 & _);rewrite G1 in G2;injection G2 as E;exact E.
Qed.

(* (O1b) at its call site: the ext_code_of callee entered right after state_fresh_tx. *)
Definition ext_entry_ok {F}(first:state 64 F)lower lo floor:=
forall m1 vs b ls rt z v,evaluate(fresh_tx_call,first)=(None,m1) ->
extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs ->
lookup_code guest_table(strlit "ext_code_of")vs=Some(b,(ls,rt)) ->reached sys_body first b(set_locals ls(dec_clock m1)) ->
evaluate(b,set_locals ls(dec_clock m1))=(Some(panSem.Return v),z) ->lower<=clock z ->
setup_inv first lo floor(set_locals ls(dec_clock m1)) ->setup_inv first lo floor z.

Theorem arena_ext_entry_ok input ctxt s0 k first lower bs pl rows n bo arr target(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sys_body first ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock first ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
has_word first(strlit "target")target ->96<=w2n target ->w2n target+20<=w2n bs ->
ext_entry_ok first lower lo floor.
Proof.
intros D start Root U P Time Low Bs Init Front KeyEarly Builder BufG Tg TLo THi m1 vs b ls rt z v Fresh Args Look Enter Run Tz I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(AtF:reached sys_body first fresh_tx_call first)by(exact(reached_child _ _ _ _ _ _(reached_root sys_body first)(seq_left_run _ _ _))).
destruct(fresh_arena_tables start first m1 lower bs pl rows n bo arr M Base(reached_trans _ _ _ _ _ _ Root AtF)U P Time Fresh Low Bs Init)
as(bld & buf & tx & log & Ib & Kb & ArrB & BufTx & G).
pose proof(builder_tables_base first bld lo buf floor Ib Builder)as ->.
rewrite BufG in Kb;injection Kb as <-.
pose proof I as(Me & _).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs0 & pc0 & ls0 & sh0 & v0 & u0 & _ & _ & _ & _ & Em).
assert(Tm:has_word m1(strlit "target")target)by(unfold has_word;rewrite Em;exact Tg).
change(extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Tm;rewrite Tm in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(e:=st)in * end.
assert(Ge:active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena lo))
by(exact(act_frame bs pl rows n bo arr tx log(BuilderArena lo)m1 e eq_refl G)).
pose proof G as(hp & _ & _ & _ & _ & Limit & BsTx & TxHp & _ & _ & _ & _ & _ & _ & Range).
destruct(Range lo(w2n tx-w2n lo))as(_ & Len & _).
{ left;unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity. }
assert(KLo:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
exact(arena_ext_code_setup input ctxt s0 k first first e z lower bs pl rows n bo arr tx log lo target v lo floor
D Root Enter U P Ge Front KLo ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) TLo THi eq_refl Run Tz I).
Qed.

(* system_slab_before with (O1b) taken at its call site. *)
Theorem system_slab_before_entry {F}(first fin:state 64 F)lower lo floor rv:
88<=w2n lo ->setup_inv first lo floor first ->lower<=clock fin ->
slab_step_ok sys_body first first lo floor fresh_tx_call ->
ext_entry_ok first lower lo floor ->
slab_callee_ok sys_body first first lo floor(strlit "process_message_call") ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]setup_from_te),first)
=(Some(panSem.Return rv),fin))in Run.
destruct(returning_sequence fresh_tx_call _ first fin rv eq_refl Run)as(m1 & F1 & T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(setup_inv_frame first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ipre:setup_inv first lo floor pre)by exact(setup_inv_frame first mid pre lo floor eq_refl I2).
destruct(setup_slab pre last lo floor rv Lo88(setup_inv_base pre lo floor first Ipre)Tail)as(c & q & z & -> & AtQ & Ic & RunQ & Fz).
pose proof(setup_inv_rebase first pre c lo floor Ipre Ic)as Ic'.
pose proof(reached_trans _ _ _ _ _ _ Post AtQ)as AtC.
destruct system_binding_shape as(args & Eb);rewrite Eb in AtC,RunQ.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2 & b2 & ls2 & rt2 & v2 & mid2 & last2 & Args2 & Look2 & Enter2 & Get2 & Post2 & Tail2 & Exit2 & Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk vs2 b2 ls2 rt2 _ mid2 v2 Look2 Enter2 Get2(setup_inv_frame first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Ipre2:setup_inv first lo floor pre2)by exact(setup_inv_frame first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(returning_sequence panLang.Skip system_incorporate_then_mark pre2 last2 rv eq_refl Tail2)as(u & Sk & T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.

Import Qze61.

(* (O1a) and (O1b) discharged from the prepared block tables at the system entry; only the
   process_message_call obligation (O2) remains. *)
Theorem system_slab_arena input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sys_body first ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
88<=w2n lo ->setup_inv first lo floor first ->
slab_callee_ok sys_body first first lo floor(strlit "process_message_call") ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 MsgOk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Tf:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower<=clock s).
{ intros s At;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(returning_system_first_group input ctxt s0 k first fin lower bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)
as(_ & _ & _ & target & _ & _ & _ & _ & Tg & _ & _ & _ & _ & _ & _ & TLo & THi & _).
exact(system_slab_before_entry first fin lower lo floor rv Lo88 I0 Cut
(fresh_tx_slab_ok start first lower lo floor M Base Root U P Time Lo88)
(arena_ext_entry_ok input ctxt s0 k first lower bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG
Tg ltac:(lia) ltac:(lia))
MsgOk Run).
Qed.
End Qz1673.

Module Qz1674.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Import Qz4cf Qz2b2 Qz131.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4 Qz4b.
Import Qz6d6 Qz39b Qz638 Qz1d Qz5d5 Qz2f0 Qz22 Qz63c Qz63b.
Import SourceSemantics Parameters.
Import alignment.
Import Qz4d0 Qz50 Qz19d Qz162 Qz4cb Qz437 Qz39b.
Import ffi.
Import Qz4d2 Qz4be Qz4d1 Qz9d3 Qzd87 Qz4d6 Qz4d5 Qz4da.
Import Qzd88 Qz34b Qzfec Qz31f.
Open Scope N_scope.
Import Qzfff.
Definition selects_deployable(p:prog 64):bool:=match p with
|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "account_deployable")|_=>false end.
Example deployable_paths:mark_paths selects_deployable message_wrapper=[out_path++[seq_first;conditional_yes]].
Proof. vm_compute;reflexivity. Qed.
Theorem wrapper_deployable_unreached {F}(en st:state 64 F) msg ptr p args:
code en=guest_table ->has_word en(strlit "msg")msg ->allocated_region en msg ->
gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "account_deployable")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:selects_deployable p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [selects_deployable];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite deployable_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_yes])route_body en p st)in Fo.
destruct(follows_app _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
destruct(output_prefix_target en u b msg ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & _).
rewrite(proj2 wrapper_route)in D1,C1;cbn [descend] in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn [descend] in D2;injection D2 as <-.
destruct(if_child _ _ _ _ _ _ C2)as(w & G & Br & _).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell u _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as <-;rewrite Cu in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End Qz1674.

Module Qz1675.
Import Qz1006.
Import Qz1674.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz6ba Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qz5dc Qz2f5 Qzfd8 Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz2f4 Qz436 Qz46 Qz2b8 Qz46b Qz22 Qz31a Qz5db Qz5d9 Qz5da Qz31c Qz39b Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz7 Qz3fa Qz3fc Qz400 Qz17 Qz655 Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qza4 Qzd13 Qz3a5 Qz5f9 Qz5dd Qzfdd Qz2ff Qz60f Qz5d6 Qz4c1 Qz19d Qz63b Qz31f Qz630 Qz7e Qz9b3 Qz632 Qz50 Qz51 Qz349 Qz5f2 Qz633 Qz659 Qz3ac Qz46c Qz46a Qz1a3 Qzd6c Qz638 Qz954 Qz1d Qz6b8 Qz5f3 Qz634 Qz5f5 Qz652 Qz162 Qzfed Qzfec Qzfee Qz1a2 Qz19e Qz2b7 Qz5d2 Qz4b Qz6a2 Qzd10 Qzaea Qzfd9 Qzfeb Qzfde.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz197. Import Qz48 Qz3e. Import Qz3c3 Qz2a5 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51. Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0. Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzee0 Qzdc8 Qz843 Qz6d1 Qz198 Qzffd Qzfec Qz3a5.
Import Qzffe.
Import Parameters.
Import Qzfff Qz4d6 Qz1000.
Open Scope N_scope.
Import Qz1004 Qz437 Qz31c.
Local Opaque guestAst guest_table.


Theorem initialized_entry_message_fields input ctxt s0 k p en m:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) p en ->entry_message_fields en m.
Proof.
intros D R.
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "ev") D R ltac:(cbn;tauto))as(ev & Ev).
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "cur_cont") D R ltac:(cbn;tauto))as(cont & C).
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D R ltac:(cbn;tauto))as(empty & E).
destruct(gas_cell en m 120)as[len]eqn:L;destruct(gas_cell en m 40)as[gas]eqn:G;destruct(gas_cell en m 48)as[bank]eqn:B.
exists len,gas,bank,ev,cont;split;[exact Ev|split;[exact C|split;[exists empty;exact E|auto]]].
Qed.


Import Qz4d1 Qz4d9 Qzd86 Qz50 Qz4d5.
End Qz1675.

Module Qz1676.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Import Qz4cf Qz2b2 Qz131.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4 Qz4b.
Import Qz6d6 Qz39b Qz638 Qz1d Qz5d5 Qz2f0 Qz22 Qz63c Qz63b.
Import SourceSemantics Parameters.
Import alignment.
Import Qz4d0 Qz50 Qz19d Qz162 Qz4cb Qz437 Qz39b.
Import ffi.
Import Qz4d2 Qz4be Qz4d1 Qz9d3 Qzd87 Qz4d6 Qz4d5 Qz4da.
Import Qzd88 Qz34b Qzfec Qz31f.
Open Scope N_scope.
Import Qzfff.
Import Qz1674 Qzfed Qzfeb.
Lemma system_wrapper_process_word {F}(en ret:state 64 F)out cell msg ptr:
mapped en ->has_word en(strlit "msg")msg ->allocated_region en msg ->gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->w2n cell+8<=w2n out ->w2n out+96<=dimword 64 ->
(forall p st args pc ls sh v u,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz7e.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u cell=memory st cell) ->
memory ret cell=memory en cell.
Proof.
intros M Msg Reg Link Low Run Before Room Process;apply(top_wrapper_word_endpoint en ret out cell M Run Before Room).
intros p st f args pc ls sh v u Kind Path Here Entry Call.
cbn [driver_call List.map List.In] in Kind;destruct Kind as[<-|[<-|[<-|[]]]].
- exfalso;exact(wrapper_deployable_unreached en st msg ptr p args (proj1 M) Msg Reg Link Low Path Here).
- exfalso;exact(wrapper_create_unreached en st msg ptr p args (proj1 M) Msg Reg Link Low Path Here).
- exact(Process _ _ _ _ _ _ _ _ Path Here Entry Call).
Qed.
End Qz1676.

Module Qz1677.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1673 Qz166d Qz166e Qz1671 Qzc77 Qze75 Qz4d1 Qz3a5.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import Qz1006 Qz1674 Qz6ba Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d.
Import Qz9dc Qz5dc Qzdb Qz3 Qz2f5 Qzfd8 Qzd0e Qzfda Qzfdb Qz1 Qz977.
Import Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz2f4 Qz436 Qz46 Qz2b8 Qz46b.
Import Qz22 Qz31a Qz5db Qz5d9 Qz5da Qz31c Qz39b Qz320 Qz99a Qz97e Qz431 Qz442.
Import Qz6c0 Qz2f0 Qz7 Qz3fa Qz3fc Qz400 Qz17 Qz655 Qz654 Qz5f7 Qz5ed.
Import Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qza4 Qz63 Qzd13 Qz5f9 Qz5dd Qzfdd.
Import Qz2ff Qz60f Qz5d6 Qz4c1 Qz19d Qz63b Qz31f Qz630 Qz7e Qz9b3.
Import Qz632 Qz50 Qz51 Qz349 Qz5f2 Qz633 Qz659 Qz3ac Qz46c Qz46a Qz1a3 Qzd6c.
Import Qz638 Qz5 Qz954 Qz1d Qz6b8 Qz5f3 Qz634 Qz5f5 Qz652 Qz162 Qzfed.
Import Qzfec Qzfee Qz1a2 Qz19e Qz8c Qz2b7 Qz5d2 Qz4b Qz6a2 Qzd10 Qzaea.
Import Qzfd9 Qzfeb Qzfde Qz49 Qz7f Qze4 Qz196 Qzd7 Qza8 Qz126 Qz131 Qz90.
Import Qz197 Qz48 Qz3e Qz150 Qz3c3 Qz2a5 Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb.
Import Qz352 Qz93f Qz9b0 Qzee0 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6.
Import Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz2f6 Qz444 Qzeea Qzeeb Qzeee.
Import Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qz93e ProtectedGlobal Qz337 Qzfa4 Qz944 Qzfcd Qzfef.
Import Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzdc8 Qz843 Qzffd.
Import Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da Qz4d9 Qz1675.
Import Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qzef4 Qz1672 Qz1670 Qz996 Qzcda Qzd63.
Import Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12 Qz1568 Qz1134.
Import Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56 Qz1567 Qz1557.
Import Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c Qz14f2 Qzde3.
Import Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qz2a0 Qzd66 Qz67b Qzd82 Qz889 Qz6b5.
Import Qz6b0 Qzc30 Qzde9 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz40a Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4bf Qz4be.
Import Qz19b Qz316 Qz43a Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6.
Import Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a.
Import Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0.
Import Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98.
Import Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248.
Import Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26.
Import Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f.
Import Qzd5e Qzd5f Qzd54 Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75.
Import Qz6b3 Qzde6 Qz43d Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6.
Import Qz60 Qz159c Qz156a Qz159d Qze61.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Example message_floor:floor_checks message_wrapper.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* The driver residual footprints of process_message for slab words, kept as named obligations. *)
Definition msg_slab_sites {F}(start first:state 64 F)lower(lo floor:word 64):=
forall w en z out msg,reached sys_body first system_route w ->reached system_route w message_wrapper en ->state_frame en=state_frame w ->
has_word w(strlit "m")msg ->has_word en(strlit "msg")msg ->reached Qz1d.entry_call start message_wrapper en ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->
forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->
forall p st args pc ls sh,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz7e.entry_call st(strlit "process_message")args pc ls sh ->process_residuals pc(set_locals ls(dec_clock st))a.

Theorem slab_wrapper_word input ctxt s0 k first lower(lo floor:word 64)w en z out msg a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start sys_body first ->msg_slab_sites start first(lower+1)lo floor ->
reached sys_body first system_route w ->reached system_route w message_wrapper en ->state_frame en=state_frame w ->
has_word w(strlit "m")msg ->has_word en(strlit "msg")msg ->reached Qz1d.entry_call start message_wrapper en ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->lower+1<=clock z ->
allocated_through(w2n floor)(globals en) ->w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory z a=memory en a.
Proof.
intros D start U P Sys Core Site Local Link Nm Arg Entry Run Time(h & Hh & FlH & HiH)A1 A2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Entry)as Me;pose proof(declaration_base _ _ _ D)as B.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Site)as AtW.
destruct(system_message_target start w msg(lower+1)M B AtW U P ltac:(pose proof(path_clock_bound _ _ _ _ Local);pose proof(evaluate_clock _ _ _ _ Run);lia)Nm)as(ptr & Good & Region & Field).
assert(Reg:allocated_region en msg)by(eapply region_globals;[exact(f_equal(@globals 64 _)Link)|exact Region]).
assert(Fld:gas_cell en msg 24=panSem.Word ptr)by(change(gas_cell(state_frame en)msg 24=panSem.Word ptr);rewrite Link;exact Field).
destruct(message_buffer_allocated en z _(proj1 Me)Run)as(o & V & H & Fit);unfold ValWord in V;injection V as <-.
rewrite Hh in H;injection H as <-.
assert(Lim:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
assert(Ss:scratchStart=2952790016)by(vm_compute;reflexivity).
specialize(Fit ltac:(lia)).
apply(system_wrapper_process_word en z h a msg ptr Me Arg Reg Fld Good Run ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia)).
intros p st args pc ls sh v u Path Here Enter Ev.
pose proof(top_reached_reached Path)as R;pose proof(path_mapped _ _ _ _ Me R)as Ms.
destruct(process_entry_ready en st msg ptr p args pc ls sh Me Arg Reg Fld(initialized_entry_message_fields input ctxt s0 k _ en msg D Entry)Path Here Enter)as(Pc & Ready & Es).
pose proof(Core w en z h msg Site Local Link Nm Arg Entry Run Time a A1 A2 p st args pc ls sh Path Here Enter)as Resid.
destruct(wrapper_process_residual_core start en z h lower msg ptr p st args pc ls sh a M B U P Entry ltac:(lia)Run Arg Reg Fld
(initialized_entry_message_fields input ctxt s0 k _ en msg D Entry)Path Here Enter Resid)as(Res & ResL & Sites).
apply(process_message_word st u args pc ls sh v a(proj1 Ms)Enter);[|exact Ev].
pose proof(wrapper_callee_reached en st p _ args pc ls sh Path Here Enter)as Called.
split;[exact Ms|split;[exact Es|split;[lia|split;[exact Res|split;[exact ResL|split;[|split;[|exact(conj Sites Ready)]]]]]]].
2:{ intros site probe xs Av Callee;pose proof(av_reached _ _ _ _ _ Av)as Visit.
pose proof(reached_calls_slack _ _ _ _ _ _ _ _ Run(Qz1a3.reached_trans _ _ _ _ _ _ Called Visit)Callee)as Strict.
exact(cm_call_arenas start _ pc(lower+1)site probe xs M B U P(Qz1a3.reached_trans _ _ _ _ _ _ Entry Called)Visit Callee ltac:(lia)). }
intros q probe Visit.
assert(Ce:code(set_locals ls(dec_clock st))=guest_table)by(exact(proj1 Ms)).
destruct(open_site_call _ probe pc q Ce ltac:(rewrite Pc;exact process_open_excluded)Visit)as(kind & b & ->).
pose proof(reached_call_slack _ _ _ _ _ _ _ _ _ Run(Qz1a3.reached_trans _ _ _ _ _ _ Called Visit))as Slack.
exact(nested_open_arenas start(set_locals ls(dec_clock st))pc(lower+1)M B U P(Qz1a3.reached_trans _ _ _ _ _ _ Entry Called)ltac:(rewrite Pc;exact process_open_excluded)_ probe Visit ltac:(lia)).
Qed.

(* (O2) at its call site: the process_message_call binding of the system route. *)
Definition msg_entry_ok {F}(first:state 64 F)lower lo floor:=
forall c y rv msg,reached sys_body first system_route c ->has_word c(strlit "m")msg ->
evaluate(system_route,c)=(Some(panSem.Return rv),y) ->lower<=clock y ->
forall vs b ls rt v z,extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs ->
lookup_code guest_table(strlit "process_message_call")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock c))=(Some(panSem.Return v),z) ->
setup_inv first lo floor(set_locals ls(dec_clock c)) ->setup_inv first lo floor z.

Lemma system_route_shape:
system_route=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. destruct actual_system_out_bind as(E1 & E2);rewrite<-E1;exact E2. Qed.

Theorem slab_msg_entry_ok input ctxt s0 k first lower(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start sys_body first ->msg_slab_sites start first(lower+1)lo floor ->
msg_entry_ok first(lower+1)lo floor.
Proof.
intros D start U P Sys Core c y rv msg Route Mc RunR Ty vs b ls rt v z Args Look Get I.
pose proof I as(Mi & Bi & Si & Ai).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Mc;rewrite Mc in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(R0:reached system_route c(DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail)c)
by(rewrite<-system_route_shape;exact(reached_root _ _)).
pose proof RunR as RunD;rewrite system_route_shape in RunD.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ R0 RunD)as(vs' & b' & ls' & rt' & v' & mid & last & Args' & Look' & Lc & Get' & _ & Tail & _ & Cl).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs')in Args';cbn[extra.OPT_MMAP eval]in Args';rewrite Mc in Args';injection Args' as <-.
assert(Cc:code c=guest_table)by(exact(proj1 Mi)).
unfold lookup_code in Look';rewrite Cc,Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as <- <- <-|discriminate Look'].
rewrite Get in Get';injection Get' as Ev Ez;subst v' mid.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tz:lower+1<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock z)in Le;lia. }
assert(Entry:reached Qz1d.entry_call start message_wrapper en)
by(exact(Qz1a3.reached_trans _ _ _ _ _ _ Sys(Qz1a3.reached_trans _ _ _ _ _ _ Route Lc))).
destruct message_floor as(C1 & C2 & C3).
destruct(message_buffer_allocated en z v(proj1 Mi)Get)as(out & Vo & _ & _);subst v.
split;[exact(mapped_preserved _ _ _ _ Get Mi)|split;[rewrite(evaluated_byte_order _ _ _ _ Get);exact Bi|split]].
- apply(slab_kept_trans lo floor first en z Si).
intros a A1 A2.
exact(slab_wrapper_word input ctxt s0 k first lower lo floor c en z out msg a D U P Sys Core Route Lc eq_refl Mc eq_refl Entry Get Tz Ai A1 A2).
- exact(returning_marked_heap_floor message_wrapper en z _ _(proj1 Mi)C1 C2 C3 Ai Get).
Qed.

(* setup_slab, also exposing the message word bound to m by the walk. *)
Theorem setup_slab_msg {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->setup_inv x lo floor x ->
evaluate(setup_from_te,x)=(Some(panSem.Return rv),y) ->
exists c q z msg,q=system_out_bind /\reached setup_from_te x q c /\setup_inv x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z /\has_word c(strlit "m")msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root setup_from_te x)as At.
assert(Fy:state_frame y=state_frame y)by reflexivity.
unfold setup_from_te in At,Run;cbn[function_body guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:setup_inv x lo floor ?c,Fy:state_frame y=state_frame ?zz,
Wm:has_word ?c(strlit "m")?mm |- _=>
exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|exact Wm]]]]] end.
Qed.

(* system_slab_before with all three fragment obligations taken at their call sites. *)
Theorem system_slab_before_sites {F}(first fin:state 64 F)lower lo floor rv:
88<=w2n lo ->setup_inv first lo floor first ->lower<=clock fin ->
slab_step_ok sys_body first first lo floor fresh_tx_call ->
ext_entry_ok first lower lo floor ->msg_entry_ok first lower lo floor ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof Run as Run0.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]setup_from_te),first)
=(Some(panSem.Return rv),fin))in Run.
destruct(returning_sequence fresh_tx_call _ first fin rv eq_refl Run)as(m1 & F1 & T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(setup_inv_frame first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ipre:setup_inv first lo floor pre)by exact(setup_inv_frame first mid pre lo floor eq_refl I2).
destruct(setup_slab_msg pre last lo floor rv Lo88(setup_inv_base pre lo floor first Ipre)Tail)as(c & q & z & msg & -> & AtQ & Ic & RunQ & Fz & Mc).
pose proof(setup_inv_rebase first pre c lo floor Ipre Ic)as Ic'.
pose proof(reached_trans _ _ _ _ _ _ Post AtQ)as AtC.
assert(Tz:lower<=clock z).
{ pose proof(reached_return_time _ _ _ _ AtC)as T;rewrite Run0,RunQ in T;cbn[snd]in T;lia. }
destruct actual_system_out_bind as(E1 & E2).
assert(AtR:reached sys_body first system_route c)by(rewrite<-E1;exact AtC).
assert(RunR:evaluate(system_route,c)=(Some(panSem.Return rv),z))by(rewrite<-E1;exact RunQ).
rewrite E2 in AtC,RunQ.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2 & b2 & ls2 & rt2 & v2 & mid2 & last2 & Args2 & Look2 & Enter2 & Get2 & Post2 & Tail2 & Exit2 & Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk c z rv msg AtR Mc RunR Tz vs2 b2 ls2 rt2 v2 mid2 Args2 Look2 Get2(setup_inv_frame first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Ipre2:setup_inv first lo floor pre2)by exact(setup_inv_frame first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(returning_sequence panLang.Skip system_incorporate_then_mark pre2 last2 rv eq_refl Tail2)as(u & Sk & T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.

(* The slab from the system entry to the incorporation mark: O1a, O1b and O2 discharged; the
   process_message driver residuals (msg_slab_sites) remain. *)
Theorem system_slab_sites input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sys_body first ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->lower+1<=clock fin ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
88<=w2n lo ->setup_inv first lo floor first ->
msg_slab_sites start first(lower+1)lo floor ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 Core.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Tf:lower+1<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower+1<=clock s).
{ intros s At;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(returning_system_first_group input ctxt s0 k first fin(lower+1)bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)
as(_ & _ & _ & target & _ & _ & _ & _ & Tg & _ & _ & _ & _ & _ & _ & TLo & THi & _).
exact(system_slab_before_sites first fin(lower+1)lo floor rv Lo88 I0 Cut
(fresh_tx_slab_ok start first(lower+1)lo floor M Base Root U P Time Lo88)
(arena_ext_entry_ok input ctxt s0 k first(lower+1)bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG
Tg ltac:(lia) ltac:(lia))
(slab_msg_entry_ok input ctxt s0 k first lower lo floor D U P Root Core)Run).
Qed.
End Qz1677.

Module Qz1678.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz6d1 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff.
Import Parameters.
Import alignment.
(* The run_frames loop: Dec go 1 (Seq (While (go<>0) (Dec done 0 (Seq rf_disp rf_fin))) (Return 0)).
   rf_disp dispatches one opcode under try/catch; rf_fin runs frame_epilogue and either exits
   at the kind-0 base record (restoring the outer ev and cur_cont, go := 0) or pops via
   finish_child under try/catch. *)
Import Qzef4 Qzff1 Qzfce Qzeed Qz441 Qzfa4 Qzfef.
Import Qzff6 Qz431 Qzff5 Qzeea.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The reached version of the run_frames invariant: every point reached from a live loop head lies either at a later
   loop head (where frame_inv holds or the loop has exited to the outer ev/cur_cont), or inside the body evaluation
   started from a loop head where frame_inv holds and go<>0. Derived from rf_iter, as rf_while is. *)
Section Reached.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.












(* The same with the ordered frame stack at the entry of the enclosing iteration (MarkedFrameStack.marked_stack). *)


End Reached.
End Qz1678.

Module Qz1679.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz6d1 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff.
Import Parameters.
Import alignment.
(* The run_frames loop: Dec go 1 (Seq (While (go<>0) (Dec done 0 (Seq rf_disp rf_fin))) (Return 0)).
   rf_disp dispatches one opcode under try/catch; rf_fin runs frame_epilogue and either exits
   at the kind-0 base record (restoring the outer ev and cur_cont, go := 0) or pops via
   finish_child under try/catch. *)
Import Qzef4 Qzff1 Qzfce Qzeed Qz441 Qzfa4 Qzfef.
Import Qzff6 Qz431 Qzff5 Qzeea.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1678 Qz2f4 Qz44e Qz1c5.
Section Selector.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.

(* The finish selector of run_frames is the only If whose then-branch starts Skip;frame_epilogue(); only the 19 functions
   that can reach run_frames contain it. *)
Definition sel_mark(p:prog 64):bool:=match p with
| If _(Seq panLang.Skip(Seq(panLang.Call _ f _)_))_=>bool_decide(f=strlit "frame_epilogue") |_=>false end.
Fixpoint sel_callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>sel_callees b | Seq a b|If _ a b=>sel_callees a++sel_callees b | DecCall _ _ g _ b=>g::sel_callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>sel_callees h |_=>[] end | _=>[] end.
Definition sel_memb(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition sel_table:=map(fun it=>(fst it,sel_callees(fst(snd(snd it)))))(functions guestAst).
Fixpoint sel_grow(n:nat)(bad:list funname):=match n with O=>bad
|S n=>sel_grow n(bad++map fst(filter(fun it=>negb(sel_memb(fst it)bad) &&existsb(fun g=>sel_memb g bad)(snd it))sel_table)) end.














(* Every finish-selector state reached inside an iteration that starts with frame_inv is the state after its dispatch,
   where disp_run gives frame_inv. *)



(* Placement at every finish selector reached from a live run_frames head. *)



(* The launch records at such a selector: the root and every older record lie at or above scratchStart+280, the current
   record lies at or above frame_mem_ptr and 104 bytes below its frame record. *)


End Selector.
End Qz1679.

Module Qz167a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz196 Qzd7 Qz126 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0.
Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzee0 Qzdc8 Qz843 Qz6d1 Qz198.
Import Parameters.
Import Qzef4 Qzff1.
Import Qzfce Qzeed Qz441 Qzffb Qzffc.
Import Qzffd Qz1679 Qz1678 Qz2f4 Qz431.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section PmReach.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
















(* A finish selector reached from pm_rest (snapshot, cur_cont+24 store, frame_start, run_frames) whose entry carries
   frame_inv is reached from a live run_frames head, so it has the ordered frame stack. *)


End PmReach.
End Qz167a.

Module Qz167b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* First closed store class of the driver residuals: raw stores inside activations of functions
   that pass ProvCheck's checker on their own (every call summarized, no spans). Their tracked
   pointers come from alloc, so they sit at or above the heap floor of the root entry and miss
   every word below it. That covers the slab [lo,floor) and the cells below bs alike. *)
















Section Certified.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).








End Certified.

(* Instances at the message wrapper: the floor holds at its entry, and the wrapper passes the floor checks. *)
End Qz167b.

Module Qz167c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import Ast.
Import Qz942 Qzff5 Qzee5 Qzeeb Qz1242 Qz1018 Qz93e Qz100d Qzee1 Qz167b.
Open Scope N_scope.
(* Census of the driver-residual store sites: the call closure of process_message that does not
   pass through the in_wn families, and its raw stores that are neither full frame stores nor
   mark stores (the sites residual_low_av ranges over). *)
Fixpoint av_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>
match todo with []=>seen|f::r=>if in_wn f then av_closure n seen r else if existsb(fun g=>bool_decide(g=f))seen then av_closure n seen r
else av_closure n(f::seen)(callees(body_named f)++r)end end.
Definition pm_closure:=Eval vm_compute in av_closure 20000 [] [strlit "process_message"].
Section Sites.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
(* One entry per residual store site: whether the intraprocedural checker certifies it. *)
Fixpoint site_marks(se:senv)(env ix:renv)(p:prog 64):list bool:=match p with
| Seq a b=>site_marks se env ix a ++ site_marks se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_marks se env ix a ++ site_marks se env ix b
| While g b=>site_marks se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_marks((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_marks((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_marks(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>if full_site de dv||mark_store(panLang.Store de dv) then [] else
[match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end]
| StoreByte de _=>[ptr_ok2 stat env ix de 1]
| _=>[] end.
End Sites.
Definition fparams(f:funname):senv:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with
| Some(_,(ps,_))=>ps | None=>[] end.








(* Sites closed by ResidualCertified (whole function passes the checker). *)



(* A disjoint partition of the 492 sites, first match wins: certified by the intraprocedural band
   checker; destination based on a global; on a parameter of the enclosing function; on another
   local; on a load; anything else. *)
Inductive bucket:=BCert|BGlobal|BParam|BLocal|BLoad|BOther.
Fixpoint dest_base(e:exp 64):option(bool*varname):=match e with
| Var Global g=>Some(true,g) | Var Local x=>Some(false,x) | Op _(a::_)=>dest_base a | _=>None end.
Fixpoint is_load(e:exp 64):bool:=match e with panLang.Load _ _=>true | Op _(a::_)=>is_load a | _=>false end.
Definition classify(ps:senv)(ok:bool)(de:exp 64):bucket:=
if ok then BCert else match dest_base de with
| Some(true,_)=>BGlobal
| Some(false,x)=>if existsb(fun p=>bool_decide(fst p=x))ps then BParam else BLocal
| None=>if is_load de then BLoad else BOther end.
Section Buckets.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
Fixpoint site_buckets(ps se:senv)(env ix:renv)(p:prog 64):list bucket:=match p with
| Seq a b=>site_buckets ps se env ix a ++ site_buckets ps se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_buckets ps se env ix a ++ site_buckets ps se env ix b
| While g b=>site_buckets ps se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_buckets ps((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_buckets ps((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_buckets ps(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>if full_site de dv||mark_store(panLang.Store de dv) then [] else
[classify ps(match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end)de]
| StoreByte de _=>[classify ps(ptr_ok2 stat env ix de 1)de]
| _=>[] end.
End Buckets.
Definition all_buckets:=List.concat(List.map(fun f=>site_buckets(fparams f)(fparams f)[] [](body_named f))pm_closure).
Definition bcount b:=List.length(List.filter(fun x=>match x,b with
|BCert,BCert|BGlobal,BGlobal|BParam,BParam|BLocal,BLocal|BLoad,BLoad|BOther,BOther=>true |_,_=>false end)all_buckets).
Definition partition:=Eval vm_compute in(bcount BCert,bcount BGlobal,bcount BParam,bcount BLocal,bcount BLoad,bcount BOther).
End Qz167c.

Module Qz167d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz1037 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df.
Import Qz2b2 Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2.
Import Qz19d Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4.
Import PlacedSites Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont.
Import Qzfc7 Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95.
Import Qzfb8 Qzfb9 Qz2f4 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9.
Import Qz942 Qzfd3 Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4.
Import Qz941 CoreSites3 Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e.
Import Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016.
Import Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c.
Import Qz8d9 Qz123d Qz123e Qz123f Qz1240 Qz1241.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* ProvCheck's checker with a site filter: only stores selected by want must pass; the others are
   accepted. The invariants (okH, okLo, okIx, sok) never depend on store checks, so the whole
   soundness carries over, and each selected reached store gets its bounds. *)
Section W.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Fixpoint chkw(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chkw se env ix a && chkw se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chkw se env ix a && chkw se env ix b
| While g b=>chkw se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chkw((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok isW wreq spec inS stat env ix f args && chkw((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok isW wreq spec inS stat env ix f args && match o with Some(_,Some(_,(key,h)))=>chkw(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>if want de dv then match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end else true
| StoreByte de dv=>if want de dv then ptr_ok2 stat env ix de 1 else true
| _=>true end.
Definition fcheckw(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chkw ps(env0 spec f)[] bd |None=>false end.






Section WAct.
Context {F:Type}(H L:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.




End WAct.




Section WGlobal.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chkw se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckw f=true.






End WGlobal.
End W.
End Qz167d.

Module Qz167e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz167d Qz167b Qz167c.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1037 Qz2b7 Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b.
Import Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2.
Import Qz2df Qz2b2 Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106.
Import Qze2 Qz19d Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5.
Import Qzef4 PlacedSites Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0.
Import RunInvCont Qzfc7 Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac.
Import Qzf95 Qzfb8 Qzfb9 Qz2f4 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444.
Import Qzee9 Qz942 Qzfd3 Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5.
Import Qzee4 Qz941 CoreSites3 Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c.
Import Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e.
Import Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0.
Import Qz101c Qz8d9 Qz123d Qz123e Qz123f Qz1240 Qz1241 Qz5dc Qz43b Qz78e Qzc77.
Import Qz40a Qz1677 Qz3a5 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db Qz31a Qz5dd.
Import Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba Qz975 Qz6ca.
Import Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8 Qzd0e Qzfda.
Import Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436 Qz46b Qz22.
Import Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655 Qz654.
Import Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9 Qzfdd Qz60f.
Import Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2 Qz633 Qz659.
Import Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652 Qzfed.
Import Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9 Qzfeb Qzfde.
Import Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3 Qz198 Qz2b9.
Import Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6 Qzee7 Qz6d1.
Import Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qz337 Qzfa4.
Import Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8 Qz843 Qzffd.
Import Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da Qz4d9 Qz1675.
Import Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996 Qzcda Qzd63.
Import Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12 Qz1568 Qz1134.
Import Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56 Qz1567 Qz1557.
Import Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c Qz14f2 Qzde3.
Import Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889 Qz6b5 Qz6b0.
Import Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33 Qzb34 Qzb1e.
Import Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a Qz9cc.
Import Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792.
Import Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19.
Import Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1.
Import Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab.
Import Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3.
Import Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46.
Import Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54 Qzd57 Qzc2d.
Import Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d Qz319 Qz1ad.
Import Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a Qz159d Qze61.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Per-site form of the fresh-allocation class. A store site is named by its expressions through
   a computable syntactic comparison (it only selects sites, so it needs no soundness). Each
   function wants the sites whose every occurrence passes the intraprocedural band checker; the
   table check below confirms each function then passes the filtered checker. *)
Fixpoint shape_eqb(a b:shape):bool:=match a,b with
| panLang.One,panLang.One=>true
| panLang.Comb l1,panLang.Comb l2=>(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>shape_eqb x y && go xs ys |_,_=>false end)l1 l2
| _,_=>false end.
Definition binop_eqb(a b:binop):bool:=match a,b with asm.Add,asm.Add|asm.Sub,asm.Sub|asm.And,asm.And|asm.Or,asm.Or|asm.Xor,asm.Xor=>true |_,_=>false end.
Definition cmp_eqb(a b:cmp):bool:=match a,b with asm.Equal,asm.Equal|asm.Lower,asm.Lower|asm.Less,asm.Less|asm.Test,asm.Test|asm.NotEqual,asm.NotEqual|asm.NotLower,asm.NotLower|asm.NotLess,asm.NotLess|asm.NotTest,asm.NotTest=>true |_,_=>false end.
Definition vk_eqb(a b:varkind):bool:=match a,b with panLang.Local,panLang.Local|panLang.Global,panLang.Global=>true |_,_=>false end.
Fixpoint exp_eqb(a b:exp 64):bool:=match a,b with
| panLang.Const w1,panLang.Const w2=>N.eqb(w2n w1)(w2n w2)
| Var k1 x1,Var k2 x2=>vk_eqb k1 k2 && bool_decide(x1=x2)
| RField i1 e1,RField i2 e2=>N.eqb i1 i2 && exp_eqb e1 e2
| panLang.Load s1 e1,panLang.Load s2 e2=>shape_eqb s1 s2 && exp_eqb e1 e2
| Load32 e1,Load32 e2=>exp_eqb e1 e2
| LoadByte e1,LoadByte e2=>exp_eqb e1 e2
| Op o1 l1,Op o2 l2=>binop_eqb o1 o2 &&(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>exp_eqb x y && go xs ys |_,_=>false end)l1 l2
| Panop panLang.Mul l1,Panop panLang.Mul l2=>(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>exp_eqb x y && go xs ys |_,_=>false end)l1 l2
| Cmp c1 x1 y1,Cmp c2 x2 y2=>cmp_eqb c1 c2 && exp_eqb x1 x2 && exp_eqb y1 y2
| BaseAddr,BaseAddr|TopAddr,TopAddr|BytesInWord,BytesInWord=>true
| _,_=>false end.

Section Pairs.
Let stat:renv:=[].
Fixpoint site_pairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>site_pairs se env ix a ++ site_pairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_pairs se env ix a ++ site_pairs se env ix b
| While g b=>site_pairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_pairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_pairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_pairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End Pairs.
Definition same_site(a b:exp 64*exp 64):bool:=exp_eqb(fst a)(fst b) && exp_eqb(snd a)(snd b).
Definition body_want(ps:senv)(bd:prog 64):exp 64->exp 64->bool:=
let xs:=site_pairs ps [] [] bd in
fun de dv=>existsb(fun t=>same_site(fst t)(de,dv))xs && forallb(fun t=>negb(same_site(fst t)(de,dv)) || snd t)xs.
Definition wantf(f:funname):exp 64->exp 64->bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>body_want ps bd |None=>fun _ _=>false end.










Section SiteClass.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).






End SiteClass.

(* Coverage: residual sites of the census selected by their function's want. *)
End Qz167e.

Module Qz167f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1242 Qz1647 Qz1243 Qz167b Qz167e Qz5dc Qz43b Qz2f4 Qz78e.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df.
Import Qz2b2 Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2.
Import Qz19d Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4.
Import PlacedSites Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont.
Import Qzfc7 Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95.
Import Qzfb8 Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942.
Import Qzfd3 Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941.
Import CoreSites3 Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf.
Import Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017.
Import Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9.
Import Qz123d Qz123e Qz123f Qz1240 Qz1241 Qz167d Qz167c Qz1037 Qzc77 Qz40a Qz1677.
Import Qz3a5 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db Qz31a Qz5dd Qz1673.
Import Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba Qz975 Qz6ca Qz972 Qz973.
Import Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8 Qzd0e Qzfda Qzfdb Qz977.
Import Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436 Qz46b Qz22 Qz31c Qz320.
Import Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655 Qz654 Qz5f7 Qz5ed.
Import Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9 Qzfdd Qz60f Qz5d6 Qz4c1.
Import Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2 Qz633 Qz659 Qz3ac Qz46c.
Import Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652 Qzfed Qzfec Qzfee.
Import Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9 Qzfeb Qzfde Qz196 Qzd7.
Import Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3 Qz198 Qz2b9 Qz4ab Qz4ad.
Import Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6 Qzee7 Qz6d1 Qz43e Qz2f6.
Import Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qz337 Qzfa4 Qzfcd Qzfef.
Import Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8 Qz843 Qzffd Qzffe.
Import Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da Qz4d9 Qz1675 Qz1676.
Import Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996 Qzcda Qzd63 Qzd6a Qzd64.
Import Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12 Qz1568 Qz1134 Qz9b7 Qz1521.
Import Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56 Qz1567 Qz1557 Qzae9 Qz1471.
Import Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c Qz14f2 Qzde3 Qz993 Qzde5.
Import Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889 Qz6b5 Qz6b0 Qzc30 Qzea7.
Import Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33 Qzb34 Qzb1e Qz191 Qz5f6.
Import Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a Qz9cc Qz6af Qz6b1.
Import Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384.
Import Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qzc6d.
Import Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce.
Import Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qzcd6.
Import Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c.
Import Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54 Qzd57 Qzc2d Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d Qz319 Qz1ad Qzd0d Qzd19.
Import Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a Qz159d Qze61.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Lower side of StaticRule's global tracking: globals assigned from alloc(const) inside one
   activation hold at least the heap floor while tracked. *)



Section GTL.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F)(L:N).
Hypothesis C:code e=guest_table.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.








End GTL.

(* Alloc call sites of the global-assignment form see the root-entry floor. *)







(* Class theorem: a store inside an activation of a gtrack-certified function, entered from a state
   reached from a floor-checked root, misses every word below the root-entry floor. *)



Import Qz1677 Qz3a5.



Import Qz167c.
(* Census sites newly covered (beyond the parameter class): all in bn254_init. *)
End Qz167f.
