From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0044 ProofBatch0040 ProofBatch0039 ProofBatch0037 ProofBatch0010 ProofBatch0002 ProofBatch0012 ProofBatch0006 ProofBatch0038 ProofBatch0011 ProofBatch0043 ProofBatch0014 ProofBatch0028 ProofBatch0003 ProofBatch0029 ProofBatch0034 ProofBatch0050 ProofBatch0007 ProofBatch0027 ProofBatch0023 ProofBatch0025 ProofBatch0021 ProofBatch0032 ProofBatch0024 ProofBatch0036 ProofBatch0022 ProofBatch0001 ProofBatch0026 ProofBatch0048 ProofBatch0045 ProofBatch0005 ProofBatch0033 ProofBatch0042 ProofBatch0041 ProofBatch0013 ProofBatch0046 ProofBatch0015 ProofBatch0016 ProofBatch0017 ProofBatch0019 ProofBatch0049 ProofBatch0020 ProofBatch0009 ProofBatch0008 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qzc00.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Definition resident_block_key {F}(s:state 64 F)hp tab key:=forall ks ns ord cap pos next,
ready_routed_table s tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20.
Lemma older_block_key {F}(s:state 64 F)hp tab key:w2n key+27<=w2n tab ->w2n tab<=w2n hp ->resident_block_key s hp tab key.
Proof.
intros Older Fit ks ns ord cap pos next Ready;pose proof Ready as((Layout & _) & _);pose proof Layout as(_ & Gap & _).
split;[apply query_below_header;lia|split;[lia|apply(query_before_arrays s tab ks ns ord pos 20 24 cap key Layout);[apply query_below_header;lia|lia]]].
Qed.
Theorem record_block_read_layout {F}(s t:state 64 F)hp bs tab key ret:
mapped s ->block_read_layout s hp bs tab ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "addr")key ->resident_block_key s hp tab key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\block_read_layout t stop bs tab.
Proof.
intros M (B & S & Low & Gap & Fit & [Empty|Live]) Hp A Hi K Q Run.
- destruct(first_block_read_layout s t hp bs tab ret M B S Low Gap Fit Empty Run)as(G & L).
exists hp;split;[unfold heap_ptr_at;rewrite G;exact Hp|split;[exact A|split;[lia|exact L]]].
- assert(88<=w2n sponge_frontier /\ sourceBase<=w2n sponge_frontier)by(vm_compute;split;discriminate).
destruct(live_block_read_fields s t bs tab hp key ret M B S ltac:(lia) Gap ltac:(lia) Fit Live Hp A Hi K Q Run)as(stop & P & Al & Lim & Bt & St & Lt).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|unfold block_read_layout;split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[lia|right;exact Lt]]]]]]]].
Qed.
End Qzc00.

Module Qzc01.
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
Import Qz675 Qz693 Qz385 Qz8c7 Qz8cb Qze1 Qz63.
Import Qzbfd Qz8f3.
Import Qz9d Qz16a Qz44f.
Definition owned_block_read_layout {F}(s:state 64 F)(hp bs tab:word 64)(owns:word 64->N->Prop):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 tab /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\
(forall base bytes,owns base bytes ->segment_apart base bytes bs 80) /\
(empty_owned_table s hp tab 20 24 owns \/owned_heap_table s hp tab 20 24 (separated_segments owns tab 24)).
Lemma segment_frame_away {F}(s t:state 64 F)base bytes seg len a:
unchanged_around_bytes s t (w2n base) bytes ->segment_apart base bytes seg len ->
contained_word seg len a ->memory t a=memory s a.
Proof. intros Keep [A|B] [Low High];apply Keep;lia. Qed.
Theorem owned_block_read_write {F}(s t:state 64 F)hp bs tab owns base bytes:
owned_block_read_layout s hp bs tab owns ->owns base bytes ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n base) bytes ->
owned_block_read_layout t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Outside & Shape) Member G Dom End Keep.
assert(Cell:forall ptr off len,segment_apart base bytes ptr len ->off+8<=len ->w2n ptr+len<=w2n hp ->
gas_cell t ptr off=gas_cell s ptr off).
{ intros ptr off len Away Bound Room;unfold gas_cell;apply(segment_frame_away _ _ _ _ _ _ _ Keep Away).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|rewrite(Cell bs 72 80 (Outside _ _ Member) ltac:(lia) ltac:(lia));exact Slot]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Sep & Ready & Count & Twice & Min & Ak & An & Ao & Hi)].
- left;pose proof Empty as(ks & ns & ord & half & _ & _ & _ & _ & _ & _ & _ & _ & Sep).
apply(empty_header_transport s t hp hp tab _ _ _ Empty (N.le_refl _) Dom).
intros off Small;apply(Cell tab off 88 (proj1(Sep _ _ Member)));lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom End).
destruct(Sep _ _ Member)as(A & Bk & C & O);intros seg len a Segment In.
apply(segment_frame_away _ _ _ _ seg len _ Keep);[destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption|exact In].
Qed.
Theorem owned_block_storage_key {F}(s t:state 64 F)hp bs tab owns buf ret:
owned_block_read_layout s hp bs tab owns ->owns buf 64 ->mapped s ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
owned_block_read_layout t hp bs tab owns.
Proof.
intros Layout Member M G Room Run;destruct(storage_key_range s t buf ret (proj1 M) G ltac:(lia) Run)as(Gl & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & End & _).
apply(owned_block_read_write s t hp bs tab owns buf 64 Layout Member);[rewrite Gl;reflexivity|exact D|exact End|].
intros a [A|B];apply Keep;lia.
Qed.
Lemma older_empty_block_owned {F}(s:state 64 F)limit hp (owns:word 64->N->Prop):
sponge_block_table s limit ->w2n limit<=w2n hp ->
(forall b n,owns b n ->w2n limit<=w2n b) ->exists bs tab,owned_block_read_layout s hp bs tab owns.
Proof.
intros(bs & tab & Bs & Slot & Low & Gap & Fit & (ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _) & _) Grow Above.
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split]]]]].
- intros b n Member;right;specialize(Above _ _ Member);lia.
- left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros b n Member;specialize(Above _ _ Member);pose proof Lay as((_ & Nend & _) & _ & Kend & _).
unfold table_outside_segment;repeat split;right;lia.
Qed.
End Qzc01.

Module Qzc02.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Lemma owned_block_layout_forget {F}(s:state 64 F)hp bs tab owns:
owned_block_read_layout s hp bs tab owns ->block_read_layout s hp bs tab.
Proof.
intros(B & S & Lo & Gap & Fit & _ & Shape);split;[exact B|split;[exact S|split;[exact Lo|split;[exact Gap|split;[exact Fit|]]]]].
destruct Shape as[(ks & ns & ord & h & Lay & Head & Zero & Min & Ak & An & Ao & End & _)|(ks & ns & ord & h & pos & next & _ & Live)].
- left;exists ks,ns,ord,h;split;[exact Lay|split;[exact Head|split;[exact Zero|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n H;contradiction.
- right;exists ks,ns,ord,h,pos,next;exact Live.
Qed.
Theorem record_owned_block_read {F}(s t:state 64 F)hp bs tab key ret owns:
mapped s ->owned_block_read_layout s hp bs tab owns ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
has_word s(strlit "addr")key ->resident_block_key s hp tab key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\owned_block_read_layout t stop bs tab owns.
Proof.
intros M L Hp Ah Hi Bounds Key Query Run.
destruct(record_block_read_layout s t hp bs tab key ret M (owned_block_layout_forget _ _ _ _ _ L) Hp Ah Hi Key Query Run)as(stop & Ptr & Al & Span & Bt & St & Low & Gap & Fit & _).
destruct L as(B & Slot & _ & _ & _ & Outside & Table).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Span|split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[exact Outside|right]]]]]]]]].
destruct(returning_block_mark s t bs tab ret (proj1 M) B Slot Run)as(en & fin & v & actual & Entry & Exit & Addr & T & K & V & Body).
unfold has_word in Addr,Key;rewrite Key in Addr;injection Addr as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
assert(Hf:heap_ptr_at fin stop)by(change(heap_ptr_at(state_frame t)stop)in Ptr;rewrite Exit in Ptr;exact Ptr).
change(owned_heap_table(state_frame t)stop tab 20 24 (separated_segments owns tab 24));rewrite Exit.
destruct Table as[Empty|Live].
- change(empty_owned_table(state_frame s)hp tab 20 24 owns)in Empty;rewrite <-Entry in Empty.
destruct(first_owned_table_insert en fin tab hp 20 24 owns key (n2w 1) v Empty Bounds He Hi Me T K V Body)as(P & R & _).
unfold heap_ptr_at in P,Hf;rewrite Hf in P;injection P as <-;exact R.
- change(owned_heap_table(state_frame s)hp tab 20 24 (separated_segments owns tab 24))in Live;rewrite <-Entry in Live.
assert(Base:sourceBase<=w2n tab)by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(insert_owned_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 _ Live
ltac:(intros ks ns ord cap ns' ord' Sep Nodes Order b len H;destruct(Sep b len H)as(Header & _);destruct(Bounds b len H)as(_ & _ & End);split;[exact Header|split;[left;lia|split;left;lia]])
He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(Query ks ns ord cap pos next);change(ready_routed_table(state_frame s)tab ks ns ord 20 24 cap pos next);rewrite <-Entry;exact Ready)
Me T K V Body)as(q & P & _ & _ & R).
unfold heap_ptr_at in P,Hf;rewrite Hf in P;injection P as <-;exact R.
Qed.
End Qzc02.

Module Qzc03.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qzc00 Qz8c3.
Definition around_code (lo hi:word 64) (keys nodes order:word 64)(cap:N):=w2n order+(cap+1)*8<=w2n lo \/w2n hi<=w2n keys.
Theorem second_mark_arrays_around_code {F}(s t:state 64 F) owner tab frontier hp key ct ce:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner 8 tab ->
sourceBase<=w2n tab ->w2n tab+88<=w2n frontier ->w2n frontier<=w2n ct ->w2n ct+88<=w2n ce ->w2n ce<=w2n hp ->
live_heap_table s frontier tab 20 24 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
exists stop,heap_ptr_at t stop /\owned_heap_table t stop tab 20 24 (around_code ct ce).
Proof.
intros M Ts Slot Base Fit Older Ct Limit Live Hp Ah Hi K Old Run.
destruct(returning_mark_read s t _ _ owner tab key (proj1 M) Ts Slot K Run)as(en & fin & v & T & Key & Value & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
change(live_heap_table(state_frame s)frontier tab 20 24)in Live;rewrite <-Entry in Live.
assert(Owned:owned_heap_table en hp tab 20 24 (around_code ct ce)).
{ destruct Live as(ks & ns & ord & half & pos & next & R & N & Twice & Min & Ak & An & Ao & End).
exists ks,ns,ord,half,pos,next;split;[left;lia|split;[exact R|split;[exact N|split;[exact Twice|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]]]. }
destruct(insert_owned_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 (around_code ct ce) Owned
ltac:(intros;right;lia) He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(older_block_key en hp tab key Old ltac:(lia) ks ns ord cap pos next Ready))
Me T Key Value Body)as(stop & H & Al & Bounds & Out).
exists stop;split;[change(heap_ptr_at(state_frame t)stop)|change(owned_heap_table(state_frame t)stop tab 20 24 (around_code ct ce))];rewrite Exit;assumption.
Qed.
End Qzc03.

Module Qzc04.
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
Import Qz675 Qz693 Qz385 Qz8c7 Qz8cb Qze1 Qz63.
Import Qzbfd Qz8f3.
Import Qzc03.
Lemma owned_table_word_frame {F}(s t:state 64 F)tab hp P:
owned_heap_table s hp tab 20 24 P ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->owned_heap_table t hp tab 20 24 P.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End) Dom Byte Keep.
exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Range) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg bytes a Member (Start & Last);pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) hp Lay End seg bytes Member)as Z.
pose proof Lay as((NF & NE & _) & KF & KE & _);apply Keep;destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qzc04.

Module Qzc05.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Definition block_middle (low high b:word 64)(bytes:N):=88<=w2n b /\24<=bytes /\w2n low<=w2n b /\w2n b+bytes<=w2n high.




Lemma block_middle_frame {F}(s t:state 64 F)hp bs tab owns:
owned_block_read_layout s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->owned_block_read_layout t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Sep & Shape) G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(empty_header_transport s t hp hp tab _ _ _ Empty (N.le_refl _) Dom).
intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;apply(owned_table_word_frame s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qzc05.

Module Qzc06.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz676 Qz16b Qz158 Qz6a5 Qz672 Qz189 Qz184.
Record table_arrays:={array_keys:word 64;array_nodes:word 64;array_order:word 64;array_half:N}.
Definition array_capacity a:=2*array_half a.
Definition array_segments tab stride a:=table_segment tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride.
Definition table_contents {F}(s:state 64 F)(hp tab:word 64) size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
1<=array_half a /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n hp /\
((insertion_table_layout s tab ks ns ord(n2w 0)size stride cap /\node_header s tab(n2w 0)(n2w 1)cap stride /\root_known_empty s tab) \/
exists pos next,ready_routed_table s tab ks ns ord size stride cap pos next /\0<w2n next<=cap /\w2n next=2*w2n pos).
Lemma table_contents_segments {F}(s:state 64 F) hp tab size stride a:
table_contents s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,array_segments tab stride a b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Low Str.
assert(L:exists pos,insertion_table_layout s tab(array_keys a)(array_nodes a)(array_order a)pos size stride(array_capacity a)).
{ destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
change(2701131776<=w2n tab)in Low;intros b n [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity in *;repeat split;nia.
Qed.
Lemma table_contents_frame {F}(s t:state 64 F)hp stop tab size stride lanes a:
table_contents s hp tab size stride a ->w2n hp<=w2n stop ->table_key_width size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,array_segments tab stride a b n ->contained_word b n cell ->memory t cell=memory s cell) ->
table_contents t stop tab size stride a.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Grow Width Lanes Dom Byte Same.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]].
destruct Shape as[(Layout & Head & Empty)|(p & q & Ready & Range & Twice)].
- left;pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Cell:forall i,i<=80 ->gas_cell t tab i=gas_cell s tab i).
{ intros i B;unfold gas_cell;apply(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes a));lia);lia. }
assert(Slot:forall i v,i<=80 ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v B [D V];split;[now rewrite Dom|now rewrite Cell]. }
split.
+ pose proof(proj1 Layout)as R;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+ split;[intros i v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head i v Cases)]|unfold root_known_empty;rewrite Cell by lia;exact Empty].
- right;exists p,q;split;[exact(frame_routed_table s t tab _ _ _ size stride lanes _ p q Ready (proj2 Range) Ak Lanes Width Dom Byte Same)|auto].
Qed.
End Qzc06.

Module Qzc07.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz676 Qz16b Qz158 Qz6a5 Qz672 Qz189 Qz184.
Import Qzc06.
Definition segments_avoid (owns:word 64->N->Prop) tab stride a:=
separated_segments owns tab stride(array_keys a)(array_nodes a)(array_order a)(array_capacity a).
Lemma unpack_owned_table {F}(s:state 64 F)hp tab size stride owns:
owned_heap_table s hp tab size stride(separated_segments owns tab stride) ->
exists a,table_contents s hp tab size stride a /\segments_avoid owns tab stride a.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Range & Twice & Min & Ak & An & Ao & End).
exists(Build_table_arrays ks ns ord half);split;[|exact Sep];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;auto]]]]].
Qed.
Theorem insert_table_contents {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
table_contents s hp tab size stride a ->segments_avoid owns tab stride a ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key size cell ->exists b n,owns b n /\contained_word b n cell) ->
w2n key+size<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n tab ->
table_key_width size ->stride=8*lanes ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_contents t stop tab size stride new /\segments_avoid owns tab stride new /\
forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell.
Proof.
intros(Min & Ak & An & Ao & End & Shape) Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay & Head & Empty)|(p & q & Ready & Range & Twice)].
- assert(E:empty_owned_table s hp tab size stride owns).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj Lay(conj Head(conj Empty(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))). }
destruct(first_owned_table_insert s t tab hp size stride owns key value ret E Bounds H High M T K V Run)as(Ht & R & Frame).
destruct(unpack_owned_table _ _ _ _ _ _ R)as(new & Post & S).
exists hp,new;exact(conj Ht(conj A(conj(conj(N.le_refl _)High)(conj Post(conj S Frame))))).
- assert(L:owned_heap_table s hp tab size stride(separated_segments owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
destruct(insert_around_segments s t tab hp key value ret size stride lanes owns L Bounds Query Fit H A High Base Width Str M T K V Run)
as((stop & P & Al & Span & R) & Frame).
destruct(unpack_owned_table _ _ _ _ _ _ R)as(new & Post & S);exists stop,new;exact(conj P(conj Al(conj Span(conj Post(conj S Frame))))).
Qed.
End Qzc07.

Module Qzc08.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz676 Qz16b Qz158 Qz6a5 Qz672 Qz189 Qz184.
Import Qzc06.
Import Qzc07.
Record table_instance:={table_address:word 64;table_bytes:N;table_lanes:N;table_arrays_at:table_arrays}.
Definition table_stride r:=8*table_lanes r.
Definition instance_segments r:=array_segments(table_address r)(table_stride r)(table_arrays_at r).
Definition instance_ready {F}(s:state 64 F)hp r:=
sourceBase<=w2n(table_address r) /\table_key_width(table_bytes r) /\8<=table_stride r /\
table_contents s hp (table_address r)(table_bytes r)(table_stride r)(table_arrays_at r).
Definition apart_from (F:word 64->N->Prop) r:=forall b n c k,F b n ->instance_segments r c k ->segment_apart b n c k.
Lemma apart_as_segments owns r:apart_from owns r <->segments_avoid owns(table_address r)(table_stride r)(table_arrays_at r).
Proof.
split.
- intros A b n Own;unfold table_outside_segment;repeat split;apply(A b n _ _ Own);unfold instance_segments,array_segments,table_segment;auto 6.
- intros A b n c k Own Seg;destruct(A b n Own)as(Head & Keys & Nodes & Ord);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
Lemma apart_instances r q:apart_from(instance_segments r)q ->apart_from(instance_segments q)r.
Proof. intros A b n c k B C;destruct(A c k b n C B);unfold segment_apart;auto. Qed.
Definition instance_group {F}(s:state 64 F)hp (owns:word 64->N->Prop) rows:=
(forall r,List.In r rows ->instance_ready s hp r /\apart_from owns r) /\
forall r q,List.In r rows ->List.In q rows ->table_address r<>table_address q ->apart_from(instance_segments q)r.
Definition other_segments (owns:word 64->N->Prop) rows (b:word 64)(n:N):Prop:=
owns b n \/exists r,List.In r rows /\instance_segments r b n.
Definition replace_arrays r a:=Build_table_instance(table_address r)(table_bytes r)(table_lanes r)a.
Theorem insert_in_table_group {F}(s t:state 64 F)hp owns r rows key value ret:
instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros(Items & Pairs) Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as((Base & Width & Wide & Rep) & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
destruct(insert_table_contents s t hp (table_address r)(table_bytes r)(table_stride r)(table_lanes r)(table_arrays_at r)(other_segments owns rows) key value ret
Rep (proj1(apart_as_segments _ _)Full) Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop & a & P & Al & Span & New & S & Frame).
set(fresh:=replace_arrays r a).
assert(Apart:apart_from(other_segments owns rows)fresh)by(apply(proj2(apart_as_segments _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[|exact Frame]]]].
split.
- intros q [<-|In].
+ split;[exact(conj Base(conj Width(conj Wide New)))|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(table_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.
End Qzc08.

Module Qzc09.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz16b Qz158 Qz672 Qz189 Qz184.
Import Qzc06.
Import Qzc07.
Import Qzc08 Qzc01 Qz6a5 Qz676.
Definition address_table tab a:=Build_table_instance tab 20 3 a.
Lemma instance_span {F}(s:state 64 F)hp r b n:instance_ready s hp r ->instance_segments r b n ->
w2n(table_address r)<=w2n b /\w2n b+n<=w2n hp.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape)Seg.
assert(L:exists p,insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))p(table_bytes r)(table_stride r)(array_capacity(table_arrays_at r))).
{ destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(p & (Head & NodeEnd & OrdEnd) & Key & KeyEnd & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma instance_grow_floor {F}(s:state 64 F)hp stop r:instance_ready s hp r ->w2n hp<=w2n stop ->instance_ready s stop r.
Proof. intros(Base & Width & Wide & Min & Ak & An & Ao & End & R) Grow;split;[exact Base|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact R]]]]]]]]. Qed.
Lemma initial_address_instance {F}(s:state 64 F)hp tab owns:
empty_owned_table s hp tab 20 24 owns ->sourceBase<=w2n tab ->
exists a,instance_ready s hp(address_table tab a) /\apart_from owns(address_table tab a).
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep)Base.
exists(Build_table_arrays ks ns ord h);split;[|apply(proj2(apart_as_segments _ _));exact Sep].
split;[exact Base|split;[unfold table_key_width;auto|split;[change(8<=24);lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;auto]]]]].
Qed.
Lemma block_address_instance {F}(s:state 64 F)hp bs tab owns:owned_block_read_layout s hp bs tab owns ->
exists a,instance_ready s hp(address_table tab a) /\apart_from owns(address_table tab a).
Proof.
intros(_ & _ & Low & Gap & _ & _ & Shape).
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in Low;unfold sourceBase;lia).
destruct Shape as[E|L];[exact(initial_address_instance _ _ _ _ E Base)|].
destruct(unpack_owned_table _ _ _ _ _ _ L)as(a & Contents & Sep);exists a;split;[|apply(proj2(apart_as_segments _ _));exact Sep].
split;[exact Base|split;[unfold table_key_width;auto|split;[change(8<=24);lia|exact Contents]]].
Qed.
Lemma address_instance_as_table {F}(s:state 64 F)hp tab a owns:
instance_ready s hp(address_table tab a) ->apart_from owns(address_table tab a) ->
empty_owned_table s hp tab 20 24 owns \/owned_heap_table s hp tab 20 24(separated_segments owns tab 24).
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & Shape) Apart;pose proof(proj1(apart_as_segments _ _)Apart)as Sep.
destruct Shape as[(L & Head & Root)|(p & q & R & Range & Twice)];[left|right].
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj L(conj Head(conj Root(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj R(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))).
Qed.
End Qzc09.

Module Qzc0a.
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

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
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
Import Qz8ed Qz6ac Qz8ec.
Import Qz8ee Qz8d4.
Lemma trim_to_last_record {F}(s:state 64 F) base hi endp lastlo rows row:
records_in_order s base lastlo endp [row] ->
forall lo,records_in_order s base lo hi (rows++[row]) ->
w2n lo<=w2n endp /\records_in_order s base lo endp (rows++[row]).
Proof.
intros Last;induction rows as[|r rs IH];intros lo All.
- destruct Last as(t & stop & L & Rec & U & Tail).
destruct All as(t' & stop' & L' & Rec' & _).
destruct Rec as((D & Slot) & Size & Empty);destruct Rec' as((_ & Slot') & _).
rewrite Slot in Slot';injection Slot' as <-.
split;[lia|];exists t,stop;split;[exact L'|split;[exact(conj (conj D Slot)(conj Size Empty))|auto]].
- destruct All as(t & stop & Low & Rec & Bound & More).
destruct(IH stop More)as(Fit & Kept);pose proof(proj1(proj2 Rec))as Span.
split;[lia|];exists t,stop;exact(conj Low(conj Rec(conj Fit Kept))).
Qed.
Theorem state_init_tables_before_key {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base key,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord key) /\
sourceBase<=w2n base /\w2n base+80<=w2n(heap_next base(n2w 80)) /\
records_in_order t base (heap_next base(n2w 80)) key (block_rows++[account_index_table]).
Proof.
intros M A Run;destruct(state_init_record_tables s t ret M A Run)as(base & stop & B & Low & H & Align & Room & Tables).
destruct(state_init_table_before_key s t ret M A Run)as(owner & lo & key & Bind & K & Bound & Last).
rewrite B in Bind;injection Bind as <-.
destruct(trim_to_last_record t base stop key lo block_rows account_index_table Last _ Tables)as(High & Ready).
exists base,key;split;[exact B|split;[exact K|split;[exact Low|split;[|exact Ready]]]].
assert(Available:w2n(n2w 80:word 64)<=w2n (heap_limit-base)%w).
{ rewrite word_sub_w2n by(apply WORD_LS;lia);change(80<=w2n heap_limit-w2n base);lia. }
exact(heap_next_room base (n2w 80) ltac:(lia) Available).
Qed.
End Qzc0a.

Module Qzc0b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8ee Qz8f2.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=
empty_owned_table s hp tab 20 24 no_segments /\w2n tab+88<=w2n(block_key_address bs) /\
empty_owned_table s (block_key_address bs) tab 20 24 no_segments.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:
bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E & Bound & Tight) Grow Dom Cells;split;[exact(empty_header_transport _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(empty_header_transport _ _ _ _ _ _ _ _ Tight (N.le_refl _) Dom Cells)]].
Qed.
Import Qz6a8 Qzc0a Qzbb2 Qz8f2.
Definition initial_block_tables {F}(s:state 64 F) (bs:word 64):=
w2n bs+80<=w2n(heap_next bs(n2w 80)) /\w2n bs+80<=w2n(block_key_address bs) /\
records_in_order s bs (heap_next bs(n2w 80)) (block_key_address bs) (block_rows++[account_index_table]).
Lemma initial_block_tables_frame {F}(s t:state 64 F) bs:
initial_block_tables s bs ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n(block_key_address bs) ->memory t a=memory s a) ->
initial_block_tables t bs.
Proof.
intros (Low & Top & Rows) Dom Keep;split;[exact Low|split;[exact Top|]].
apply(records_in_interval s t _ _ _ _ Dom);[lia| |exact Keep|exact Rows].
intros r InR;assert(B:record_offset r+8<=80).
{ apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. } lia.
Qed.
Theorem initialized_attempt_block_tables input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
exists bs hp,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\heap_ptr_at st hp /\
w2n(block_key_address bs)+64<=w2n hp /\initial_block_tables st bs.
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
pose proof(installed_initializer_arenas input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(state_init_tables_before_key _ _ _ Mi Ar Run)as(bs & key & G & K & Low & Start & Rows).
destruct(state_init_key_address _ _ _ Mi Ar Run)as(bs' & B2 & Addr);rewrite G in B2;injection B2 as <-;rewrite K in Addr;injection Addr as ->.
destruct(returned_initializer_key_floor start _ _ _ M (declaration_base _ _ _ D) E Run)as(w & Kw & stop & Ptr & Floor & Fits).
change(FLOOKUP(globals last)sk_key=Some(ValWord w))in Kw;rewrite K in Kw;injection Kw as <-.
pose proof Rows as(tab & endp & Below & Rec & End & _);pose proof(proj1(proj2 Rec)).
exists bs,stop;split;[exact G|split;[exact Ptr|split;[lia|split;[exact Start|split;[lia|exact Rows]]]]].
Qed.
End Qzc0b.

Module Qzc0c.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz16b Qz158 Qz672 Qz189 Qz184.
Import Qzc06.
Import Qzc07.
Import Qzc08 Qzc01 Qz6a5 Qz676.
Import Qzc09 Qz6a6 Qz6aa Qzc0b.
Definition row_compatible r:=table_key_width(record_key_size r) /\8<=record_stride r /\record_stride r=8*(record_stride r/8).
Lemma block_row_compatible r:List.In r(block_rows++[account_index_table]) ->row_compatible r.
Proof. cbn[block_rows account_index_table app List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Lemma empty_row_instance {F}(s:state 64 F) tab stop row:
sourceBase<=w2n tab ->row_compatible row ->
empty_owned_table s stop tab(record_key_size row)(record_stride row)no_segments ->
exists item,table_address item=tab /\table_bytes item=record_key_size row /\table_stride item=record_stride row /\instance_ready s stop item.
Proof.
intros Base (Width & Wide & Eq)(ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _).
set(r:=Build_table_instance tab (record_key_size row)(record_stride row/8)(Build_table_arrays ks ns ord half)).
assert(Str:table_stride r=record_stride row)by exact(eq_sym Eq).
exists r;split;[reflexivity|split;[reflexivity|split;[exact Str|]]].
unfold instance_ready;rewrite Str;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(conj Min(conj Ak(conj An(conj Ao(conj End(or_introl(conj Layout(conj Head Empty)))))))).
Qed.
Fixpoint ordered_instances {F}(s:state 64 F)(lo hi:word 64)(items:list table_instance):Prop:=
match items with []=>w2n lo<=w2n hi |r::rs=>exists stop,w2n lo<=w2n(table_address r) /\
w2n(table_address r)+88<=w2n stop /\instance_ready s stop r /\ordered_instances s stop hi rs end.
Definition represents_block_row {F}(s:state 64 F)bs row item:=
leaf_table_slot s bs(record_offset row)(table_address item) /\table_bytes item=record_key_size row /\table_stride item=record_stride row.
Lemma record_instances {F}(s:state 64 F)bs hi rows:forall lo,sourceBase<=w2n lo ->
(forall row,List.In row rows ->row_compatible row) ->records_in_order s bs lo hi rows ->
exists items,List.Forall2(represents_block_row s bs)rows items /\ordered_instances s lo hi items.
Proof.
induction rows as[|r rs IH];intros lo Base Check Records;[exists [];split;[constructor|exact Records]|].
destruct Records as(tab & stop & Low & (Slot & Span & Empty) & Top & More).
destruct(empty_row_instance s tab stop r ltac:(lia) (Check r(or_introl eq_refl)) Empty)as(item & Addr & Size & Str & Ready).
destruct(IH stop ltac:(lia) ltac:(intros q Q;apply Check;now right) More)as(items & Reps & Ordered).
exists(item::items);split;[constructor;[unfold represents_block_row;rewrite Addr;auto|exact Reps]|].
exists stop;rewrite Addr;auto.
Qed.
Lemma ordered_extent {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->w2n lo<=w2n hi.
Proof. induction items as[|r rs IH];intros lo H;[exact H|destruct H as(stop & L & Span & _ & Tail);specialize(IH stop Tail);lia]. Qed.
Lemma ordered_instance_range {F}(s:state 64 F)hi items:forall lo r,ordered_instances s lo hi items ->List.In r items ->
exists stop,w2n lo<=w2n(table_address r) /\w2n stop<=w2n hi /\instance_ready s stop r.
Proof.
induction items as[|p ps IH];intros lo r H Member;[contradiction|];destruct H as(hp & L & Span & Ready & Tail).
destruct Member as[<-|M];[exists hp;exact(conj L(conj(ordered_extent _ _ _ _ Tail)Ready))|].
destruct(IH hp r Tail M)as(stop & Low & Top & Layout);exists stop;split;[lia|auto].
Qed.
Lemma ordered_rows_apart {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->forall r q,
List.In r items ->List.In q items ->table_address r<>table_address q ->apart_from(instance_segments q)r.
Proof.
induction items as[|p ps IH];intros lo H r q R Q Ne;[contradiction|].
destruct H as(hp & Low & Bound & Ready & Tail);destruct R as[<-|R],Q as[<-|Q];[contradiction| | |exact(IH hp Tail r q R Q Ne)].
- destruct(ordered_instance_range _ _ _ _ q Tail Q)as(stop & Bot & Top & I).
intros b n c k X Y;destruct(instance_span _ _ _ b n I X);destruct(instance_span _ _ _ c k Ready Y);right;lia.
- destruct(ordered_instance_range _ _ _ _ r Tail R)as(stop & Bot & Top & I).
intros b n c k X Y;destruct(instance_span _ _ _ b n Ready X);destruct(instance_span _ _ _ c k I Y);left;lia.
Qed.
Theorem ordered_instance_group {F}(s:state 64 F)lo hi hp items (owns:word 64->N->Prop):
ordered_instances s lo hi items ->w2n hi<=w2n hp ->
(forall b n,owns b n ->w2n b+n<=w2n lo \/w2n hi<=w2n b) ->instance_group s hp owns items.
Proof.
intros H End Apart;split;[|exact(ordered_rows_apart _ _ _ _ H)].
intros r InR;destruct(ordered_instance_range _ _ _ _ r H InR)as(stop & Low & Top & Ready).
split;[apply(instance_grow_floor s stop hp r Ready);lia|intros b n c k Owned Seg;destruct(instance_span _ _ _ _ _ Ready Seg);destruct(Apart b n Owned);unfold segment_apart;intuition lia].
Qed.
End Qzc0c.

Module Qzc0d.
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
Import Qz884 Qz8d4 Qz6a3 Qz6a5 Qz6a4 Qzbfc Qz679 Qzc0c Qzc08 Qz184 Qz4a Qz5 Qz3 Qz1 Qz18 Qz81 Qz54 Qz17c Qz4f Qz159 Qz150 Qz1c6 Qzc06 Qz670 Qz5ba Qz76 Qzd4 Qz6a2 Qzc09.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_cache_row:=Build_record_table 32 32 32 32.
Definition install_witness_cache:=install_field (strlit "ws") witness_cache_row.
Definition witness_cache_initializer:=
DecCall(strlit "t")One(strlit "htab_new")(constructor_operands 32 32)
(Seq install_witness_cache block_creation).

Example witness_cache_initializer_shape:
world_state_fields=
Seq(Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
witness_cache_initializer.
Proof. reflexivity. Qed.

Theorem witness_cache_installed_before_block {F}(s t:state 64 F)ws tab ret:
mapped s ->heap_ptr_at s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(witness_cache_initializer,s)=(Some(panSem.Return ret),t) ->
exists z hp item,
reached witness_cache_initializer s block_creation z /\
(exists last,evaluate(block_creation,z)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last) /\
heap_ptr_at z hp /\aligned 3 hp /\w2n tab+88<=w2n hp<=w2n heap_limit /\
FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws) /\leaf_table_slot z ws 32 tab /\
table_address item=tab /\table_bytes item=32 /\instance_ready z hp item.
Proof.
intros M H A Low Max Ws Before Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & rv & mid & last & Args & Lookup & Enter & Get & Post & Tail & End & _).
cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?call_entry)=_=>set(callee:=call_entry)in Get end.
destruct(returned_record_constructor callee mid tab 32 32 32 rv M H Low Max A eq_refl eq_refl eq_refl Get)
as(-> & hp & Table).
set(entry:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(W:has_word entry(strlit "t")tab)by apply bind_same.
assert(Keep:forallb(Qz17c.entry_ok (strlit "ws") field_constructors)(functions guestAst)=true /\
keeps_key (strlit "ws") field_constructors (function_body guestFn_htab_new)=true)
by(vm_compute;split;reflexivity).
assert(EntryWs:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
rewrite(run_keeps_key _ _ (proj1 Keep) (function_body guestFn_htab_new,callee) (proj1 M)(proj2 Keep) _ _ Get);exact Ws. }
destruct(returning_sequence install_witness_cache block_creation entry last ret eq_refl Tail)
as(z & Store & RunBlock).
change(created_table entry tab hp 32 32)in Table.
destruct(table_field_store entry z ws(strlit "ws")tab hp 40 witness_cache_row EntryWs W
ltac:(reflexivity) Before Table Store)as((Slot & Room & Empty) & G & _).
destruct(empty_row_instance z tab hp witness_cache_row Low ltac:(vm_compute;intuition congruence) Empty)
as(item & Address & Size & _ & Ready).
exists z,hp,item;split.
- eapply reached_child;[exact Post|apply seq_right_run;exact Store].
- split;[exists last;exact(conj RunBlock End)|].
destruct Table as(Ptr & Al & Span & _).
split;[unfold heap_ptr_at;rewrite G;exact Ptr|split;[exact Al|split;[exact Span|]]].
split;[now rewrite G|exact(conj Slot(conj Address(conj Size Ready)))].
Qed.


Definition witness_storage_cache {F}(s:state 64 F)hp ws item :=
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
leaf_table_slot s ws 32(table_address item) /\
table_bytes item=32 /\w2n ws+40<=w2n(table_address item) /\
instance_ready s hp item.

Lemma block_creation_retains_witness_cache {F}(s t:state 64 F)hp ws item ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
witness_storage_cache s hp ws item ->
evaluate(block_creation,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws item.
Proof.
intros M H Limit (Ws & (Domain & Pointer) & Size & Older & Ready) Run.
pose proof(table_run_floor s t block_creation _ (w2n hp)
ltac:(vm_compute;reflexivity) M (ex_intro _ hp(conj H(conj(N.le_refl _)Limit))) Run
(or_intror(ex_intro _ ret eq_refl)))as Credit.
destruct Credit as(stop & Ptr & Grow & Max).
assert(WordFrame:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below.
apply(allocate_field_tail (strlit "bs")80 block_state_fields
ltac:(discriminate) ltac:(reflexivity) block_state_fields_preserve_input s t a ret M
(ex_intro _ hp(conj H(conj Below Limit))) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:keeps_key (strlit "ws") field_constructors block_creation=true)by(vm_compute;reflexivity).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(run_keeps_key _ _ world_state_unchanged_by_tables (block_creation,s)(proj1 M) Keep _ _ Run);exact Ws|].
split.
- split;[now rewrite Dom|unfold gas_cell in *;rewrite WordFrame;[exact Pointer|]].
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes item) _
Contents Grow Width eq_refl Dom Byte _).
intros b len a Region Cell;apply WordFrame.
pose proof(table_contents_segments s hp _ _ _ _ Contents Base Wide b len Region)as(_ & _ & Fit).
unfold contained_word in Cell;lia.
Qed.
End Qzc0d.

Module Qzc0e.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz67 Qz4f Qz8c Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz51 Qz50 Qz64.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition hash_store (off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.

Local Lemma tag_after_hash_fields {F}(s t:state 64 F) base digest ret:
has_word s(strlit "nd")base ->has_word s(strlit "hash")digest ->
w2n base+32<=dimword 64 ->
evaluate(node_tail guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0)))
(Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)=
(Some(panSem.Return ret),t))in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & R1).
destruct(return_after_store _ _ _ _ _ _ R1)as(v & Put8 & R2).
destruct(return_after_store _ _ _ _ _ _ R2)as(w & Put16 & R3).
destruct(return_after_store _ _ _ _ _ _ R3)as(z & Put24 & Exit).
pose proof(increment_eval _ _ _ (n2w 0) Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(stored_word s u _ (Const(n2w 0)) _ (n2w 0) Address eq_refl Put)as(_ & Tag & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lu & _).
destruct(store_keeps_bindings _ _ _ _ Put8)as(Lv & _).
destruct(store_keeps_bindings _ _ _ _ Put16)as(Lw & _).
assert(U:has_word u(strlit "nd")base)by(unfold has_word;rewrite Lu;exact Nd).
assert(V:has_word v(strlit "nd")base)by(unfold has_word;rewrite Lv,Lu;exact Nd).
assert(W:has_word w(strlit "nd")base)by(unfold has_word;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn [loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(stored_word u v _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 8)U)eq_refl Put8)as(_ & _ & Keep8).
destruct(stored_word v w _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 16)V)eq_refl Put16)as(_ & _ & Keep16).
destruct(stored_word w z _ _ _ _ (increment_eval _ _ _ (n2w 24)W)D Put24)as(_ & _ & Keep24).
rewrite evaluate_eqn in Exit;cbn [evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _ <-;change(memory z base=panSem.Word(n2w 0)).
rewrite Keep24,Keep16,Keep8;[exact Tag| | |];
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.

Theorem returned_hashed_constructor_tag {F}(s t:state 64 F) base digest ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit ->has_word s(strlit "hash")digest ->
evaluate(function_body guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & [= <-] & Look & Call & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 32)val C
eq_refl Call)as(addr & Hp & Room & High & -> & _ & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(memory final base=panSem.Word(n2w 0)).
apply(tag_after_hash_fields entry final base digest ret).
- apply bind_same.
- apply bind_other;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt heap_limit);lia.
- exact Tail.
Qed.
End Qzc0e.

Module Qzc0f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz9a.
Import Parameters.
Import Qz344 Qz9b Qzc0e.
Definition resolved_hash_tag {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->
ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0).

Theorem resolve_step_tag {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
resolved_hash_tag t out.
Proof.
intros M Ptr O E;unfold function_body in E;cbn [guestFn__resolve_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & A & ->).
destruct (returned_decl _ _ _ _ _ _ _ A) as (err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_caught_rlp _ _ _ _ start y out (proj1 M) B) as (args & pc & ls & rt & v & z & _ & L & Run & Rest).
set (input:=set_locals ls (dec_clock start)) in *.
assert (Pre:framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof (item_framed _ _ _ _ L s input z hp fp sp v Pre Run) as Post.
destruct (returned_item_words _ _ _ _ input z v L (proj1 M) Run) as (tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set (parsed:=st) in * end.
assert (It:FLOOKUP (locals parsed) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total]))
by (unfold parsed;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as [Bytes|Inline].
2:{ destruct (return_four _ _ _ _ _ _ _ Inline) as (w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
intros ptr H _;discriminate H. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as <-;contradiction. }
assert (C:code parsed=guest_table) by exact (proj1 (proj1 Post)).
pose proof (after_mpt_guard _ _ _ parsed y out C Lookup) as DB.
destruct (returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof (database_lookup_frame _ _ _ _ DBL s (set_locals locals0 (dec_clock parsed)) looked hp fp sp val0 Post DBR) as PostDB.
match type of Cont with evaluate(_,?st)=_=>set (found:=st) in * end.
assert (IF:FLOOKUP (locals found) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply return_path_split in Cont;[|reflexivity];destruct Cont as [Miss|Hit].
2:{ destruct (return_four _ _ _ _ _ _ _ Hit) as (w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn [eval] in H;rewrite IF in H;injection H as <-.
intros ptr Eq _;discriminate Eq. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & Low & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP guest_table(strlit "node_new_hashed")=Some
([(strlit "hash",One)],(function_body guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(returned_hashed_constructor_tag st alloc hp hash node
Code (proj1 P) (proj1(proj2 O)) eq_refl Alloc)end. }
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End Qzc0f.

Module Qzc10.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzbd1 Qz378 Qzaff Qz973 Qz4a.

Open Scope N_scope.

Local Lemma witness_value_slots_fit kind off:
trie_value_offset kind=Some off ->off+16<=trie_block_bytes kind.
Proof. destruct kind;cbn [trie_value_offset trie_block_bytes];intro E;try discriminate E;injection E as <-;lia. Qed.

Theorem preserve_older_witness_values (before after:word 64->word_lab 64)
(base:word 64) lo hi kinds live:
trie_blocks(w2n base)live kinds ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
holds(witness_value_slices lo hi kinds live)after.
Proof.
intros (Fit & _) Values Frame n off In At.
pose proof(witness_value_slots_fit(kinds n)off At)as Slot.
pose proof(Fit n In)as Bound.
assert(P:w2n(n+n2w off)%w+8<=w2n base).
{ rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Q:w2n(n+n2w(off+8))%w+8<=w2n base).
{ rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
change(trie_witness_span lo hi off(theWord(after(n+n2w off)%w))
(theWord(after(n+n2w(off+8))%w))).
rewrite(Frame _ P),(Frame _ Q);exact(Values n off In At).
Qed.

Theorem publish_witness_values (before after:word 64->word_lab 64)
(base:word 64) lo hi kinds live kind:
trie_blocks(w2n base)live kinds ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
(forall off,trie_value_offset kind=Some off ->
trie_witness_span lo hi off(theWord(after(base+n2w off)%w))
(theWord(after(base+n2w(off+8))%w))) ->
holds(witness_value_slices lo hi (extended_kind kinds base kind)(fun n=>live n \/n=base))after.
Proof.
intros Layout Values Frame Value.
pose proof(preserve_older_witness_values before after base lo hi kinds live Layout Values Frame)as Old.
intros n off [In| ->] At.
- assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit & _);specialize(Fit base In).
destruct(kinds base);cbn [trie_block_bytes]in Fit;lia. }
unfold extended_kind in At;destruct(decide _)as[E|_];[contradiction|exact(Old n off In At)].
- apply Value;unfold extended_kind in At;destruct(decide _)as[_|Ne];[exact At|contradiction].
Qed.

Lemma fresh_witness_leaf_value (m:word 64->word_lab 64) base lo hi ptr len:
m(base+n2w 48)%w=panSem.Word ptr ->m(base+n2w 56)%w=panSem.Word len ->
lo<=w2n ptr ->w2n ptr+w2n len<=hi ->
forall off,trie_value_offset leaf_block=Some off ->
trie_witness_span lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros P Len L U off At;cbn [trie_value_offset]in At;injection At as <-.
change(48+8)with 56;rewrite P,Len;right;exact(conj L U).
Qed.

Lemma fresh_witness_branch_value (m:word 64->word_lab 64) base lo hi:
m(base+n2w 168)%w=panSem.Word(n2w 0) ->
forall off,trie_value_offset branch_block=Some off ->
trie_witness_span lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros Zero off At;cbn [trie_value_offset]in At;injection At as <-.
change(160+8)with 168;rewrite Zero;left;split;reflexivity.
Qed.
End Qzc10.

Module Qzc11.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz6b Qz69 Qz18 Qzd4 Qz1c5 Qz1 Qz41.
Open Scope N_scope.

Definition descriptor_offset_expr table i off:exp 64:=
if off =? 0 then Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)]]
else Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)];Const(n2w off)].
Definition item_descriptor_args table i:=
[panLang.Load One(descriptor_offset_expr table i 0);panLang.Load One(descriptor_offset_expr table i 8)].

Lemma evaluated_descriptor_offsets {F}(s:state 64 F)table arr i:
has_word s table arr ->
eval s(descriptor_offset_expr table i 0)=Some(ValWord(slice_address arr(n2w i))) /\
eval s(descriptor_offset_expr table i 8)=Some(ValWord(slice_address arr(n2w i)+n2w 8)%w).
Proof.
intro A;unfold descriptor_offset_expr;cbn[N.eqb eval extra.OPT_MMAP];rewrite !A.
unfold slice_address,indexed_word.
change(Some(ValWord(arr+(n2w i*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w i*n2w 16)%w) /\
Some(ValWord(arr+(n2w i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w i*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.

Theorem returned_item_from_descriptor {F}(s t:state 64 F) table arr i count lo hi
args code_body ls shape out:
mapped s ->has_word s table arr ->bounded_descriptors s arr count lo hi ->
i<count ->hi<dimword 64 ->
extra.OPT_MMAP(eval s)(item_descriptor_args table i)=Some args ->
lookup_code(code s)(strlit "rlp_item")args=Some(code_body,(ls,shape)) ->
evaluate(code_body,set_locals ls(dec_clock s))=(Some(panSem.Return out),t) ->
exists tag payload size total,
out=panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total] /\
lo<=w2n payload /\w2n payload+w2n size<=hi.
Proof.
intros Map A Desc Index Ceiling Args Lookup Run.
destruct(Desc i Index)as(src & bytes & (Ptr & Len) & Low & _ & Span).
destruct(evaluated_descriptor_offsets s table arr i A)as(P & L).
unfold item_descriptor_args in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(descriptor_offset_expr table i 0)))as[a|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(descriptor_offset_expr table i 8)))as[b|]eqn:S in Args;[injection Args as <-|discriminate].
destruct(scalar_load_word _ _ _ R)as(p & ->);destruct(scalar_load_word _ _ _ S)as(n & ->).
pose proof(read_cell_word _ _ _ _ P R)as W;rewrite Ptr in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ L S)as W;rewrite Len in W;injection W as <-.
rewrite(proj1 Map)in Lookup.
destruct(item_slice_contained src bytes out hi
(guest_item_slice src bytes code_body ls shape (dec_clock s) t out Map Lookup Run) Span Ceiling)
as(tag & payload & size & total & Result & Above & _ & _ & _ & Fit).
exists tag,payload,size,total;split;[exact Result|split;lia].
Qed.
End Qzc11.

Module Qzc12.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz90b Qz67 Qz4f Qz1 Qz3 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem allocated_trie_leaf_values {F}(s t:state 64 F) hp nib nlen ptr len ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t hp=panSem.Word(n2w 1) /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len.
Proof.
intros C Hp Nibble Nibbles P L Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & allocated & last & Args & Look & Alloc & Tail & ->).
change(Some[ValWord(n2w 64:word 64)]=Some args)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(allocate_entry:=st)in Alloc end.
destruct(heap_alloc_return allocate_entry allocated(n2w 64)val C eq_refl Alloc)
as(base & Base & _ & _ & -> & _ & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Hp in Base;injection Base as <-.
set(fields:=set_var(strlit "nd")(ValWord hp)(set_locals(locals s)allocated))in Tail.
assert(D:has_word fields(strlit "nd")hp)
by(unfold fields,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keep:forall k,k<>strlit "nd" ->FLOOKUP(locals fields)k=FLOOKUP(locals s)k).
{ intros k Other;unfold fields;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence. }
exact(leaf_tail_exact fields last hp nib nlen ptr len ret D
ltac:(unfold has_word;rewrite Keep by discriminate;exact Nibble)
ltac:(unfold has_word;rewrite Keep by discriminate;exact Nibbles)
ltac:(unfold has_word;rewrite Keep by discriminate;exact P)
ltac:(unfold has_word;rewrite Keep by discriminate;exact L) Tail).
Qed.
End Qzc12.

Module Qzc13.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qza6 Qzc11 Qz69 Qz90 Qz63 Qz9a Qz67 Qzc12 Qz1 Qz4f Qz8c Qz50 Qz51 Qz18 Qz68 Qz4f7 Qz3 Qz5 Qz971.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_witness_leaf_item:prog 64:=match leaf_arm with DecCall _ _ _ _ b=>b|_=>Skip end.
Local Example leaf_item_binding:
leaf_arm=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr")1) after_witness_leaf_item.
Proof. reflexivity. Qed.
Local Transparent guest_table.
Local Example leaf_constructor_lookup:
FLOOKUP guest_table(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(function_body guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem decoded_witness_leaf_fields {F}(s t:state 64 F) hp fp sp arr path path_len flag p n lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->bounded_descriptors s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1).
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(decode_leaf_node s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr") arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:Qz90.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & _ & _).
unfold after_witness_leaf_item in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:has_word make(strlit "nib")path /\has_word make(strlit "nlen")path_len /\
has_word make(strlit "vptr")ptr /\has_word make(strlit "vlen")len).
{ unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(allocated_trie_leaf_values make made hp path path_len ptr len result C (proj1 Pointers) A B X Y Construct)
as(_ & Ptr & Len).
pose proof(leaf_publishes_tag make made hp path path_len ptr len result C
(proj1 Pointers) A B X Y Construct)as Tag.
assert(Sc:scalar_bindings(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(leaf_fresh make made hp result C (proj1 Pointers) (proj1(proj2 Ordered)) Sc Construct)
as(-> & _ & _ & _).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:has_word leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:has_word leaf_entry(strlit "p")p /\has_word leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(return_after_store _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & _).
assert(Lf:has_word u(strlit "lf")hp)by(unfold has_word;now rewrite Lu).
assert(Nf:has_word u(strlit "n")n)by(unfold has_word;now rewrite Lu).
destruct(stored_word leaf_entry u _ (Var Local(strlit "p")) _ _ (increment_eval leaf_entry _ _ (n2w 8) Leaf) Pval First)as(_ & _ & Keep1).
destruct(stored_word u v _ (Var Local(strlit "n")) _ _ (increment_eval u _ _ (n2w 16) Lf) Nf Second)as(_ & _ & Keep2).
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off [->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End Qzc13.

Module Qzc14.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qze1 Qz17b.
Open Scope N_scope.
Import Qz5 Qz81 Qze1 Qz17b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Local preservation and return-freedom for fragments with exception handlers (try/catch). A
   local survives unless the fragment assigns it, binds it as a call result or as a handler's
   exception variable; Dec and DecCall restore their own binding on exit. *)
Definition normal_end {a}(r:option(result a)):=r=None \/r=Some Break \/r=Some Continue.
Fixpoint keeps_local(key:varname)(p:prog 64):bool:=match p with
| Assign Local x _|Primitive x _ _|ShMemLoad _ Local x _=>negb(bool_decide(key=x))
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>keeps_local key b
| Seq a b|If _ a b=>keeps_local key a && keeps_local key b
| Call(Some(d,h))_ _=>(match d with Some(Local,x)=>negb(bool_decide(key=x)) | _=>true end) &&
(match h with Some(_,(ev,b))=>negb(bool_decide(key=ev)) && keeps_local key b | None=>true end)
| _=>true end.
Fixpoint no_return(p:prog 64):bool:=match p with
| panLang.Return _|Call None _ _=>false
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>no_return b
| Seq a b|If _ a b=>no_return a && no_return b
| Call(Some(_,h))_ _=>match h with Some(_,(_,b))=>no_return b | None=>true end
| _=>true end.
Lemma res_var_lookup(m:fmap varname(v 64)) x o k:FLOOKUP(res_var m(x,o))k=if decide(x=k) then o else FLOOKUP m k.
Proof. destruct o as[w|];cbn [res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(x=k));reflexivity. Qed.
Lemma restore_key {F}(st u:state 64 F) x key:(x<>key ->FLOOKUP(locals u)key=FLOOKUP(locals st)key) ->
FLOOKUP(res_var(locals u)(x,FLOOKUP(locals st)x))key=FLOOKUP(locals st)key.
Proof. intros H;rewrite res_var_lookup;destruct(decide(x=key))as[<-|D];[reflexivity|exact(H D)]. Qed.
Lemma set_var_key {F}(s:state 64 F) x v key:x<>key ->FLOOKUP(locals(set_var x v s))key=FLOOKUP(locals s)key.
Proof. intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=key));[contradiction|reflexivity]. Qed.
Lemma neq_of_negb(key x:varname):negb(bool_decide(key=x))=true ->x<>key.
Proof. intros N E;subst;rewrite(proj2(bool_decide_spec(key=key))eq_refl)in N;discriminate N. Qed.
Theorem keeps_local_sound {F} key(x:prog 64*state 64 F):keeps_local key(fst x)=true ->
forall r t,evaluate x=(r,t) ->normal_end r ->FLOOKUP(locals t)key=FLOOKUP(locals(snd x))key.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros K r t E N.
assert(Desc:forall q u,child_run p st q u ->keeps_local key q=true ->forall rr v,evaluate(q,u)=(rr,v) ->normal_end rr ->
FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros q u Step Kq rr v Ev Nv;exact(IH(q,u)(child_decreases _ _ _ _ Step)Kq rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [keeps_local] in K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D]].
- (* Dec *) destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;cbn [set_locals locals].
apply restore_key;intros D;rewrite(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B N);exact(set_var_key st x val key D).
- (* Assign *) destruct(eval st e);[|injection E as <- <-;reflexivity];destruct(is_valid_value _ _ _ _);injection E as <- <-;[|reflexivity].
destruct vk;[exact(set_var_key st x _ key(neq_of_negb _ _ K))|reflexivity].
- (* Primitive *) destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];destruct(pan_primop _ _);[|injection E as <- <-;reflexivity].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[exact(set_var_key st x _ key(neq_of_negb _ _ K))|reflexivity].
- (* Seq *) apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L N).
+ rewrite(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E N);exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L(or_introl eq_refl)).
- (* If *) apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E N)|exact(Desc _ _ Step K2 _ _ E N)].
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_intror(or_introl eq_refl)))];
try solve[rewrite(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ _ E N);
exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_intror(or_intror eq_refl)))].
+ rewrite(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ _ E N).
exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_introl eq_refl)).
- (* Call *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
+ destruct(negb _)in E;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|reflexivity].
apply Bool.andb_true_iff in K as(K1 & _);exact(set_var_key _ name _ key(neq_of_negb _ _ K1)).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
apply Bool.andb_true_iff in K as(_ & Kh);apply Bool.andb_true_iff in Kh as(Ke & Kb).
rewrite(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)Kb _ _ E N).
exact(set_var_key _ binding _ key(neq_of_negb _ _ Ke)).
- (* DecCall *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-;cbn [set_locals locals].
apply restore_key;intros D;rewrite(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ _ Tail N).
exact(set_var_key _ x val key D).
- (* ShMemLoad *) destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(lookup_kvar Local x st)as[[[old]| | ]|];try solve[injection E as <- <-;reflexivity].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;
injection E as <- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D|exact(set_var_key _ x _ key(neq_of_negb _ _ K))].
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
Theorem no_return_sound {F}(x:prog 64*state 64 F):no_return(fst x)=true ->
forall r t,evaluate x=(r,t) ->forall v,r<>Some(panSem.Return v).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros K r t E w ->.
assert(Desc:forall q u,child_run p st q u ->no_return q=true ->forall v,evaluate(q,u)<>(Some(panSem.Return w),v)).
{ intros q u Step Kq v Ev;exact(IH(q,u)(child_decreases _ _ _ _ Step)Kq _ _ Ev w eq_refl). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [no_return] in K;try discriminate K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
- destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as -> _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as -> _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ E)|exact(Desc _ _ Step K2 _ E)].
- destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:v<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;try discriminate E;
try solve[exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ E)];
injection E as -> _;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ B).
+ exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct o as[[dst h]|];[|discriminate K].
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate E.
+ destruct(negb _)in E;[discriminate E|].
destruct dst as[[k name]|];[destruct(is_valid_value _ _ _ _)in E|];discriminate E.
+ destruct h as[[label[binding body]]|];[|discriminate E].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|discriminate E].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E].
apply Bool.andb_true_iff in Ok as[T V].
apply bool_decide_spec in T;exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)K _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try discriminate E.
destruct(_ && _)%bool eqn:Shp;[|discriminate E];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as -> _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ Tail).
Qed.
End Qzc14.

Module Qzc15.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz45 Qz46 Qz73 Qz90 Qz8f Qz72 Qz70 Qz6f Qz42 Qz1 Qz40 Qz64 Qz55 Qz4d Qz5 Qz3 Qz18 Qz69 Qz1c Qz63 Qzc14 Qzd0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation off_key:=(strlit "off").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation total_key:=(strlit "total").

Definition checked_count_loop:=While Qz45.count_guard Qz45.count_body.

Local Lemma count_frame_step {F}:@frame_program F Qz45.count_body.
Proof.
unfold Qz45.count_body,function_body;cbn [guestFn_rlp_list_count body].
rlp_frame_effect (@item_total_framed F).
Qed.

Local Lemma count_tail_index {F}(s t:state 64 F) count:
has_word s count_key count ->evaluate(count_tail,s)=(None,t) ->
has_word t count_key(count+n2w 1)%w.
Proof.
intros Count Run.
destruct(seq_done _ _ _ _ Run)as(u & Advance & Inc).
assert(C:has_word u count_key count).
{ unfold has_word in *;rewrite(framed_sound count_key (Assign Local off_key (Op Add [Var Local off_key;Var Local total_key])) eq_refl _ _ _ Advance Logic.I);exact Count. }
destruct(assignment_state _ _ _ _ Inc)as(v & Value & ->).
change(eval u (increment count_key(n2w 1))=Some v)in Value.
rewrite(increment_eval _ _ _ _ C)in Value;injection Value as <-.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma checked_count_iteration {F}(original s t:state 64 F) hp fp sp p rem off count:
Qz90.framed original s hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->has_word s off_key off ->
has_word s count_key count ->
w2n off<w2n rem ->w2n p+w2n rem<=w2n hp ->
evaluate(Qz45.count_body,s)=(None,t) ->
exists enc len,
observes_encoding original(p+off)%w enc len /\
w2n off+header_bytes enc<=w2n rem /\
0<w2n len /\w2n off+w2n len<=w2n rem /\
has_word t off_key(off+len)%w /\has_word t count_key(count+n2w 1)%w.
Proof.
intros Frame P Rem Off Count Less Bound Run.
pose proof(proj1 Frame)as M.
change(evaluate(DecCall total_key One(strlit "rlp_item_total")
[Op Add[Var Local ptr_key;Var Local off_key];Op Sub[Var Local len_key;Var Local off_key]]
count_tail,s)=(None,t))in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Lookup & Read & Tail & ->).
assert(Sub:eval s(Op Sub[Var Local len_key;Var Local off_key])=Some(ValWord(rem-off)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Rem,Off;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite(plus_vars _ _ _ _ _ P Off),Sub in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
destruct(observed_checked_item (dec_clock s) z (p+off)%w (rem-off)%w pc ls rt val M Lookup Read)
as(enc & len & Seen & Head & Val).
destruct(encoded_length_replay (dec_clock s) z (dec_clock s) (p+off)%w (rem-off)%w enc len pc ls rt val
M (proj1 M) Seen Seen Lookup Read)as(_ & _ & Positive & Fit).
assert(Left:w2n(rem-off)%w=w2n rem-w2n off)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;lia]).
rewrite Left in Head,Fit.
assert(Addr:w2n(p+off)%w=w2n p+w2n off)
by(unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt hp);lia).
pose proof Frame as(_ & (_ & Up & Floor & _) & _ & (Dom & Byte & Mem) & _).
assert(Back:unchanged_below(dec_clock s)original(w2n hp)).
{ split;[exact(eq_sym Dom)|split;[exact(eq_sym Byte)|intros a Low;exact(eq_sym(Mem a ltac:(lia)))]]. }
assert(Seen':observes_encoding original(p+off)%w enc len).
{ apply(encoding_below _ _ _ _ _ _ Back (w2n_lt hp));[rewrite Addr;lia|exact Seen]. }
set(mid:=set_var total_key val(set_locals(locals s)z))in Tail.
assert(O:has_word mid off_key off)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(T:has_word mid total_key len)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Val;reflexivity).
assert(C:has_word mid count_key count)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Count).
exists enc,len;split;[exact Seen'|split;[lia|split;[exact Positive|split;[lia|split]]]].
- exact(leave_word s u total_key off_key _ ltac:(discriminate)
(count_tail_updates mid u _ _ _ O T Tail(or_introl eq_refl))).
- exact(leave_word s u total_key count_key _ ltac:(discriminate)(count_tail_index mid u count C Tail)).
Qed.

Theorem checked_count_loop_layout {F}(original s t:state 64 F) hp fp sp p rem off i:
Qz90.framed original s hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->has_word s off_key(n2w off) ->
has_word s count_key(n2w i) ->i<=off<=w2n rem ->w2n p+w2n rem<=w2n hp ->
evaluate(checked_count_loop,s)=(None,t) ->
exists n,item_layout original p (w2n rem) off n /\
has_word t count_key(n2w(i+N.of_nat n)) /\i+N.of_nat n<=w2n rem.
Proof.
revert s t off i;intro s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t off i Frame P Rem Off Count Rank Bound Run.
assert(NOff:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt rem);lia).
assert(G:eval s Qz45.count_guard=Some(ValWord(if off<?w2n rem then n2w 1 else n2w 0))).
{ unfold Qz45.count_guard;cbn[eval];rewrite Off,Rem;cbn[ValWord word_cmp];rewrite word_lo_w2n,NOff;reflexivity. }
unfold checked_count_loop in Run at 1;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec off(w2n rem))as[Lt|Ge].
- cbn [negb] in Run;destruct(clock s=?0)eqn:Tick;[discriminate|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(Qz45.count_body,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(ordinary_code_sound Qz45.count_body eq_refl _ _ _ Step)as Exit;destruct r;contradiction || discriminate. }
destruct(checked_count_iteration original (dec_clock s) u hp fp sp p rem (n2w off)(n2w i)
Frame P Rem Off Count ltac:(lia) Bound Step)as(enc & len & Seen & Head & Positive & Within & Ou & Cu).
pose proof(evaluate_clock _ _ _ _ Step)as Earlier;cbn[clock set_clock dec_clock]in Earlier.
pose proof(count_frame_step original (dec_clock s) u hp fp sp None Frame Step Logic.I)as Next.
assert(Pu:has_word u ptr_key p)by(unfold has_word;rewrite(framed_sound ptr_key Qz45.count_body eq_refl _ _ _ Step Logic.I);exact P).
assert(Ru:has_word u len_key rem)by(unfold has_word;rewrite(framed_sound len_key Qz45.count_body eq_refl _ _ _ Step Logic.I);exact Rem).
rewrite NOff in Head,Within;rewrite <- (n2w_w2n len),word_add_n2w in Ou.
rewrite word_add_n2w in Cu.
destruct(IH(clock u)ltac:(lia) u eq_refl t (off+w2n len)(i+1)
Next Pu Ru Ou Cu ltac:(lia) Bound Run)as(n & Layout & Final & Cap).
exists(Datatypes.S n);split.
+ exact(layout_item original p (w2n rem) off len enc n Seen Head Positive Within Layout).
+ rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat n))with(i+1+N.of_nat n)by lia;exact(conj Final Cap).
- cbn [ValWord]in Run;rewrite(proj2(bool_decide_spec _)eq_refl)in Run;injection Run as <-.
assert(Eq:off=w2n rem)by lia;subst off.
exists O;split;[apply layout_end|rewrite N.add_0_r;split;[exact Count|lia]].
Qed.

Local Transparent guest_table.
Local Example list_count_entry:
FLOOKUP guest_table(strlit "rlp_list_count")=
Some([(ptr_key,One);(len_key,One)],(function_body guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem returned_list_count_layout {F}(s t:state 64 F) hp fp sp p rem pc ls sh out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n p+w2n rem<=w2n hp ->
lookup_code guest_table(strlit "rlp_list_count")[ValWord p;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
exists n,out=ValWord(n2w(N.of_nat n)) /\item_layout s p (w2n rem) 0 n /\N.of_nat n<dimword 64.
Proof.
intros Map Arena Ord Bound Lookup Run.
unfold lookup_code in Lookup;rewrite list_count_entry in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
unfold function_body in Run;cbn [guestFn_rlp_list_count body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & [= <-] & C & _).
destruct(returned_decl _ _ _ _ _ _ _ C)as(w & z & [= <-] & D & _).
lazymatch type of D with evaluate(_,?x)=_=>set(entry:=x)in * end.
change(evaluate(Seq checked_count_loop(panLang.Return(Var Local count_key)),entry)=(Some(panSem.Return out),z))in D.
destruct(seq_return_after _ _ _ _ _ (fun a b w E=>no_return_sound (checked_count_loop,a) eq_refl _ _ E w eq_refl) D)as(last & Loop & Return).
assert(Frame:Qz90.framed s entry hp fp sp)by(split;[exact Map|split;[exact Ord|split;[exact Arena|split;[exact(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))|exact(fun a H=>eq_refl)]]]]).
assert(P:has_word entry ptr_key p)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:has_word entry len_key rem)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O:has_word entry off_key(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry count_key(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(checked_count_loop_layout s entry last hp fp sp p rem 0 0 Frame P L O N ltac:(lia) Bound Loop)
as(n & Layout & Number & Cap).
rewrite N.add_0_l in Number.
pose proof(returned_expression _ _ _ _ Return)as V;change(has_word last count_key(n2w(N.of_nat n)))in Number.
change(FLOOKUP(locals last)count_key=Some out)in V;unfold has_word in Number;rewrite Number in V;injection V as <-.
exists n;split;[reflexivity|split;[exact Layout|]].
pose proof(w2n_lt rem);lia.
Qed.
End Qzc15.

Module Qzc16.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc15 Qz9f Qz374 Qz73 Qz69 Qz6a Qz90 Qz8f Qz8e Qz70 Qz63 Qz4f Qz18 Qz1 Qz67 Qz4d Qz42 Qz5 Qz3 Qzd0 Qz4f7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").

Theorem returned_slice_descriptors {F}(s t:state 64 F) hp fp sp p rem out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->w2n p+w2n rem<=w2n hp ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\
bounded_descriptors t hp (w2n count) (w2n p) (w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(bounded_slices_frame s t hp fp sp out Map Arena Ord Run)as(count & Result & CountBound & _).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold function_body in Run;cbn [guestFn_rlp_list_to_slices body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & number & counted & u & Args & Look & Check & Allocate & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;
change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as <-.
rewrite(proj1 Map)in Look.
destruct(returned_list_count_layout (dec_clock s) counted hp fp sp p rem pc ls sh number
Map Arena Ord Bound Look Check)as(n & -> & Layout & Small).
set(size:=n2w(N.of_nat n):word 64)in *.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:Qz90.framed s e hp fp sp)
by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(list_count_framed _ _ _ _ Look s e counted hp fp sp (ValWord size) Pre Check)
as(Mapped & _ & Pointer & Below & _).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Allocate)as(ws & b & l & rt & val & allocated & y & Bytes & Lookup & Alloc & Init & ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as <-.
assert(C:code start=guest_table)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(alloc_array_call _ _ _ _ (dec_clock start) allocated hp fp sp val C Pointer Ord Lookup Alloc)
as(-> & Room & _ & _ & Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i & z & [= <-] & Init2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off & finish & [= <-] & End & ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in * end.
change(evaluate(Seq slices_loop(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)=
(Some(panSem.Return out),finish))in End.
destruct(seq_return_after _ _ _ _ _ (while_without_return _ slice_iteration eq_refl) End)as(last & Loop & Return).
assert(A:has_word entry array_key hp)by(unfold entry,array,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word entry(strlit "i")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:has_word entry(strlit "off")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry count_key size)by(unfold entry,array,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:has_word entry ptr_key p)by(unfold entry,array,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(framed_sound array_key slices_loop eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(framed_sound count_key slices_loop eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(returned_expression _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:unchanged_below(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
destruct Below as(D & B & Low).
pose proof Ord as(_ & Up & Floor & _).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room
by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(heap_next hp(n2w(w2n size*16))));lia. }
pose proof(descriptor_loop_layout (dec_clock s) p (w2n rem) 0 n Layout
entry hp 0 (N.of_nat n) (w2n p) (w2n p+w2n rem)
Code Mem ltac:(intros j Bad;lia) (N.le_refl _) (N.le_refl _)
ltac:(pose proof(w2n_lt hp);lia) Bound Span ltac:(lia) A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own & _).
exists size;split;[exact Result|rewrite Size].
pose proof(returned_empty_locals _ _ _ _ Return)as Same.
pose proof(f_equal (@memory _ _) Same:memory finish=memory last)as LastMemory.
intros j Index;destruct(Own j Index)as(src & bytes & Cells & Range).
exists src,bytes;split;[|exact Range].
unfold descriptor in *;change(memory finish(slice_address hp(n2w j))=panSem.Word src /\
memory finish(slice_address hp(n2w j)+n2w 8)%w=panSem.Word bytes).
now rewrite LastMemory.
Qed.
End Qzc16.

Module Qzc17.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qza3 Qzc16 Qz374 Qz69 Qz9f Qz63 Qz4f Qz18 Qz67 Qz1 Qz3 Qz5 Qz4d.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition witness_list_dispatch:prog 64:=
match list_site with DecCall _ _ _ _ (Dec _ _ _ b)=>b|_=>Skip end.
Definition witness_list_binding:prog 64:=
DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices")
[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))witness_list_dispatch).
Local Example witness_list_binding_shape:list_site=witness_list_binding.
Proof. reflexivity. Qed.

Local Transparent guest_table.
Local Example list_slices_lookup:
FLOOKUP guest_table(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code guest_table(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(function_body guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem returned_witness_list_descriptors {F}(s t:state 64 F) hp fp sp tag data len total lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(locals s)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord total]) ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<=w2n hp ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists (count:word 64)(entry final:state 64 F),
mapped entry /\slices_frame s entry hp fp sp(w2n count) /\
has_word entry(strlit "arr")hp /\bounded_descriptors entry hp (w2n count) lo hi /\
(forall k,k<>strlit "sl" ->k<>strlit "arr" ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k) /\
globals t=globals final /\memory t=memory final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord Item Low Fit Cap Run.
rewrite witness_list_binding_shape in Run;unfold witness_list_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & val & sliced & last & Args & Lookup & Slice & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Item in Args;change(Some[ValWord data;ValWord len]=Some args)in Args.
injection Args as <-.
rewrite(proj1 Map),list_slice_call_args in Lookup;injection Lookup as <- <- <-.
lazymatch type of Slice with evaluate(_,?u)=_=>set(slicer:=u)in Slice end.
set(Fields:=FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)).
assert(Env:locals slicer=Fields)by reflexivity.
assert(P:has_word slicer(strlit "p")data)by(unfold has_word;rewrite Env;unfold Fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:has_word slicer(strlit "len")len)by(unfold has_word;rewrite Env;unfold Fields;rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_slice_descriptors slicer sliced hp fp sp data len val Map Arena Ord P N ltac:(lia) Slice)
as(count & -> & Rows).
destruct(bounded_slices_frame slicer sliced hp fp sp _ Map Arena Ord Slice)
as(c2 & Eq & _ & Frame);injection Eq as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(arr & final & Read & Dispatch & ->).
cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;injection Read as <-.
lazymatch type of Dispatch with evaluate(_,?u)=_=>set(entry:=u)in * end.
assert(Sl:FLOOKUP(locals entry)(strlit "sl")=Some(panSem.RStruct[ValWord hp;ValWord count]))
by(unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Slice Map).
pose proof(decode_list_alternatives entry final hp count out(proj1 Me)Sl Dispatch)as Choice.
assert(A:has_word entry(strlit "arr")hp)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists count,entry,final;split;[exact Me|split;[exact Frame|split;[exact A|split;[|split;
[|exact(conj eq_refl(conj eq_refl Choice))]]]]].
- intros j J;destruct(Rows j J)as(p & n & Cell & Min & Nz & Max).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros k Diff1 Diff2;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide(strlit "arr"=k)),(decide(strlit "sl"=k));congruence.
Qed.

Import Qzab Qz6c Qz9a Qz90.

Theorem decoded_step_witness_rows_state {F}(s t:state 64 F) hp fp sp ptr rem lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")rem ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
(out=null_child /\arena_pointers t hp fp sp) \/
exists (count:word 64)(entry final:state 64 F),
let next:=heap_next hp(n2w(w2n count*16)) in
mapped entry /\arena_pointers entry next fp sp /\ordered_arenas next fp sp /\
w2n hp+w2n count*16<=w2n next /\
has_word entry(strlit "arr")hp /\bounded_descriptors entry hp (w2n count) lo hi /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")rem /\
memory t=memory final /\globals t=globals final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold function_body in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & last & _ & It & ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err & finish & _ & Err & ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in * end.
destruct(after_caught_rlp _ _ _ _ start finish _ (proj1 Map) Err)
as(args & body & ls & rt & value & parsed & Args & Look & Parse & Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as <-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:Qz90.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(full_framed _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)
as(Mapped & Order & Pointers & _ & _).
destruct(full_slice_endpoint ptr rem value
(guest_full_slice ptr rem body ls rt (dec_clock start) parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))
as(tag & data & len & -> & Lo & Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(before_list _ _ before finish out (proj1 Mapped) Tail)as[(Returned & ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))
by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_witness_list_descriptors before finish hp fp sp tag data len rem lo hi out
Mapped Pointers Order Item ltac:(lia) ltac:(lia) Cap List)
as(count & entry & final & M & (Size & Ap & Op & _) & Arr & Rows & Keep & Gl & Mem & Choice).
assert(Pe:has_word entry(strlit "p")ptr)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:has_word entry(strlit "n")rem)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj Mem(conj Gl Choice)))))))))).
Qed.
End Qzc17.

Module Qzc18.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz347 Qza3 Qza6 Qz344 Qz69 Qzc13 Qz1 Qz18 Qz63 Qz4a Qz3 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma older_heap_keeps_descriptors {F}(s t:state 64 F) arr count hp lo hi:
old_heap_words s t hp ->w2n arr+16*count<=w2n hp ->
bounded_descriptors s arr count lo hi ->bounded_descriptors t arr count lo hi.
Proof.
intros Old Fit Rows j J;destruct(Rows j J)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
unfold descriptor in *;rewrite !Old;[exact Cell| |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.




Import extra.
Import Ast.
Import Qzc17 Qzab Qzbd2 Qz4f.
End Qzc18.

Module Qzc19.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz18 Qz63 Qz4f Qz67 Qz4a Qza3 Qza6 Qz346 Qza9 Qza1 Qza5 Qz9a Qz68 Qz93 Qzc18 Qz69 Qz344 Qz8e1 Qz99.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition record_descriptor_array {F}(s:state 64 F) q arr count lo hi :=
memory s(q+n2w 24)%w=panSem.Word arr /\bounded_descriptors s arr count lo hi.

Local Lemma descriptor_field_write {F}(s t:state 64 F) q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.

Local Lemma scratch_branch_descriptor {F}(s t:state 64 F) hp fp sp br arr ptr len out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "br")br ->has_word s(strlit "arr")arr ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\
memory t(q+n2w 16)%w=panSem.Word br /\memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec2")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 16)%w=panSem.Word br /\memory u(q+n2w 24)%w=panSem.Word arr) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec2")q /\has_word entry(strlit "br")br /\
has_word entry(strlit "arr")arr /\has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & B & A & Ps & Ns).
destruct(initialized_branch_record entry u q br arr ptr len out Q B A Ps Ns Fit Tail)
as(Val & _ & _ & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(initialized_branch_pointer entry u q br arr ptr len out Q B A Ps Ns Tail).
- exact(descriptor_field_write entry u q (branch_writes br arr ptr len) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (branch_trace _ _ _ _ _ _ Q B A Ps Ns) Tail). }
destruct(scratch_record_footprint (strlit "rec2") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & Slots & _).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.

Theorem returned_witness_branch_fields {F}(s t:state 64 F) hp fp sp arr ptr len lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+272<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
bounded_descriptors s arr 17 lo hi ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 17 lo hi /\
memory t(q+n2w 16)%w=panSem.Word hp /\
memory t hp=panSem.Word(n2w 3) /\
(forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)).
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(branch_node_heap s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & br & z & u & [= <-] & L & Alloc & Tail & ->).
assert(Lookup:FLOOKUP guest_table(strlit "node_new_branch")=
Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:aligned 3 hp) by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(branch_fresh input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)as Fresh.
destruct(new_branch_fields input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)
as(Tag & Zero).
destruct(fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
destruct Fresh as(-> & Room & _ & _ & _).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:has_word entry(strlit "br")hp /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as(B & Arr & Ps & Ns).
assert(Code:code entry=guest_table)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(scratch_branch_descriptor entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)
as(q & Val & Node & Desc).
pose proof(branch_record_heap entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split]]].
- exact Desc.
- exact(older_heap_keeps_descriptors s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+ exact(Zero i ltac:(lia)).
+ rewrite frame_slot_offset by(pose proof(w2n_lt(heap_next hp(n2w 176)));lia);lia.
Qed.




Theorem returned_witness_extension_record {F}(s t:state 64 F) hp fp sp arr ptr len path plen flag lo hi out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
bounded_descriptors s arr 2 lo hi ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 2 lo hi /\
memory t(q+n2w 8)%w=panSem.Word(n2w 1).
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(extension_record_heap s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 8)%w=panSem.Word(n2w 1)) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec")q /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & A & Ps & Ns & Word).
destruct(initialized_extension_record entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val & _ & Tag & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q (extension_writes arr ptr len path plen) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail).
- exact Tag. }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & (Field & Tag) & _).
exists q;split;[exact Val|split;[split|rewrite Mem;exact Tag]].
- rewrite Mem;exact Field.
- exact(older_heap_keeps_descriptors s t arr 2 hp lo hi Keep Space Rows).
Qed.
End Qzc19.

Module Qzc1a.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qz62 Qzc19 Qzbe5 Qz69 Qz973 Qz378 Qz4a.

Open Scope N_scope.

Definition witness_record_rows (frame:witness_frame):N:=
match frame with ExtensionFrame=>2|BranchFrame _=>17 end.

Definition witness_record_branch {F}(s:state 64 F) kinds (live:word 64->Prop)
(at_record:word 64) frame :=
match frame with
|ExtensionFrame=>True
|BranchFrame _=>exists br,live br /\kinds br=branch_block /\
memory s(at_record+n2w 16)%w=panSem.Word br
end.

Fixpoint active_witness_records {F}(s:state 64 F) (hp:word 64) lo hi kinds live
(top:word 64) (frames:list witness_frame):Prop:=
match frames with
|[]=>True
|frame::rest=> exists arr prev,
w2n arr+16*witness_record_rows frame<=w2n hp /\
record_descriptor_array s top arr (witness_record_rows frame)lo hi /\
witness_record_branch s kinds live top frame /\
memory s top=panSem.Word prev /\active_witness_records s hp lo hi kinds live prev rest
end.

Fixpoint active_witness_record_cell (m:word_heap) (top:word 64) (frames:list witness_frame) (addr:word 64):Prop:=
match frames with
|[]=>False
|_::rest=>
addr=top \/addr=(top+n2w 16)%w \/addr=(top+n2w 24)%w \/
exists prev,m top=panSem.Word prev /\active_witness_record_cell m prev rest addr
end.

Theorem preserve_active_witness_records {F}(s t:state 64 F) old_heap new_heap lo hi
kinds live kinds' live' top frames:
active_witness_records s old_heap lo hi kinds live top frames ->w2n old_heap<=w2n new_heap ->
(forall n,live n ->live' n /\kinds' n=kinds n) ->
(forall a,w2n a+8<=w2n old_heap ->memory t a=memory s a) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
active_witness_records t new_heap lo hi kinds' live' top frames.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Grow Live Heap Scratch;[exact Logic.I|].
destruct Active as(arr & prev & Extent & (Pointer & Rows) & Branch & Link & Tail).
exists arr,prev;split;[lia|split].
- split.
+ rewrite Scratch;[exact Pointer|right;right;left;reflexivity].
+ intros i I;destruct(Rows i I)as(q & n & Cell & Span).
exists q,n;split;[|exact Span].
destruct Cell as(A & B);unfold descriptor;split.
* rewrite Heap;[exact A|rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by
(pose proof(w2n_lt old_heap);lia);lia].
* rewrite Heap;[exact B|rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by
(pose proof(w2n_lt old_heap);lia);lia].
- split.
+ destruct frame as[|slot];[exact Logic.I|].
destruct Branch as(br & Old & Kind & P);destruct(Live br Old)as(New & Types).
exists br;split;[exact New|split;[congruence|]].
rewrite Scratch;[exact P|right;left;reflexivity].
+ split.
* rewrite Scratch;[exact Link|left;reflexivity].
* apply(IH prev Tail Grow Live Heap);intros a Seat;apply Scratch;right;right;right.
exists prev;exact(conj Link Seat).
Qed.

Lemma advance_owned_branch_record {F}(s:state 64 F)hp lo hi kinds live top rest j j':
active_witness_records s hp lo hi kinds live top (BranchFrame j::rest) ->
active_witness_records s hp lo hi kinds live top (BranchFrame j'::rest).
Proof. exact(fun A=>A). Qed.

Theorem active_record_observations_in_scratch top frames (m:word_heap) floor ceiling a:
witness_chain m floor ceiling top frames ->
ceiling<=dimword 64 ->active_witness_record_cell m top frames a ->
floor<=w2n a /\w2n a+8<=ceiling.
Proof.
revert top floor;induction frames as[|frame rest IH];intros top floor Chain Limit Cell;[contradiction|].
destruct Chain as(_ & Low & High & _ & prev & Link & Tail).
destruct Cell as[->|[->|[->|(next & W & Later)]]].
- lia.
- rewrite frame_slot_offset by lia;lia.
- rewrite frame_slot_offset by lia;lia.
- rewrite Link in W;injection W as <-.
destruct(IH prev (w2n top+88)Tail Limit Later);lia.
Qed.

Theorem active_record_observations_avoid_metadata (m:word_heap) top frame rest floor ceiling a off:
witness_chain m floor ceiling top(frame::rest) ->ceiling<=dimword 64 ->
active_witness_record_cell m top(frame::rest)a ->(off=32 \/off=40 \/off=80) ->
a<>(top+n2w off)%w.
Proof.
intros (_ & Low & High & _ & prev & Link & Tail) Limit Observe Metadata Eq.
assert(Small:off<88)by(destruct Metadata as[->|[->| ->]];lia).
assert(W:w2n(top+n2w off)%w=w2n top+off)by(apply frame_slot_offset;lia).
apply(f_equal w2n)in Eq;rewrite W in Eq.
destruct Observe as[->|[->|[->|(next & Current & Older)]]].
- destruct Metadata as[->|[->| ->]];lia.
- rewrite frame_slot_offset in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite frame_slot_offset in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite Link in Current;injection Current as <-.
destruct(active_record_observations_in_scratch prev rest m (w2n top+88)ceiling a Tail Limit Older);lia.
Qed.
End Qzc1a.

Module Qzc1b.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc1a Qzc19 Qz62 Qz4a Qz973 Qz930 Qz378.

Open Scope N_scope.

Definition witness_range_separated (lo hi:N) kinds (live:word 64->Prop) :=
forall node,live node ->
w2n node+trie_block_bytes(kinds node)<=lo \/hi<=w2n node.

Definition witness_nodes_added_above (floor:N) (old new:word 64->Prop) :=
forall node,new node ->old node \/floor<=w2n node.

Lemma witness_range_survives_allocation lo hi floor kinds old kinds' live:
witness_range_separated lo hi kinds old ->hi<=floor ->
witness_nodes_added_above floor old live ->
(forall n,old n ->kinds' n=kinds n) ->
witness_range_separated lo hi kinds' live.
Proof.
intros SeparatedRanges Hi Fresh Kind n In.
destruct(Fresh n In)as[Was|Above];[rewrite Kind by exact Was;apply SeparatedRanges,Was|right;lia].
Qed.

Lemma witness_node_word_avoids_range lo hi limit kinds live node addr off:
trie_blocks limit live kinds ->limit<=dimword 64 ->live node ->
off+8<=trie_block_bytes(kinds node) ->
witness_range_separated lo hi kinds live ->
lo<=w2n addr ->w2n addr+8<=hi ->addr<>(node+n2w off)%w.
Proof.
intros (Fit & _) Limit In Room SeparatedRanges Low High Eq.
apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(specialize(Fit node In);lia).
destruct(SeparatedRanges node In);lia.
Qed.

Fixpoint separated_record_arrays (mem:word_heap) (top:word 64) frames kinds live:Prop:=
match frames with
|[]=>True
|f::rest=>exists arr prev,
mem(top+n2w 24)%w=panSem.Word arr /\mem top=panSem.Word prev /\
witness_range_separated (w2n arr)(w2n arr+16*witness_record_rows f) kinds live /\
separated_record_arrays mem prev rest kinds live
end.

Theorem old_record_arrays_stay_separated {F}(s t:state 64 F) hp lo hi kinds live kinds' more top frames:
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
witness_nodes_added_above (w2n hp) live more ->
(forall n,live n ->kinds' n=kinds n) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
separated_record_arrays (memory t) top frames kinds' more.
Proof.
revert top;induction frames as[|f rest IH];intros top Active Sep Fresh Kind Keep;[exact Logic.I|].
destruct Active as(arr & prev & Fit & (Arr & Rows) & Branch & Link & Tail).
destruct Sep as(arr' & prev' & Arr' & Link' & SeparatedRanges & Rest).
rewrite Arr in Arr';injection Arr' as ->.
rewrite Link in Link';injection Link' as ->.
exists arr',prev';split;[rewrite Keep;[exact Arr|right;right;left;reflexivity]|].
split;[rewrite Keep;[exact Link|now left]|].
split.
- exact(witness_range_survives_allocation _ _ _ _ _ _ _ SeparatedRanges Fit Fresh Kind).
- apply(IH prev' Tail Rest Fresh Kind).
intros a Seat;apply Keep;right;right;right;exists prev';exact(conj Link Seat).
Qed.
End Qzc1b.

Module Qzc1c.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import Qz349 Qzc0f Qz9b Qz63 Qz4f Qz18 Qz378 Qz973 Qz975 Qz440 Qz425 Qzbd1 Qzc10 Qzaff Qz4a Qz930 Qz3 Qzc1b.

Open Scope N_scope.

Definition witness_forest {F}(s:state 64 F) (hp:word 64) lo hi kinds live :=
trie_blocks(w2n hp)live kinds /\
holds(trie_graph_assertion kinds live)(memory s) /\
holds(witness_value_slices lo hi kinds live)(memory s).

Theorem preserve_older_witness_graph (before after:word_heap) (base:word 64) kinds live:
trie_blocks(w2n base)live kinds ->
holds(trie_graph_assertion kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
holds(trie_graph_assertion kinds live)after.
Proof.
intros(Fit & _) Graph Frame;apply(holds_local _ before after);[|exact Graph].
intros a (node & In & At);apply Frame.
pose proof(Fit node In)as Bound.
destruct At as[->|Field].
- destruct(kinds node);cbn [trie_block_bytes]in Bound;lia.
- destruct(kinds node)eqn:Kind;cbn [trie_block_bytes]in Bound;try contradiction.
+ subst a;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
+ destruct Field as(i & Small & ->);unfold slot_address.
rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
Qed.

Theorem publish_witness_graph_node (before after:word_heap) (base:word 64) next lo hi kinds live kind:
trie_blocks(w2n base)live kinds ->w2n base+trie_block_bytes kind<=next ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
after base=panSem.Word(trie_block_tag kind) ->
stored_edges(fun n=>live n \/n=base)kind after base ->
(forall off,trie_value_offset kind=Some off ->
trie_witness_span lo hi off(theWord(after(base+n2w off)%w))(theWord(after(base+n2w(off+8))%w))) ->
let more:=fun n=>live n \/n=base in let ks:=extended_kind kinds base kind in
trie_blocks next more ks /\holds(trie_graph_assertion ks more)after /\
holds(witness_value_slices lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag NewEdges NewValue more ks.
split;[apply allocate_trie_block;[exact Layout|exact Extent]|split].
- pose proof(preserve_older_witness_graph before after base kinds live Layout Graph Keep)as Old.
intros n [In| ->].
+ assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit & _);specialize(Fit base In).
destruct(kinds base);cbn [trie_block_bytes]in Fit;lia. }
unfold ks,extended_kind;destruct(decide _)as[E|_];[contradiction|].
destruct(Old n In)as(Item & Edges);split;[exact Item|].
apply(inherited_edges live more);[intros x H;left;exact H|exact Edges].
+ unfold ks,extended_kind;destruct(decide _)as[_|Ne];[|contradiction].
split;[rewrite Tag;reflexivity|exact NewEdges].
- exact(publish_witness_values before after base lo hi kinds live kind Layout Values Keep NewValue).
Qed.

Theorem publish_hashed_witness_node (before after:word_heap) (base:word 64) next lo hi kinds live:
trie_blocks(w2n base)live kinds ->w2n base+32<=next ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
after base=panSem.Word(n2w 0) ->
let more:=fun n=>live n \/n=base in let ks:=extended_kind kinds base hashed_block in
trie_blocks next more ks /\holds(trie_graph_assertion ks more)after /\
holds(witness_value_slices lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag.
exact(publish_witness_graph_node before after base next lo hi kinds live hashed_block
Layout Extent Graph Values Keep Tag Logic.I (fun off H=>False_rect _ ltac:(discriminate H))).
Qed.


Theorem resolved_child_has_witness_graph {F}(s t:state 64 F)
(hp fp sp child:word 64) lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->
exists next ks more,arena_pointers t next fp sp /\ordered_arenas next fp sp /\
trie_blocks(w2n next)more ks /\holds(trie_graph_assertion ks more)(memory t) /\
holds(witness_value_slices lo hi ks more)(memory t) /\live_child more child /\
(forall n,live n ->more n /\ks n=kinds n) /\witness_nodes_added_above(w2n hp)live more.
Proof.
intros M Arena Order Layout Graph Values Run.
destruct(resolve_step_heap s t hp fp sp _ M Arena Order Run)as(Frame & Child).
pose proof(resolve_step_tag s t hp fp sp _ M Arena Order Run)as Tag.
destruct(resolve_step_post s t hp fp sp _ M Arena Order Run)
as(next & Grow & NextOrder & NextArena & _ & Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+ destruct Layout as(A & B);split;[intros n In;specialize(A n In);lia|exact B].
+ exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Frame)
(conj(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Frame)
(conj(or_introl eq_refl)(conj (fun n In=>conj In eq_refl)(fun n In=>or_introl In))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p & E & Fit)|(p & bytes & hash & E)];[injection E as <-;exact Fit|discriminate E]. }
destruct(publish_hashed_witness_node (memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room
Graph Values Frame (Tag hp eq_refl Nonzero))as(Blocks & Structure & Payload).
exists next,(extended_kind kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+ intros n In;split;[now left|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit & _);specialize(Fit hp In);destruct(kinds hp);cbn [trie_block_bytes]in Fit;lia.
+ intros q [In| ->];[now left|right;lia].
Qed.
End Qzc1c.

Module Qzc1d.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc1c Qzc1b Qz973 Qz930 Qzbd1 Qz378 Qz425 Qzaff Qz4a Qz440.

Open Scope N_scope.

Theorem preserve_witness_forest_in_region {F}(s t:state 64 F) (hp:word 64) floor lo hi kinds live:
witness_forest s hp lo hi kinds live ->
witness_range_separated 0 floor kinds live ->
(forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
witness_forest t hp lo hi kinds live.
Proof.
intros (Layout & Graph & Values) Sep Keep.
assert(Lower:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[trie_block_bytes]in Bad;lia. }
assert(W:forall node off,live node ->off+8<=trie_block_bytes(kinds node) ->
memory t(node+n2w off)%w=memory s(node+n2w off)%w).
{ intros node off In Fit.
pose proof(proj1 Layout node In)as Bound;pose proof(Lower node In)as Low.
assert(Address:w2n(node+n2w off)%w=w2n node+off)
by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
apply Keep;rewrite Address;lia. }
split;[exact Layout|split].
- intros node In;destruct(Graph node In)as(Tag & Edges);split.
+ rewrite Keep;[exact Tag|exact(Lower node In)|].
pose proof(proj1 Layout node In)as Fit;destruct(kinds node);cbn[trie_block_bytes]in Fit;lia.
+ destruct(kinds node)eqn:Kind;cbn [stored_edges]in *;try exact Logic.I.
* rewrite W;[exact Edges|exact In|rewrite Kind;reflexivity].
* intros slot B;unfold slot_at,slot_address;rewrite W.
-- exact(Edges slot B).
-- exact In.
-- rewrite Kind;cbn[trie_block_bytes];lia.
- intros node off In Offset;change(trie_witness_span lo hi off
(theWord(memory t(node+n2w off)%w))(theWord(memory t(node+n2w(off+8))%w))).
assert(Fit:off+16<=trie_block_bytes(kinds node)).
{ destruct(kinds node);cbn[trie_value_offset]in Offset;try discriminate Offset;
injection Offset as <-;cbn[trie_block_bytes];lia. }
rewrite !W by(assumption || lia);exact(Values node off In Offset).
Qed.
End Qzc1d.

Module Qzc1e.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz884 Qzc0d Qz6a3 Qz6a2 Qz41a Qz6a1 Qz3ab Qz8d4 Qz6a5 Qzc1d Qzc1b Qzc1c Qz5ba Qz159 Qz4f Qz18 Qz4a Qz50 Qz51 Qz67 Qz1c6 Qz1c Qz7ab Qzef Qz81 Qz1 Qz3 Qz5 Qze0 Qz17c Qz150.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma world_field_address {F}(s:state 64 F) ws off:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
eval s(global_field(strlit "ws")(n2w off))=Some(ValWord(ws+n2w off)%w).
Proof.
intro W;unfold global_field;cbn [eval extra.OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Local Lemma block_initializer_preserves_earlier {F}:@old_cell_tail F block_creation.
Proof.
change(@old_cell_tail F(Seq(allocate_global_bytes(strlit "bs")80)block_state_fields)).
apply allocate_field_tail;[discriminate|reflexivity|exact block_state_fields_preserve_input].
Qed.

Local Lemma cache_install_shape:
install_witness_cache=Store(global_field(strlit "ws")(n2w 32))(Var Local(strlit "t")).
Proof. reflexivity. Qed.

Theorem world_cache_initializer_keeps_word {F}(s t:state 64 F) ws a ret:
mapped s ->allocated_through(w2n a+8)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->a<>(ws+n2w 32)%w ->
evaluate(witness_cache_initializer,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros M (hp & Hp & Below & Limit) Ws Apart Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)
as(args & body & ls & shape & val & z & last & _ & L & _ & Call & Scalar & _ & Tail & ->).
destruct(shaped_one val Scalar)as(tab & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
set(bound:=set_var (strlit "t")(ValWord tab)(set_locals(locals s)z))in Tail.
assert(Copy:memory z a=memory s a).
{ exact(constructor_heap_prefix callee z hp _ M Hp Limit Call a Below). }
assert(W:FLOOKUP(globals bound)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws)).
rewrite(run_keeps_key (strlit "ws") field_constructors world_state_unchanged_by_tables
(function_body guestFn_htab_new,callee)(proj1 M)ltac:(vm_compute;reflexivity) _ _ Call).
exact Ws. }
assert(Alloc:allocated_through(w2n a+8)(globals bound)).
{ exact(table_run_floor callee z (function_body guestFn_htab_new) _ (w2n a+8)
eq_refl M (ex_intro _ hp(conj Hp(conj Below Limit)))Call(or_intror(ex_intro _ _ eq_refl))). }
destruct(returning_sequence install_witness_cache block_creation bound last ret eq_refl Tail)
as(u & Store & Rest).
rewrite cache_install_shape in Store.
assert(T:has_word bound(strlit "t")tab)by apply bind_same.
destruct(stored_word bound u _ (Var Local(strlit "t")) _ tab(world_field_address bound ws 32 W)T Store)
as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
assert(Map:mapped bound)by exact(mapped_preserved _ _ _ _ Call M).
change(memory last a=memory s a).
rewrite(block_initializer_preserves_earlier u last a ret (mapped_preserved _ _ _ _ Store Map)
ltac:(rewrite G;exact Alloc)Rest),Keep by exact Apart.
exact Copy.
Qed.

Theorem world_fields_install_witness_forest {F}(s t:state 64 F)
(hp ws root:word 64) floor lo hi kinds live ret:
mapped s ->allocated_through(w2n hp)(globals s) ->
allocated_through(w2n ws+40)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
has_word s(strlit "root")root ->w2n ws+40<=floor ->
witness_forest s hp lo hi kinds live ->witness_range_separated 0 floor kinds live ->
evaluate(world_state_fields,s)=(Some(panSem.Return ret),t) ->
memory t(ws+n2w 24)%w=panSem.Word root /\witness_forest t hp lo hi kinds live /\
forall a,allocated_through(w2n a+8)(globals s) ->a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a.
Proof.
intros M Alloc World Ws Root Low Forest Sep Run.
destruct World as(front & H & Fit & Top).
assert(Offsets:forall off,off<40 ->w2n(ws+n2w off)%w=w2n ws+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt front);lia).
rewrite witness_cache_initializer_shape in Run.
destruct(returning_sequence (Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
witness_cache_initializer s t ret eq_refl Run)as(u & Put & Rest).
destruct(stored_word s u _ (Var Local(strlit "root")) _ root(world_field_address s ws 24 Ws)Root Put)
as(_ & Value & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
assert(Map:mapped u)by exact(mapped_preserved _ _ _ _ Put M).
assert(W:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws))by(exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ws"))G)Ws)).
assert(Keep:forall a,allocated_through(w2n a+8)(globals s) ->
a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a).
{ intros a Backed Apart24 Apart32.
rewrite(world_cache_initializer_keeps_word u t ws a ret Map ltac:(now rewrite G) W Apart32 Rest).
exact(Other a Apart24). }
split.
- rewrite(world_cache_initializer_keeps_word u t ws (ws+n2w 24)%w ret Map).
+ exact Value.
+ rewrite G;exists front;split;[exact H|rewrite Offsets by lia;lia].
+ exact W.
+ intro E;apply(f_equal w2n)in E;rewrite !Offsets in E by lia;lia.
+ exact Rest.
- split;[|exact Keep].
apply(preserve_witness_forest_in_region s t hp floor lo hi kinds live Forest Sep).
intros a Above Below.
assert(Distinct:forall off,off<40 ->a<>(ws+n2w off)%w).
{ intros off Small ->;rewrite Offsets in Above by exact Small;lia. }
apply Keep;[|exact(Distinct 24 ltac:(lia))|exact(Distinct 32 ltac:(lia))].
destruct Alloc as(top & Ptr & Bound & Ceiling).
exists top;split;[exact Ptr|lia].
Qed.
End Qzc1e.

Module Qzc1f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbe4 Qzbe5 Qzbd3 Qz88e Qz884 Qzc1e Qz6a2 Qz6a3 Qz74 Qz50 Qz41a Qz2e9 Qzfc Qze0 Qz81 Qz3ab Qz5ba Qz159 Qz4f Qz18 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz51 Qz64 Qz67 Qz55 Qz7ab Qz2ac Qz1c5 Qz1c6 Qz63.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition state_init_guest:=function_body guestFn_state_init.
Local Definition world_store off key:prog 64:=Store(global_field(strlit "ws")(n2w off))(loc key).
Local Definition world_root_prefix:=before_mark public_root_mark state_init_guest.

Local Lemma world_root_prefix_shape:world_root_prefix=
Seq(allocate_global_bytes(strlit "ws")40)
(Seq(world_store 0 "nodedb")(Seq(world_store 8 "state_root")
(Seq(world_store 16 "codedb")panLang.Skip))).
Proof. reflexivity. Qed.

Local Lemma world_witness_prefix_keeps {F}(s t:state 64 F) (hp a:word 64):
mapped s ->heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->
evaluate(world_root_prefix,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Hp Range Run;rewrite world_root_prefix_shape in Run.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Tail).
destruct(seq_done _ _ _ _ Tail)as(v & PutDb & Rest).
destruct(seq_done _ _ _ _ Rest)as(w & PutHash & Last).
destruct(seq_done _ _ _ _ Last)as(z & PutCode & End).
rewrite evaluate_eqn in End;injection End as <-.
destruct(allocate_global_layout s u (strlit "ws")40 hp (proj1 M) Hp(proj2 Range)eq_refl Alloc)
as(Room & Top & Aligned & G).
assert(Ws:FLOOKUP(globals u)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(H:allocated_through(w2n a+8)(globals u)).
{ exists(heap_next hp(n2w 40));rewrite G,!FLOOKUP_UPDATE;split;[reflexivity|lia]. }
destruct(store_keeps_bindings _ _ _ _ PutDb)as(_ & Gv).
destruct(store_keeps_bindings _ _ _ _ PutHash)as(_ & Gw).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mu.
pose proof(mapped_preserved _ _ _ _ PutDb Mu)as Mv.
pose proof(mapped_preserved _ _ _ _ PutHash Mv)as Mw.
rewrite(field_cell_store(strlit "ws")(n2w 16)(loc "codedb")eq_refl w z a hp Mw
ltac:(rewrite Gw,Gv;exact H)ltac:(rewrite Gw,Gv;exact Ws)(proj1 Range)(proj2 Range)PutCode).
rewrite(field_cell_store(strlit "ws")(n2w 8)(loc "state_root")eq_refl v w a hp Mv
ltac:(rewrite Gv;exact H)ltac:(rewrite Gv;exact Ws)(proj1 Range)(proj2 Range)PutHash).
rewrite(field_cell_store(strlit "ws")(n2w 0)(loc "nodedb")eq_refl u v a hp Mu
H Ws(proj1 Range)(proj2 Range)PutDb).
exact(allocated_call_safe Global(strlit "ws")(strlit "alloc")[Const(n2w 40)]
(or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp Range))Alloc).
Qed.

Theorem state_init_witness_entry {F}(s t:state 64 F) (hp db hash descriptors:word 64) n lo hi ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n descriptors+16*n<=w2n hp ->
has_word s(strlit "nodedb")db ->has_word s(strlit "state_root")hash ->
owned_witness_database s db descriptors n lo hi ->
evaluate(state_init_guest,s)=(Some(panSem.Return ret),t) ->
exists en last root (post closed:state 64 F),
reached state_init_guest s (function_body guestFn_decode_witness_to_mpt)en /\
has_word en(strlit "db")db /\has_word en(strlit "root_hash")hash /\
owned_witness_database en db descriptors n lo hi /\
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\
mapped en /\(forall fp sp,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
arena_pointers en (heap_next hp(n2w 40))fp sp /\ordered_arenas (heap_next hp(n2w 40))fp sp) /\
w2n hp+40<=w2n(heap_next hp(n2w 40)) /\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp) /\memory en hp=panSem.Word db /\
FLOOKUP(locals post)(strlit "root")=Some root /\mapped post /\
memory post=memory last /\globals post=globals last /\
evaluate(world_state_fields,post)=(Some(panSem.Return ret),closed) /\
memory t=memory closed /\globals t=globals closed.
Proof.
intros M Hp Top Descs Db Hash Owner Run.
change(evaluate(Seq(allocate_global_bytes(strlit "ws")40)
(Seq(world_store 0 "nodedb")(Seq(world_store 8 "state_root")
(Seq(world_store 16 "codedb")root_binding))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (allocate_global_bytes(strlit "ws")40) _ s t ret eq_refl Run)
as(x & Alloc & Rest).
destruct(returning_sequence (world_store 0 "nodedb") _ x t ret eq_refl Rest)as(y & PutDb & Rest').
destruct(returning_sequence (world_store 8 "state_root") _ y t ret eq_refl Rest')as(z & PutHash & Last).
destruct(returning_sequence (world_store 16 "codedb") root_binding z t ret eq_refl Last)as(u & PutCode & Body).
assert(At:reached state_init_guest s root_binding u).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ PutCode)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutHash)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutDb)].
eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Alloc)]. }
assert(Cut:evaluate(world_root_prefix,s)=(None,u)).
{ rewrite world_root_prefix_shape.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Alloc.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutDb.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutHash.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutCode.
rewrite evaluate_eqn;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a Low;exact(world_witness_prefix_keeps s u hp a M Hp(conj Low Top)Cut). }
pose proof(table_run_floor s u world_root_prefix None(w2n hp)eq_refl M
ltac:(exists hp;split;[exact Hp|lia])Cut (or_introl eq_refl))as Floor.
destruct(evaluate_invariants _ _ _ _ Cut)as(Dom & _ & Endian & _).
assert(OwnerU:owned_witness_database u db descriptors n lo hi).
{ apply(owned_witness_database_keeps s u db descriptors n lo hi hp Owner Hp Floor).
- exact Dom.
- exact Endian.
- intros a Above Below;exact(Keep a Below).
- apply(descriptor_rows_stay s u descriptors hp n lo hi Descs
(proj2(owned_witness_database_lookup s db descriptors n lo hi Owner))).
intros a Above Below;exact(Keep a Below). }
assert(Locs:locals u=locals s).
{ rewrite(proj1(store_keeps_bindings _ _ _ _ PutCode)),(proj1(store_keeps_bindings _ _ _ _ PutHash)),
(proj1(store_keeps_bindings _ _ _ _ PutDb)).
exact(global_call_locals _ _ _ _ _ Alloc). }
assert(DbU:has_word u(strlit "nodedb")db)by(unfold has_word;rewrite Locs;exact Db).
assert(HashU:has_word u(strlit "state_root")hash)by(unfold has_word;rewrite Locs;exact Hash).
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Body)
as(args & pc & ls & rt & val & last & exit & Args & Look & Visit & Call & _ & _ & Suffix & Exit).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite DbU,HashU in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some
([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in * end.
lazymatch type of Suffix with evaluate(_,?entry)=_=>set(post:=entry)in * end.
destruct(allocate_global_layout s x (strlit "ws")40 hp (proj1 M)Hp Top eq_refl Alloc)
as(Room & Limit & Aligned & G).
assert(Global:globals en=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 40)))) |+
(strlit "ws",ValWord hp)).
{ unfold en;cbn [set_locals dec_clock set_clock globals].
rewrite(proj2(store_keeps_bindings _ _ _ _ PutCode)),
(proj2(store_keeps_bindings _ _ _ _ PutHash)),(proj2(store_keeps_bindings _ _ _ _ PutDb)).
exact G. }
assert(Map:mapped en)by exact(path_mapped _ _ _ _ M Visit).
assert(Arenas:forall fp sp,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
arena_pointers en (heap_next hp(n2w 40))fp sp /\ordered_arenas (heap_next hp(n2w 40))fp sp).
{ intros fp sp Ptr (Base & _ & FpFloor & Between & High & _ & FpAligned & SpAligned).
split.
- unfold arena_pointers;rewrite Global,!FLOOKUP_UPDATE;exact(conj eq_refl(proj2 Ptr)).
- split;[lia|exact(conj Limit(conj FpFloor(conj Between(conj High(conj Aligned(conj FpAligned SpAligned))))))]. }
assert(Ws:FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp))by(rewrite Global,FLOOKUP_UPDATE;reflexivity).
assert(Installed:memory en hp=panSem.Word db).
{ assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ PutDb Mx).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ PutHash My).
assert(Wx:FLOOKUP(globals x)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Wy:FLOOKUP(globals y)(strlit "ws")=Some(ValWord hp))
by(rewrite(proj2(store_keeps_bindings _ _ _ _ PutDb));exact Wx).
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord hp))
by(rewrite(proj2(store_keeps_bindings _ _ _ _ PutHash));exact Wy).
assert(Dx:has_word x(strlit "nodedb")db)by(unfold has_word;rewrite(global_call_locals _ _ _ _ _ Alloc);exact Db).
pose proof(world_field_address x hp 0 Wx)as Addr.
rewrite(proj1 WORD_ADD_0)in Addr.
destruct(stored_word x y _ (loc "nodedb") _ db Addr Dx PutDb)as(_ & Pointer & _).
assert(Offsets:forall off,off<=16 ->w2n(hp+n2w off)%w=w2n hp+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt(heap_next hp(n2w 40)));lia).
change(memory u hp=panSem.Word db).
rewrite(store_above z u _ _ _ (w2n hp+1) Mz (world_field_address z hp 16 Wz)
ltac:(rewrite Offsets by lia;lia) PutCode hp ltac:(lia)).
rewrite(store_above y z _ _ _ (w2n hp+1) My (world_field_address y hp 8 Wy)
ltac:(rewrite Offsets by lia;lia) PutHash hp ltac:(lia)).
exact Pointer. }
assert(LocalRoot:FLOOKUP(locals post)(strlit "root")=Some val)
by(unfold post;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapPost:mapped post)by exact(mapped_preserved _ _ _ _ Call Map).
exists en,last,val,post,exit.
split;[exact Visit|split;[reflexivity|split;[reflexivity|split]]].
- destruct OwnerU as(keys & nodes & order & cap & Index & Count & Extent & Layout).
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj Extent Layout))).
- split;[exact Call|split;[exact Map|split;[exact Arenas|]]].
split;[exact Room|split;[exact Ws|split;[exact Installed|split;[exact LocalRoot|split;[exact MapPost|]]]]].
split;[reflexivity|split;[reflexivity|split;[exact Suffix|]]].
exact(conj(f_equal (@memory _ _)Exit)(f_equal (@globals _ _)Exit)).
Qed.
End Qzc1f.

Module Qzc20.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.
Import Qz419 Qz197 Qz38f Qz365 Qzf0 Qz9f Qze3.
Import Qz40.
Lemma returning_binding_state {F} k sh f args q root (start s t:state 64 F) ret :
reached root start (DecCall k sh f args q) s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls (dec_clock s)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q (set_var k val (set_locals(locals s)z)) /\
evaluate(q,set_var k val (set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate].
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(q,_)) as [r last] eqn:Tail;injection E as -> <-.
assert (Entry:entry_call s f args b ls rt) by (exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
Qed.
Lemma marked_scope_path {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), reached (marked_buffer key size tail) s tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last /\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s) E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & _ & Mark & R0 & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ R0 E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & _ & Allocate & R1 & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w size)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact R1|];split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)|]].
unfold has_word,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8 (split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
End Qzc20.

Module Qzc21.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbd3 Qzbd0 Qzef Qz81 Qze1 Qze0 Qz54 Qz14b Qz9a Qz94 Qz67 Qz1 Qz5 Qz3 Qz1c6 Qzc20 Qz96 Qz90 Qz63 Qz4f Qz18.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition witness_root_body:=function_body guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=function_body guestFn__decode_witness_node.

Definition witness_hash_suffix:prog 64:=
match witness_root_body with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ q))))=>q
|_=>Skip end.

Local Lemma return_nonempty_root_prefix {F}(s t:state 64 F) g tail v:
v<>ValWord(n2w 0) ->
evaluate(Seq(If g (panLang.Return(Const(n2w 0)))panLang.Skip)tail,s)=
(Some(panSem.Return v),t) ->
evaluate(If g (panLang.Return(Const(n2w 0)))panLang.Skip,s)=(None,s) /\
evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros Nonzero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run|-*;cbn[evaluate_body]in Run|-*.
destruct(eval s g)as[[[test]| |]|];try discriminate Run.
destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run.
destruct(_<=?_)in Run;[injection Run as Eq _;congruence|discriminate Run].
- rewrite(evaluate_eqn panLang.Skip)in Run|-*;auto.
Qed.

Local Example decode_root_lookup_names:
FLOOKUP guest_table(strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],
(function_body guestFn_memeq,One)) /\
FLOOKUP guest_table(strlit "nodedb_lookup")=
Some([(strlit "db",One);(strlit "hash",One)],
(function_body guestFn_nodedb_lookup,Comb[One;One;One])) /\
FLOOKUP guest_table(strlit "_decode_witness_node")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(decode_root_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem returned_witness_root_input {F}(s t:state 64 F) db hash arr count lo hi ret:
code s=guest_table ->has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
witness_database_rows s db arr count lo hi ->
evaluate(witness_root_body,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
exists en final p n child (post closed:state 64 F),
reached witness_root_body s decode_root_body en /\
has_word en(strlit "db")db /\has_word en(strlit "p")p /\has_word en(strlit "n")n /\
lo<=w2n p /\w2n p+w2n n<=hi /\
evaluate(decode_root_body,en)=(Some(panSem.Return child),final) /\
(forall hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
Qz90.framed s en hp fp sp) /\
FLOOKUP(locals post)(strlit "nd")=Some child /\has_word post(strlit "root_hash")hash /\
code post=guest_table /\memory post=memory final /\globals post=globals final /\
evaluate(witness_hash_suffix,post)=(Some(panSem.Return ret),closed) /\
memory t=memory closed /\globals t=globals closed.
Proof.
intros C DB H Owned Run Nonzero.
destruct(decode_root_lookup_names)as(EqualDecl & LookupDecl & DecodeDecl).
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root witness_root_body s) Run)
as(args & body & ls & shape & eq & compared & last & _ & Found & _ & Compare & AtComp & Rest & ExitCompare).
unfold lookup_code in Found;rewrite C,EqualDecl in Found.
destruct(_ && _)%bool;[injection Found as <- <- <-|discriminate Found].
lazymatch type of Compare with evaluate(_,?st)=_ =>
pose proof(comparison_preserves_frame st compared _ C Compare)as Frame end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(comp:=st) in * end.
assert(Ccomp:code comp=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)C).
destruct(return_nonempty_root_prefix comp last _ _ _ Nonzero Rest)as(Skip & Query).
assert(DbComp:has_word comp(strlit "db")db)
by(unfold comp,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DB).
assert(Hcomp:has_word comp(strlit "root_hash")hash)
by(unfold comp,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
lazymatch type of Rest with evaluate(Seq ?a ?b,_)=_ =>
pose proof(reached_child _ _ _ _ _ _ AtComp(seq_right_run a b comp comp Skip))as AtQuery
end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ AtQuery Query)
as(vs & qb & qls & qsh & result & found & final & Args & Look & _ & Read & AtNear & Tail & ExitQuery).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbComp,Hcomp in Args;injection Args as <-.
rewrite Ccomp in Look;pose proof Look as LookupFrame.
unfold lookup_code in Look;rewrite LookupDecl in Look.
destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(witness_database_result_shape entry found result Read)as[Miss|(vp & vn & Hit)].
{ subst result.
lazymatch type of Tail with evaluate(Seq(If ?g ?ok _) _,?st)=_ =>
set(at_guard:=st) in *;
assert(Yes:eval at_guard g=Some(ValWord(n2w 1)))by
(unfold at_guard;cbn[eval set_var set_locals locals witness_leaf_value];rewrite FLOOKUP_UPDATE;reflexivity);
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Yes in Tail;
destruct(evaluate(ok,at_guard))as[[out|]done]eqn:Fail
end.
all:assert(Cguard:code at_guard=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
- injection Tail as CodeFail _;subst out;exfalso;exact(mpt_fail_cannot_finish _ _ _ _ Cguard Fail I).
- exfalso;exact(mpt_fail_cannot_finish _ _ _ _ Cguard Fail I). }
subst result.
lazymatch type of Tail with evaluate(_,?st)=_=>set(near_decode:=st)in * end.
assert(Cnear:code near_decode=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
lazymatch type of Tail with evaluate(Seq(If ?g ?ok panLang.Skip) ?q,near_decode)=_ =>
destruct(returning_sequence (If g ok panLang.Skip)q near_decode final ret eq_refl Tail)
as(guarded & Guard & Decode);
pose proof(mpt_fail_guard g _ near_decode guarded Cnear Guard)as Same;
subst guarded;
pose proof(reached_child _ _ _ _ _ _ AtNear
(seq_right_run (If g ok panLang.Skip)q near_decode near_decode Guard))as DecoderCall
end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ DecoderCall Decode)
as(vs & dbd & dls & dsh & child & decoded & wrapper_tail & DArgs & DLook & AtDecode & DRun & _ & After & ExitDecode).
assert(R:FLOOKUP(locals near_decode)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))
by(unfold near_decode;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(DbNear:has_word near_decode(strlit "db")db)
by(unfold near_decode,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DbComp).
cbn[extra.OPT_MMAP eval]in DArgs;rewrite DbNear,R in DArgs;injection DArgs as <-.
unfold lookup_code in DLook;rewrite Cnear,DecodeDecl in DLook.
destruct(_ && _)%bool eqn:Shape in DLook;[injection DLook as <- <- <-|discriminate DLook].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
assert(Shapes:shape_of vp=One /\shape_of vn=One).
{ inversion Shape as[|a b xs ys _ Next];subst.
inversion Next as[|c d cs ds P Last];subst.
inversion Last as[|e h es hs N _];split;symmetry;assumption. }
destruct(shaped_one vp(proj1 Shapes))as(p & ->).
destruct(shaped_one vn(proj2 Shapes))as(n & ->).
assert(Rows: witness_database_rows entry db arr count lo hi).
{ change(witness_database_rows(state_frame entry)db arr count lo hi).
change(state_frame compared=state_frame s)in Frame.
change(witness_database_rows(state_frame compared)db arr count lo hi).
rewrite Frame;exact Owned. }
destruct(returned_witness_database_hit entry found db hash arr count lo hi p n Ccomp
eq_refl eq_refl Rows Read)as(_ & _ & _ & Bounds).
lazymatch type of DRun with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of After with evaluate(_,?st)=_=>set(post:=st) in * end.
assert(Orig:state_frame entry=state_frame s)
by(change(state_frame compared=state_frame s);exact Frame).
assert(EntryFrame:forall hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
Qz90.framed s en hp fp sp).
{ intros hp fp sp Map Arena Order.
pose proof(f_equal (@memory _ _)Orig)as Mem;change(memory entry=memory s)in Mem.
pose proof(f_equal (@globals _ _)Orig)as G;change(globals entry=globals s)in G.
pose proof(f_equal (@memaddrs _ _)Orig)as Dom;change(memaddrs entry=memaddrs s)in Dom.
pose proof(f_equal (@be _ _)Orig)as Endian;change(be entry=be s)in Endian.
assert(E:Qz90.framed s entry hp fp sp).
{ split;[exact(conj Ccomp(eq_trans Dom(proj2 Map)))|split;[exact Order|]].
split;[unfold arena_pointers;rewrite G;exact Arena|].
split;[exact(conj Dom(conj Endian(fun a _=>f_equal(fun m=>m a)Mem)))|
intros a _;exact(f_equal(fun m=>m a)Mem)]. }
exact(database_lookup_frame _ _ _ _ LookupFrame s entry found hp fp sp _ E Read). }
assert(HashPost:has_word post(strlit "root_hash")hash).
{ unfold post,near_decode,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hcomp. }
assert(NodePost:FLOOKUP(locals post)(strlit "nd")=Some child).
{ unfold post;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cpost:code post=guest_table).
{ unfold post;cbn [set_var set_locals code].
rewrite(evaluate_code_invariant _ _ _ _ DRun);exact Cnear. }
assert(Mem:memory t=memory wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
assert(Glob:globals t=globals wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
exists en,decoded,p,n,child,post,wrapper_tail;split;[exact AtDecode|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
split;[tauto|split;[tauto|split;[exact DRun|split;[exact EntryFrame|]]]].
exact(conj NodePost(conj HashPost(conj Cpost(conj eq_refl(conj eq_refl(conj After(conj Mem Glob))))))).
Qed.
End Qzc21.

Module Qzc22.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzc17 Qzc19 Qzc13 Qz69 Qzc18 Qz348 Qza5 Qzab Qz347 Qzaa Qza9 Qza6 Qz62 Qza8 Qz63 Qz4f Qz68 Qz9f Qza3 Qzc1a Qzc1c Qzc10 Qzbd1 Qz378 Qz425 Qz440 Qzaff Qz973 Qz930 Qzc1b Qz4a Qz18 Qz159 Qz3 Qz1.

Open Scope N_scope.

Definition witness_step_fields {F}(s:state 64 F) (hp:word 64) lo hi kinds live out:Prop:=
(exists node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] /\live_child live node) \/
(exists frame record arr,out=built_record record /\
(frame=ExtensionFrame \/frame=BranchFrame 0) /\
w2n arr+16*witness_record_rows frame<=w2n hp /\
record_descriptor_array s record arr(witness_record_rows frame)lo hi /\
witness_record_branch s kinds live record frame /\frame_fields(memory s)record frame /\
witness_range_separated(w2n arr)(w2n arr+16*witness_record_rows frame)kinds live).

Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.

Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.

Theorem decoded_step_publishes_witness_forest {F}(s t:state 64 F)
(hp fp sp input size:word 64) lo hi kinds live out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
witness_forest s hp lo hi kinds live ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next ks more,heap_ptr_at t next /\w2n hp<=w2n next /\
witness_forest t next lo hi ks more /\
(forall n,live n ->more n /\ks n=kinds n) /\
witness_nodes_added_above(w2n hp)live more /\
witness_step_fields t next lo hi ks more out.
Proof.
intros M Arena Order P N Low High Upper (Layout & Graph & Values) Run.
pose proof(decode_step_old_heap s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(preserve_older_witness_graph _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(decoded_step_witness_rows_state s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty & End)|(count & entry & final & Map & Pointers & ArenaOrder & Size & Arr & Rows & Pe & Ne & Mem & G & Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
left;exists(n2w 0);split;[exact Empty|left;reflexivity]. }
destruct Case as[(-> & Pair)|(-> & Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=heap_next hp(n2w 32))in *.
destruct(pair_prefix_old_heap entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm & end_arm & base & path & plen & flag & MappedArm & PtrArm & OrderArm & GrowArm &
OldCells & A & Ps & Ns & Compact & GArm & MArm & Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(older_heap_keeps_descriptors entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(pair_arms arm end_arm out Arm)as[Leaf|Extension].
+ destruct(decoded_witness_leaf_fields arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia) Compact Ps Ns Leaf)
as(ptr & len & Answer & Value & Length & L & H & Tag).
destruct(decode_leaf_node arm end_arm base fp sp path plen flag input size out MappedArm
PtrArm OrderArm Compact Ps Ns Leaf)as(_ & Room & Next & _ & _).
set(next:=heap_next base(n2w 64))in *.
set(ks:=extended_kind kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live leaf_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload (fun _ _=>eq_refl)
ltac:(rewrite Mem,MArm;exact Tag) Logic.I
(fresh_witness_leaf_value (memory t)base lo hi ptr len
ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))
as(New & NewGraph & NewValue).
exists next,ks,more;split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
left;exists base;split;[exact Answer|right;right;reflexivity].
+ destruct(returned_witness_extension_record arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record & Answer & Record & _).
destruct(extension_record_owner arm end_arm base fp sp(n2w 0)[]hp input size path plen
(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)
as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)(conj Structure Payload))|
split;[intros q Q;auto|]].
split;[intros q Q;now left|].
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
* unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem,MArm;exact Record.
* split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=heap_next hp(n2w 272))in *.
change(w2n hp+272<=w2n base)in Size.
destruct(returned_witness_branch_fields entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record & Answer & Record & Link & Tag & Zeros).
destruct(decode_branch_node entry final base fp sp(n2w 0)[]hp input size out Map Pointers
ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
set(next:=heap_next base(n2w 176))in *.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(rounded_heap_interval base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:stored_edges(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold slot_at,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live branch_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem;exact Tag)NextEdges(fresh_witness_branch_value _ _ _ _ Zero))
as(New & NewGraph & NewValue).
exists next,(extended_kind kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold heap_ptr_at;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+ unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem;exact Record.
+ split.
* exists base;split;[right;reflexivity|split;[unfold extended_kind;destruct(decide _);congruence|rewrite Mem;exact Link]].
* split;[rewrite Mem;exact Fields|].
intros q [Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
End Qzc22.

Module Qzc23.
Import Base.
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
Import Qzc22 Qzac Qz33e Qzab Qz68 Qza7 Qzaa Qza9 Qz60 Qzc1a Qzc19 Qzb2 Qz65 Qz62 Qz66 Qz63 Qz4f Qz348 Qza8 Qza5 Qzc1c Qzc10 Qzbd1 Qz378 Qz973 Qz930 Qzbe4 Qzbe5 Qz159 Qz4a Qz3 Qz18 Qz5 Qz1 Qz40 Qz1c Qz8c Qz344 Qz69 Qzc18 Qz150 Qz50 Qz51 Qz64 Qzc1b.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma decode_arm_shape:
decode_arm=DecCall(strlit "d") (Comb [One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")] decode_tail.
Proof. reflexivity. Qed.

Local Lemma decoder_step_lookup:
FLOOKUP guest_table(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_step,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma step_same_frame (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.

Local Lemma install_preserves_word {F}(s t:state 64 F) q top frame name w:
name<>top_key ->name<>strlit "slot" ->name<>empty_mode ->
FLOOKUP(locals s)(strlit "d")=Some(built_record q) ->
frame_fields(memory s)q frame ->w2n q+88<=dimword 64 ->
has_word s top_key top ->has_word s name w ->
evaluate(install_witness,s)=(None,t) ->has_word t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(seq_done _ _ _ _ Run)as(u & Link & More).
destruct(seq_done _ _ _ _ More)as(v & PutTop & More').
destruct(seq_done _ _ _ _ More')as(z & Select & PutMode).
destruct(store_keeps_bindings _ _ _ _ Link)as(L & _).
destruct(assignment_state _ _ _ _ PutTop)as(value & Value & ->).
cbn [eval] in Value;rewrite L,D in Value;injection Value as <-.
set(entry:=set_var top_key(ValWord q)u)in *.
assert(T:has_word entry top_key q)by apply bind_same.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn [set_var set_locals memory].
assert(Addr:eval s (Op Add [pushed_pointer;Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_word s u _ (Var Local top_key) q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
assert(Fields':frame_fields(memory entry)q frame).
{ destruct frame;cbn [frame_fields]in *;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(select_slot entry z q frame T Fields' Select)in PutMode.
destruct(assignment_state _ _ _ _ PutMode)as(value & _ & ->).
apply(bind_other _ empty_mode value name w ltac:(congruence)).
apply(bind_other _ (strlit "slot") (ValWord(first_slot frame)) name w ltac:(congruence)).
unfold entry;apply(bind_other _ top_key (ValWord q) name w ltac:(congruence)).
unfold has_word in *;rewrite L;exact W.
Qed.

Theorem decode_iteration_keeps_graph {F}(s t:state 64 F)
(hp fp sp db originals top input size:word 64)n lo hi frames kinds live:
witness_configuration s hp fp sp top frames 1 ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
witness_forest s hp lo hi kinds live ->
has_word s(strlit "db")db ->
has_word s(strlit "cur_p")input ->has_word s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next scratch top' frames' mode ks more,
w2n hp<=w2n next /\witness_configuration t next fp scratch top' frames' mode /\
owned_witness_database t db originals n lo hi /\
active_witness_records t next lo hi ks more top' frames' /\
separated_record_arrays (memory t) top' frames' ks more /\
witness_forest t next lo hi ks more /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\
(forall n0,live n0 ->ks n0=kinds n0) /\
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) /\
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,frames'=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))).
Proof.
intros (M & Ptrs & Order & Top & Mode & Chain & Owners & _) Owned Size Rows Separated Forest
Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(enter_decode s Mode),decode_arm_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & L & Call & Tail & Exit).
rewrite(proj1 M)in L.
destruct(decode_step_call _ _ _ _ (dec_clock s) z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next & Grow & Post).
cbn [extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as <-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock s))in Call.
assert(P:has_word callee(strlit "p")input).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:has_word callee(strlit "n")size).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)
by(exact(decode_step_old_heap callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(decoded_step_publishes_witness_forest callee z hp fp sp input size lo hi kinds live val
M Ptrs Order P N Low High Cap Forest Call)
as(forest_heap & ks & more & Heap & _ & (Blocks & Graph & Values) & Extends & NewAbove & Fields).
destruct(decode_iteration_slice s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)
as(ScratchKeep & _).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(active_record_observations_in_scratch top frames (memory s)(w2n sp)scratchEnd a
Chain ltac:(vm_compute;discriminate) A);lia. }
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->has_word s k w ->has_word entry k w).
{ intros k w Diff W;unfold entry;apply bind_other;[congruence|exact W]. }
assert(T:has_word entry top_key top)by exact(EntryWord top_key top ltac:(discriminate) Top).
assert(Leave:forall k w,k<>strlit "d" ->has_word u k w ->has_word t k w).
{ intros k w Diff W;rewrite Exit;apply leave_word;[congruence|exact W]. }
match goal with |- ?goal => assert(Finish:forall scratch new_top new_frames mode,
arena_pointers t next fp scratch ->ordered_arenas next fp scratch ->
heap_ptr_at z next ->
witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->
branch_owners(memory t)new_top new_frames(w2n next) ->
has_word t top_key new_top ->has_word t empty_mode(n2w mode) ->
live_mode t next new_frames mode ->
(forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->
active_witness_records t next lo hi ks more top frames /\
separated_record_arrays (memory t) top frames ks more /\
(active_witness_records t next lo hi ks more new_top new_frames ->
separated_record_arrays (memory t) new_top new_frames ks more ->
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) ->
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,new_frames=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))) ->
goal)) end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more
top frames Rows Separated NewAbove (fun n0 H=>proj2(Extends n0 H)) KeepRecords)|].
intros Active Sep Locals Choice.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(owned_witness_database_keeps s t db originals n lo hi hp Owned (proj1 Ptrs)
_ Dom Endian _ _).
+ exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+ intros a _ Fits;exact(Old a Fits).
+ refine(descriptor_rows_stay s t originals hp n lo hi Size
(proj2(owned_witness_database_lookup s db originals n lo hi Owned)) _).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj (fun n0 H=>proj2(Extends n0 H))(conj Locals Choice))))].
exact(conj Blocks(conj(preserve_older_witness_graph _ _ next _ _ Blocks Graph Keep)
(preserve_older_witness_values _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with |- ?goal =>
assert(ReturnChild:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] ->
w2n child+32<=w2n next ->arena_pointers z next fp sp ->ordered_arenas next fp sp ->
witness_chain(memory z)(w2n sp)scratchEnd top frames ->
branch_owners(memory z)top frames(w2n next) ->goal)
end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(child_decode_tail entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:arena_pointers t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:has_word t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) (strlit "result") child
ltac:(discriminate));apply bind_same. }
assert(Result:live_child more child).
{ destruct Fields as[(child' & Ans & In)|(f & rec & arr & Ans & _)];
rewrite Answer in Ans;[injection Ans as <-;exact In|unfold built_record in Ans;discriminate Ans]. }
assert(Top':has_word t top_key top).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) top_key top ltac:(discriminate)).
apply(bind_other _ (strlit "result") (ValWord child) top_key top ltac:(discriminate));exact T. }
assert(Mode':has_word t empty_mode(n2w 0))
by(apply Leave;[discriminate|rewrite U;apply bind_same]).
destruct(Finish sp top frames 0 End Ord (proj1 Arena)
ltac:(rewrite Mem;exact Ch) ltac:(rewrite Mem;exact Own) Top' Mode'
ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal (fun m=>m a)Mem))
as(Active & Sep & Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) k w ltac:(congruence)).
apply(bind_other _ (strlit "result") (ValWord child) k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V & Arena & Ord & Ch & Own)|
[(child & V & Fit & Arena & Ord & Ch & Own)|(f & (q & V & NZ & Floor & Room & Arena & Ord & PhysicalFields & Ch) & Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child & Ans & _)|(frame & record & arr & Ans & Fresh & Extent & Desc & Branch & Frame & SepNew)].
{ rewrite V in Ans;unfold built_record in Ans;discriminate Ans. }
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame (memory z) q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record & Ans & Own & OldOwn).
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(record_decode_tail entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)
as(Ch' & Top' & Mode' & Slot & G & _).
pose proof(install_branch_owners entry u (ValWord(n2w 1)) q top
(w2n sp)scratchEnd frames f (w2n next) D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)
as Own'.
destruct(install_write_address entry u (ValWord(n2w 1)) q top D T Install)as(Link & Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_ & B & A & C & _);lia. }
assert(End:arena_pointers t next fp q).
{ rewrite Exit;change(arena_pointers u next fp q);unfold arena_pointers;rewrite G;exact Arena. }
assert(TopFinal:has_word t top_key q)by exact(Leave top_key q ltac:(discriminate) Top').
assert(MdFinal:has_word t empty_mode(n2w 2))by exact(Leave empty_mode (n2w 2) ltac:(discriminate) Mode').
assert(SlotFinal:has_word t(strlit "slot")(first_slot f))
by exact(Leave (strlit "slot") (first_slot f) ltac:(discriminate) Slot).
destruct(Finish q q (f::frames) 2 End Ord (proj1 Arena)
ltac:(rewrite Exit;exact Ch') ltac:(rewrite Exit;exact Own') TopFinal MdFinal
ltac:(left;split;[reflexivity|discriminate]) KeepNew)as(Old & SepOld & Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
apply Finish'.
+ change(exists a prev,w2n a+16*witness_record_rows f<=w2n next /\
record_descriptor_array t q a(witness_record_rows f)lo hi /\
witness_record_branch t ks more q f /\memory t q=panSem.Word prev /\
active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
* destruct Desc as(A & B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
--
exact(older_heap_keeps_descriptors z t arr (witness_record_rows f)next lo hi KeepNew Extent B).
* split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br & In & K & Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+ exists arr,top;split.
* rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
* split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+ intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
* rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
* apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields
ltac:(pose proof(w2n_lt sp);lia) T (EntryWord k w Diff W) Install).
+ right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
Qed.
End Qzc23.

Module Qzc24.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz18 Qz63 Qz67 Qz4d Qz9a Qz9b Qz90 Qz6b Qz95 Qzbd3 Qzbd0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition resolved_reference (ptr len hash:word 64):panSem.v 64:=
panSem.RStruct[ValWord(n2w 1);ValWord ptr;ValWord len;ValWord hash].

Local Example reference_database_lookup:
FLOOKUP guest_table(strlit "nodedb_lookup")=
Some([(strlit "db",One);(strlit "hash",One)],
(function_body guestFn_nodedb_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_witness_reference_span {F}(s t:state 64 F) hp fp sp db arr count lo hi
input size ptr len hash:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "db")db ->has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->
(forall en,framed s en hp fp sp ->witness_database_rows en db arr count lo hi) ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(resolved_reference ptr len hash)),t) ->
lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros M Arena Order Db P N Low High Owned Run.
unfold function_body in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & u & _ & Prefix & ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(after_caught_rlp _ _ _ _ start u _ (proj1 M) Prefix)
as(args & pc & ls & rt & item & z & _ & Look & Read & Rest).
set(entry:=set_locals ls(dec_clock start))in *.
assert(Pre:framed s entry hp fp sp)
by(split;[exact M|split;[exact Order|split;[exact Arena|split;repeat split;intros;reflexivity]]]).
pose proof(item_framed _ _ _ _ Look s entry z hp fp sp item Pre Read)as Post.
destruct(returned_item_words _ _ _ _ entry z item Look(proj1 M)Read)
as(tag & key & keylen & total & ->).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st) in * end.
assert(It:FLOOKUP(locals parsed)(strlit "it")=
Some(panSem.RStruct[ValWord tag;ValWord key;ValWord keylen;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(return_four _ _ _ _ parsed _ _ Inline)as(a & b & c & d & _ & B & C & _ & Val & _).
unfold resolved_reference in Val;injection Val as _ BP CN _.
assert(Pt:has_word parsed(strlit "p")input)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:has_word parsed(strlit "n")size)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,C;rewrite Pt in B;rewrite Nt in C;injection B as VB;injection C as VC;subst b c;injection BP as WP;injection CN as WN;subst ptr len;exact(conj Low High). }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(return_four _ _ _ _ _ _ _ Empty)as(a & b & c & d & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
assert(Code:code parsed=guest_table)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DBCall.
destruct(returned_bind_state _ _ _ _ _ _ _ _ DBCall)
as(vs & body & db_ls & db_sh & ret & looked & final & Args & DbLook & DbRun & Tail & ->).
assert(DbP:has_word parsed(strlit "db")db)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Db).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbP,It in Args;injection Args as <-.
unfold lookup_code in DbLook;rewrite Code,reference_database_lookup in DbLook.
destruct(_ && _)%bool;[injection DbLook as <- <- <-|discriminate DbLook].
lazymatch type of DbRun with evaluate(_,?st)=_=>set(db_entry:=st) in * end.
destruct(witness_database_result_shape db_entry looked ret DbRun)as[Miss|(vp & vn & Hit)].
{ subst ret.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,?st)=_ =>
set(current:=st) in *;
assert(Guard:eval current g=Some(ValWord(n2w 1))) by
(unfold current;cbn[eval set_var set_locals locals witness_leaf_value];
rewrite FLOOKUP_UPDATE;reflexivity)
end.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Guard in Tail.
lazymatch type of Tail with context[evaluate(DecCall ?k ?sh ?f ?es ?body,?st)] =>
destruct(evaluate(DecCall k sh f es body,st))as[[out|]res]eqn:MissRun
end.
2:{ exfalso;eapply ends_path_sound;[|exact MissRun];reflexivity. }
injection Tail as CodeMiss Last;rewrite CodeMiss,Last in MissRun.
destruct(returned_bind_state _ _ _ _ _ _ _ _ MissRun)
as(As & f & Ls & Rt & n & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
subst ret.
apply return_path_split in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Missing)
as(As & f & Ls & Rt & n & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st) in * end.
destruct(return_four _ _ _ _ current _ _ Found)as(a & b & c & d & _ & B' & C' & _ & Val & _).
assert(R:FLOOKUP(locals current)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))
by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in B',C';rewrite R in B',C';injection B' as <-;injection C' as <-.
unfold resolved_reference in Val;injection Val as _ Pv Nv _;subst vp vn.
assert(Keep:framed s db_entry hp fp sp)by exact Post.
destruct(returned_witness_database_hit db_entry looked db key arr count lo hi ptr len
Code eq_refl eq_refl (Owned _ Keep) DbRun)as(_ & _ & _ & Span).
exact Span.
Qed.
End Qzc24.

Module Qzc25.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qzbe4 Qzbe5 Qzbd3 Qz90 Qz8f Qz70 Qz63 Qz4f Qz159 Qz3ab.

Open Scope N_scope.

Theorem rlp_frame_keeps_registered_database {F}(orig en:state 64 F)
(hp fp sp db arr:word 64)n lo hi:
heap_ptr_at orig hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
owned_witness_database orig db arr n lo hi ->
Qz90.framed orig en hp fp sp ->
owned_witness_database en db arr n lo hi.
Proof.
intros Hp Top Size Owner (_ & Order & Pointers & (Dom & Endian & Kept) & _).
destruct Order as(_ & Bound & Below & _).
assert(Floor:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact(proj1 Pointers)|lia]).
apply(owned_witness_database_keeps orig en db arr n lo hi hp Owner Hp Floor Dom Endian).
- intros a Above Low;apply Kept;lia.
- apply(descriptor_rows_stay orig en arr hp n lo hi Size
(proj2(owned_witness_database_lookup orig db arr n lo hi Owner))).
intros a Above BelowHp;apply Kept;lia.
Qed.
End Qzc25.

Module Qzc26.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc19 Qza7 Qz8a Qz65 Qzc11 Qzc16 Qz69 Qzc24 Qzc25 Qzbe4 Qz63 Qz4f Qz159 Qz18 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qzd4 Qz1c5 Qz64 Qz40 Qz41 Qz54.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition slot_row_index:exp 64:=Panop Mul[loc "slot";Const(n2w 16)].
Local Definition slot_row_address:=Op Add[loc "arr";slot_row_index].
Local Definition slot_size_address:=Op Add[loc "arr";slot_row_index;Const(n2w 8)].
Local Definition resolve_slot_args:=[loc "db";panLang.Load One slot_row_address;
panLang.Load One slot_size_address].
Local Definition resolve_slot_call:=DecCall(strlit "r")(Comb[One;One;One;One])
(strlit "_resolve_step")resolve_slot_args resolve_tail.

Local Lemma resolution_arm_shape:resolve_arm=
Dec(strlit "arr")One(panLang.Load One(increment top_key(n2w 24)))resolve_slot_call.
Proof. reflexivity. Qed.

Local Lemma slot_rows_eval {F}(s:state 64 F) arr j:
has_word s(strlit "arr")arr ->has_word s(strlit "slot")(n2w j) ->
eval s slot_row_address=Some(ValWord(slice_address arr(n2w j))) /\
eval s slot_size_address=Some(ValWord(slice_address arr(n2w j)+n2w 8)%w).
Proof.
intros A J;unfold slot_row_address,slot_size_address,slot_row_index.
cbn [loc eval extra.OPT_MMAP];rewrite !A,!J;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w j*n2w 16)%w) /\
Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w j*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.

Theorem resolved_witness_slot_bounds {F}(s t:state 64 F)
(hp fp sp db originals record descriptors:word 64)n dcount j lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->w2n originals+16*n<=w2n hp ->
owned_witness_database s db originals n lo hi ->
record_descriptor_array s record descriptors dcount lo hi ->j<dcount ->
has_word s top_key record ->has_word s(strlit "slot")(n2w j) ->has_word s(strlit "db")db ->
evaluate(resolve_arm,s)=(None,t) ->
exists (en mid finish:state 64 F) value input size,
state_frame en=state_frame s /\has_word en(strlit "db")db /\
t=leave_local s (leave_local (set_var(strlit "arr")(ValWord descriptors)s)finish(strlit "r"))(strlit "arr") /\
lo<=w2n input /\w2n input+w2n size<=hi /\
has_word en(strlit "p")input /\has_word en(strlit "n")size /\
evaluate(function_body guestFn__resolve_step,en)=(Some(panSem.Return value),mid) /\
evaluate(resolve_tail,set_var(strlit "r")value
(set_locals(locals(set_var(strlit "arr")(ValWord descriptors)s))mid))=(None,finish) /\
(forall ptr len hash,value=resolved_reference ptr len hash ->lo<=w2n ptr /\w2n ptr+w2n len<=hi).
Proof.
intros M Arena Order Top OldSize Owner (Descriptor & Rows) Index TopLocal Slot Db Run.
rewrite resolution_arm_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Body & ->).
destruct(scalar_load_word _ _ _ Read)as(a & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ _ TopLocal) Read)as Cell.
rewrite Descriptor in Cell;injection Cell as <-.
set(entry:=set_var(strlit "arr")(ValWord descriptors)s)in *.
change(evaluate(resolve_slot_call,entry)=(None,u))in Body.
destruct(normal_bind _ _ _ _ _ _ _ Body)
as(args & pc & ls & rt & value & mid & finish & Args & Look & Call & Tail & ->).
assert(DbE:has_word entry(strlit "db")db)by(apply bind_other;[discriminate|exact Db]).
assert(SlotE:has_word entry(strlit "slot")(n2w j))by(apply bind_other;[discriminate|exact Slot]).
destruct(slot_rows_eval entry descriptors j (bind_same _ _ _)SlotE)as(A & B).
cbn [resolve_slot_args extra.OPT_MMAP loc]in Args.
change(eval entry(loc "db"))with(FLOOKUP(locals entry)(strlit "db"))in Args.
rewrite DbE in Args;cbn [option.OPTION_BIND]in Args.
destruct(eval entry(panLang.Load One slot_row_address))as[x|]eqn:X in Args;[|discriminate Args].
destruct(eval entry(panLang.Load One slot_size_address))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ X)as(input & ->).
destruct(scalar_load_word _ _ _ Y)as(size & ->).
injection Args as <-.
pose proof(read_cell_word _ _ _ _ A X)as PX.
pose proof(read_cell_word _ _ _ _ B Y)as PY.
destruct(Rows j Index)as(q & n0 & Old & Span).
destruct Old as(OldP & OldN).
change(memory s(slice_address descriptors(n2w j))=panSem.Word input)in PX.
change(memory s(slice_address descriptors(n2w j)+n2w 8)%w=panSem.Word size)in PY.
rewrite OldP in PX;injection PX as EqP;subst q.
rewrite OldN in PY;injection PY as EqN;subst n0.
assert(Fn:FLOOKUP guest_table(strlit "_resolve_step")=Some
([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code entry)with(code s)in Look.
rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;
[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st) in * end.
destruct Span as(L & _ & H).
exists callee,mid,finish,value,input,size.
do 3 (split;[reflexivity|]).
split;[exact L|split;[exact H|split;[reflexivity|split;[reflexivity|split;[exact Call|split;[exact Tail|]]]]]].
intros ptr len hash Eq;rewrite Eq in Call.
refine(returned_witness_reference_span callee mid hp fp sp db originals n lo hi input size ptr len hash
M Arena Order eq_refl eq_refl eq_refl L H _ Call).
intros en Framed.
apply(owned_witness_database_lookup en db originals n lo hi).
exact(rlp_frame_keeps_registered_database callee en hp fp sp db originals n lo hi
(proj1 Arena) Top OldSize Owner Framed).
Qed.
End Qzc26.

Module Qzc27.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qzbd2 Qz3 Qz1c5 Qzbd0.

Open Scope N_scope.

Local Definition lookup_miss:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition lookup_pointer:=panLang.Load One(RField 1(Var Local(strlit "r"))):exp 64.
Local Definition lookup_length:exp 64:=panLang.Load One(Op Add[RField 1(Var Local(strlit "r"));Const(n2w 8)]).
Local Definition lookup_hit:exp 64:=panLang.RStruct[Const(n2w 1);lookup_pointer;lookup_length].

Theorem witness_database_word_result {F}(s t:state 64 F) out:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->
out=witness_leaf_value (n2w 0)(n2w 0)(n2w 0) \/
exists p n,out=witness_leaf_value (n2w 1)p n.
Proof.
intro Run.
destruct(reaches_lexical_return (function_body guestFn_nodedb_lookup)s t out eq_refl Run)
as(e & entry & In & _ & Return).
change(List.In e[lookup_miss;lookup_hit])in In.
destruct In as[<-|[<-|[]]].
- left;injection Return as <-;reflexivity.
- right;unfold lookup_hit in Return;cbn [eval extra.OPT_MMAP]in Return.
destruct(eval entry lookup_pointer)as[a|]eqn:A in Return;[|discriminate Return].
destruct(eval entry lookup_length)as[b|]eqn:B in Return;[|discriminate Return].
destruct(scalar_load_word _ _ _ A)as(p & ->).
destruct(scalar_load_word _ _ _ B)as(n & ->).
exists p,n;injection Return as <-;reflexivity.
Qed.
End Qzc27.

Module Qzc28.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc27 Qz9a Qz9b Qzbd0 Qz4d Qz67 Qz3 Qz5 Qz1 Qz150 Qz1c Qz4a Qze7 Qz6b Qz47.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma loaded_row_result_words {F}(s t entry:state 64 F)answer:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return answer),t) ->
FLOOKUP(locals entry)(strlit "r")=Some answer ->
exists p n,eval entry(RField 1(loc "r"))=Some(ValWord p) /\
eval entry(RField 2(loc "r"))=Some(ValWord n).
Proof.
intros Run Binding.
destruct(witness_database_word_result s t answer Run)as[->|(p & n & ->)].
- exists(n2w 0),(n2w 0);cbn [eval loc];rewrite Binding;split;reflexivity.
- exists p,n;cbn [eval loc];rewrite Binding;split;reflexivity.
Qed.

Theorem resolved_reference_payload_words {F}(s t:state 64 F) input size (p n:panSem.v 64) hash:
code s=guest_table ->has_word s(strlit "p")input ->has_word s(strlit "n")size ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);p;n;ValWord hash])),t) ->
exists ptr len,p=ValWord ptr /\n=ValWord len.
Proof.
intros C P N Run.
unfold function_body in Run;cbn [guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & u & _ & Prefix & ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(after_caught_rlp _ _ _ _ start u _ C Prefix)
as(args & pc & ls & rt & item & z & _ & Look & Read & Rest).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st) in * end.
apply return_path_split in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(return_four _ _ _ _ parsed _ _ Inline)as(a & b & c & d & _ & B & L & _ & Val & _).
assert(Pt:has_word parsed(strlit "p")input)
by(unfold parsed,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:has_word parsed(strlit "n")size)
by(unfold parsed,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn [eval]in B,L;rewrite Pt in B;rewrite Nt in L;injection B as <-;injection L as <-.
injection Val as _ BP NL _;exists input,size;split;congruence. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(return_four _ _ _ _ _ _ _ Empty)as(a & b & c & d & [= <-] & _ & _ & _ & Value & _).
discriminate Value. }
assert(Code:code parsed=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DbCall.
destruct(returned_bind_state _ _ _ _ _ _ _ _ DbCall)
as(vs & body & db_ls & db_sh & answer & looked & final & _ & DbLook & DbRun & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "nodedb_lookup")=Some
([(strlit "db",One);(strlit "hash",One)],(function_body guestFn_nodedb_lookup,Comb[One;One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in DbLook;rewrite Code,Fn in DbLook.
destruct(_ && _)%bool in DbLook;[injection DbLook as <- <- <-|discriminate DbLook].
apply return_path_split in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Missing)
as(As & f & Ls & Rt & n0 & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _).
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st) in * end.
destruct(return_four _ _ _ _ current _ _ Found)as(a & b & c & d & _ & B & L & _ & Val & _).
assert(Binding:FLOOKUP(locals current)(strlit "r")=Some answer)
by(unfold current;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(loaded_row_result_words _ _ current answer DbRun Binding)as(ptr & len & R & W).
change(eval current(RField 1(loc "r"))=Some b)in B.
change(eval current(RField 2(loc "r"))=Some c)in L.
rewrite R in B;rewrite W in L;injection B as <-;injection L as <-.
injection Val as _ BP NL _;exists ptr,len;split;congruence.
Qed.
End Qzc28.

Module Qzc29.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc26 Qzc28 Qzc24 Qzc1c Qz349 Qz9b Qza7 Qz8a Qzc1a Qzc19 Qzbe4 Qzbe5 Qzbd3 Qz65 Qz62 Qz60 Qz63 Qz4f Qz159 Qz18 Qz378 Qzbd1 Qz973 Qz930 Qzc10 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz40 Qz54 Qz70 Qz8f Qz344 Qzc1b Qz42.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_frame_item(frame:witness_frame):N:=
match frame with ExtensionFrame=>1|BranchFrame i=>i end.

Definition witness_next_payload {F}(s:state 64 F) lo hi live descends :=
if descends:bool then exists p n,has_word s(strlit "cur_p")p /\has_word s(strlit "cur_n")n /\
lo<=w2n p /\w2n p+w2n n<=hi
else exists child,has_word s(strlit "result")child /\live_child live child.

Theorem resolve_iteration_keeps_graph {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
witness_forest s hp lo hi kinds live ->
has_word s top_key top ->has_word s empty_mode(n2w 2) ->has_word s(strlit "db")db ->
has_word s(strlit "slot")(n2w(witness_frame_item frame)) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next ks more descends,w2n hp<=w2n next /\
arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key top /\has_word t empty_mode(n2w(resolve_mode descends)) /\
witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\
active_witness_records t next lo hi ks more top(frame::rest) /\
separated_record_arrays (memory t) top(frame::rest) ks more /\
owned_witness_database t db originals n lo hi /\
witness_forest t next lo hi ks more /\witness_next_payload t lo hi more descends /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\(forall n0,live n0 ->ks n0=kinds n0) /\
has_word t(strlit "db")db /\(forall v,has_word s go_key v ->has_word t go_key v).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(enter_resolution s Mode)in Run.
assert(HpRange:w2n hp<=w2n heap_limit)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array & prev & _ & Descriptor & _ & _ & _).
assert(Small:witness_frame_item frame<witness_record_rows frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_ & _ & _ & (Fits & _) & _);cbn;lia. }
destruct(resolved_witness_slot_bounds s t hp fp sp db originals top rec_array n
(witness_record_rows frame)(witness_frame_item frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee & mid & finish & value & input & size & Layout & DbC & Exit & InL & InH &
P & N & Call & Tail & Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in *.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in *.
assert(Code:code callee=guest_table)by exact(eq_trans(f_equal (@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal (@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal (@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal (@globals _ _)Layout).
assert(Ptrs:arena_pointers callee hp fp sp)by(unfold arena_pointers;rewrite G;exact Arena).
destruct(resolve_step_post callee mid hp fp sp value Map Ptrs Order Call)
as(next & Grow & NextOrder & Next & High & Choice).
assert(T:has_word enter top_key top)
by(unfold has_word,enter,before,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Above _];change(memory mid a=memory s a);rewrite <-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(resolve_tail_footprint enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_ & Low & End & _);apply frame_slot_offset;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_ & Low & _);destruct NextOrder as(_ & A & B & C & _);lia. }
destruct(resolve_step_heap callee mid hp fp sp value Map Ptrs Order Call)as(Old & _).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ _ Chain Ceiling Seat (or_intror(or_intror eq_refl)))].
destruct(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)
as(Above & _);rewrite <-Mem;apply High;exact Above. }
assert(Incoming:witness_forest callee hp lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct Incoming as(Blocks & Graph & Values).
assert(Outcome:exists ks more descends,witness_forest mid next lo hi ks more /\
(forall n0,live n0 ->more n0 /\ks n0=kinds n0) /\witness_nodes_added_above(w2n hp)live more /\
has_word finish top_key top /\has_word finish empty_mode(n2w(resolve_mode descends)) /\
witness_next_payload finish lo hi more descends /\
globals finish=globals mid /\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child & Result & ChildBound)|(p0 & n0 & hash & Result)].
- rewrite Result in Call,R.
destruct(resolved_child_has_witness_graph callee mid hp fp sp child lo hi kinds live
Map Ptrs Order Blocks Graph Values Call)
as(end_heap & ks & more & Ptr & _ & NewBlocks & NewGraph & NewValues & Live & Monotone & Growth).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as <-.
destruct(resolved_witness_state false enter finish top child (n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & Child & Global & Ch & _).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(resolved_reference_payload_words callee mid input size p0 n0 hash Code P N Call)
as(ptr & len & -> & ->).
destruct(Bounds ptr len hash Result)as(L & H).
rewrite Result in R.
destruct(resolved_witness_state true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & (CurP & CurN) & Global & Ch & _).
exists kinds,live,true;split.
+ split.
* destruct Blocks as(Fit & Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
* exact(conj(preserve_older_witness_graph _ _ hp _ _ Blocks Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Blocks Values Old)).
+ split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks & more & descends & (LayoutMid & GraphMid & ValuesMid) &
Extends & NewAbove & FinalTop & Md & Payload & Global & Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
has_word finish key w ->has_word t key w).
{ intros key w Diff Arr W;rewrite Exit;apply leave_word;[congruence|apply leave_word;[congruence|exact W]]. }
assert(NextT:arena_pointers t next fp sp).
{ rewrite Exit;change(arena_pointers finish next fp sp);unfold arena_pointers;rewrite Global;exact Next. }
assert(Owned:owned_witness_database t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
refine(owned_witness_database_keeps s t db originals n lo hi hp Db (proj1 Arena)
_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(descriptor_rows_stay s t originals hp n lo hi DbSize
(proj2(owned_witness_database_lookup s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more top(frame::rest)
Records Separated NewAbove (fun j J=>proj2(Extends j J)) KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(witness_forest finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(preserve_older_witness_graph _ _ next _ _ LayoutMid GraphMid KeepNew)
(preserve_older_witness_values _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold has_word;rewrite(Qz42.framed_sound (strlit "db") resolve_arm eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ intros v V;unfold has_word;rewrite(Qz42.framed_sound go_key resolve_arm eq_refl s t None Run Logic.I);exact V. }
destruct descends.
+ destruct Payload as(p & n0 & CurP & CurN & L & H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+ destruct Payload as(child & Returned & Live);exists child;split.
* apply Final;[discriminate|discriminate|exact Returned].
* exact Live.
Qed.
End Qzc29.

Module Qzc2a.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzbd1 Qz378 Qzaff Qz973 Qz4a Qz425.

Open Scope N_scope.

Local Lemma separated_witness_words limit kinds live (a b:word 64) i j:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live a ->live b ->i+8<=trie_block_bytes(kinds a) ->j+8<=trie_block_bytes(kinds b) ->
(a<>b \/i<>j) ->(a+n2w i)%w<>(b+n2w j)%w.
Proof.
intros (Fit & SeparatedRanges) Limit A B FitsA FitsB Different Eq.
apply(f_equal w2n)in Eq.
pose proof(Fit a A)as Ba;pose proof(Fit b B)as Bb.
rewrite !frame_slot_offset in Eq by lia.
destruct(decide(a=b))as[->|Ne];[destruct Different;[contradiction|lia]|].
destruct(SeparatedRanges a b A B Ne);lia.
Qed.

Local Lemma structural_observation_offset kinds live addr:
structural_cell kinds live addr ->
exists node off,live node /\addr=(node+n2w off)%w /\
off+8<=trie_block_bytes(kinds node) /\
(off=0 \/ (kinds node=extension_block /\off=48) \/
(kinds node=branch_block /\exists i,i<16 /\off=32+i*8)).
Proof.
intros(node & In & At);destruct At as[->|At].
- exists node,0;split;[exact In|split;[rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[destruct(kinds node);cbn [trie_block_bytes];lia|left;reflexivity].
- destruct(kinds node)eqn:Kind;try contradiction.
+ exists node,48;split;[exact In|split;[exact At|split;[rewrite Kind;cbn [trie_block_bytes];lia|]]].
right;left;split;[exact Kind|reflexivity].
+ destruct At as(i & Lt & ->).
exists node,(32+i*8);split;[exact In|split;[reflexivity|split;[rewrite Kind;cbn [trie_block_bytes];lia|]]].
right;right;split;[exact Kind|exists i;auto].
Qed.

Local Lemma value_observation_offset kinds live addr:
trie_value_cells kinds live addr ->
exists node off,live node /\addr=(node+n2w off)%w /\
off+8<=trie_block_bytes(kinds node) /\48<=off.
Proof.
intros(node & start & In & Point & Seat).
destruct(kinds node)eqn:Kind;cbn [trie_value_offset]in Point;try discriminate Point;
injection Point as <-;destruct Seat as[->| ->].
all:do 2 eexists;split;[exact In|split;[reflexivity|rewrite Kind;cbn [trie_block_bytes];lia]].
Qed.

Lemma structural_observation_avoids_metadata limit kinds live (node addr:word 64) off:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live node ->off+8<=trie_block_bytes(kinds node) ->
(off=8 \/off=16 \/off=24 \/off=160 \/off=168) ->
structural_cell kinds live addr ->addr<>(node+n2w off)%w.
Proof.
intros Layout Limit Live Offset Metadata Observe.
destruct(structural_observation_offset kinds live _ Observe)as(old & i & In & -> & Room & Role).
apply(separated_witness_words limit kinds live old node i off Layout Limit In Live Room Offset).
right;intros ->;destruct Role as[Zero|[(_ & Ext)|(K & j & J & Eq)]];
destruct Metadata as[->|[->|[->|[->| ->]]]];lia.
Qed.

Theorem witness_metadata_preserves_graph (before after:word_heap) limit kinds live
(node:word 64) off lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live node ->off+8<=trie_block_bytes(kinds node) ->(off=8 \/off=16 \/off=24) ->
holds(trie_graph_assertion kinds live)before ->holds(witness_value_slices lo hi kinds live)before ->
(forall a,a<>(node+n2w off)%w ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros Layout Limit Live Offset Meta Graph Values Keep;split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
eapply structural_observation_avoids_metadata;[exact Layout|exact Limit|exact Live|exact Offset| |exact Read].
destruct Meta as[->|[->| ->]];auto 8.
- apply(holds_local _ before after);[|exact Values].
intros a Observe;apply Keep.
destruct(value_observation_offset _ _ _ Observe)as(old & i & In & -> & Room & Lower).
apply(separated_witness_words limit kinds live old node i off Layout Limit In Live Room Offset).
right;destruct Meta as[->|[->| ->]];lia.
Qed.

Theorem witness_branch_writes_value (before after:word_heap) limit kinds live
(branch:word 64) lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live branch ->kinds branch=branch_block ->
holds(trie_graph_assertion kinds live)before ->holds(witness_value_slices lo hi kinds live)before ->
trie_witness_span lo hi 160
(theWord(after(branch+n2w 160)%w))(theWord(after(branch+n2w 168)%w)) ->
(forall a,w2n a+8<=limit ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros Layout Limit Live Kind Graph Values Span Keep.
assert(A:160+8<=trie_block_bytes(kinds branch))by(rewrite Kind;cbn [trie_block_bytes];lia).
assert(B:168+8<=trie_block_bytes(kinds branch))by(rewrite Kind;cbn [trie_block_bytes];lia).
assert(Below:forall node off,live node ->off+8<=trie_block_bytes(kinds node) ->
w2n(node+n2w off)%w+8<=limit).
{ intros node off In Room;pose proof(proj1 Layout node In)as Extent.
rewrite frame_slot_offset by lia;lia. }
split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
+ destruct(structural_observation_offset kinds live a Read)as(node & off & In & -> & Room & _).
exact(Below node off In Room).
+ exact(structural_observation_avoids_metadata limit kinds live branch a 160
Layout Limit Live A (or_intror(or_intror(or_intror(or_introl eq_refl))))Read).
+ exact(structural_observation_avoids_metadata limit kinds live branch a 168
Layout Limit Live B (or_intror(or_intror(or_intror(or_intror eq_refl))))Read).
- intros node off In Value;change(trie_witness_span lo hi off
(theWord(after(node+n2w off)%w))(theWord(after(node+n2w(off+8))%w))).
destruct(decide(node=branch))as[->|Ne].
+ rewrite Kind in Value;injection Value as <-.
exact Span.
+ assert(Fits:off+16<=trie_block_bytes(kinds node)).
{ destruct(kinds node)eqn:NodeKind;cbn [trie_value_offset]in Value;try discriminate Value;
injection Value as <-;cbn [trie_block_bytes];lia. }
assert(Old:forall i,i+8<=trie_block_bytes(kinds node) ->after(node+n2w i)%w=before(node+n2w i)%w).
{ intros i Room;apply Keep;[exact(Below node i In Room)| |].
- exact(separated_witness_words _ _ _ _ _ _ _ Layout Limit In Live Room A (or_introl Ne)).
- exact(separated_witness_words _ _ _ _ _ _ _ Layout Limit In Live Room B (or_introl Ne)). }
rewrite !Old by lia;exact(Values node off In Value).
Qed.
End Qzc2a.

Module Qzc2b.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz98 Qz60 Qz1 Qz4a Qz50 Qz51 Qz3 Qz973 Qz930 Qzc2a Qzbd1 Qz378 Qzc1c.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition nonzero_word(k:mlstring):exp 64:=
Cmp NotEqual(Const(n2w 0))(Cmp NotEqual(Var Local k)(Const(n2w 0))).

Local Lemma write_hash_shape:
write_hash=If(Op And[nonzero_word(strlit "hash");nonzero_word(strlit "result")])
(Store(increment (strlit "result")(n2w 24))(Var Local(strlit "hash"))) Skip.
Proof. reflexivity. Qed.

Theorem returning_witness_hash_footprint {F}(s t:state 64 F) result:
has_word s(strlit "result")result ->evaluate(write_hash,s)=(None,t) ->
globals t=globals s /\locals t=locals s /\
((result<>n2w 0 /\forall a,a<>(result+n2w 24)%w ->memory t a=memory s a) \/
memory t=memory s).
Proof.
intros R Run;rewrite write_hash_shape,evaluate_eqn in Run.
cbn [evaluate_body nonzero_word eval extra.OPT_MMAP]in Run;rewrite R in Run.
destruct(FLOOKUP(locals s)(strlit "hash"))as[[[hash]| | ]|]eqn:H;try discriminate Run.
cbn [ValWord option.OPTION_BIND word_cmp]in Run.
destruct(bool_decide(hash=n2w 0))eqn:HashZero;
destruct(bool_decide(result=n2w 0))eqn:ResultZero;cbn [negb]in Run.
all:assert(A:bool_decide((n2w 0:word 64)=n2w 0)=true)by reflexivity.
all:assert(B:bool_decide((n2w 0:word 64)=n2w 1)=false)by reflexivity.
all:rewrite ?A,?B in Run.
all:cbn [negb andb list.EVERY List.map option_map ValWord wordLang.word_op]in Run.
all:lazymatch type of Run with context[list.FOLDR word_and ?seed ?values] =>
let result := eval vm_compute in (w2n(list.FOLDR word_and seed values)) in
replace (list.FOLDR word_and seed values) with (n2w result:word 64) in Run
by(apply(proj1(w2n_11 _ _));vm_compute;reflexivity)
end.
all:cbn [andb ValWord]in Run.
all:assert(C:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
all:rewrite ?A,?C in Run;cbn [negb]in Run.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- assert(Ne:result<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(stored_word s t (increment(strlit "result")(n2w 24)) (Var Local(strlit "hash"))
_ hash (increment_eval s _ _ (n2w 24)R) H Run)
as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G).
exact(conj G(conj L(or_introl(conj Ne Other)))).
Qed.

Theorem witness_resume_hash_keeps_forest {F}(s t:state 64 F) (hp result:word 64) lo hi kinds live:
witness_forest s hp lo hi kinds live ->
live_child live result ->has_word s(strlit "result")result ->
evaluate(write_hash,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
globals t=globals s /\locals t=locals s /\
(forall a,memory t a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w).
Proof.
intros (Layout & Graph & Values) Child R Run.
destruct(returning_witness_hash_footprint s t result R Run)as(G & L & Writes).
destruct Writes as[(Nonzero & Keep)|Mem].
- assert(Live:live result)by(destruct Child as[Z|In];[contradiction|exact In]).
assert(Room:24+8<=trie_block_bytes(kinds result))by(destruct(kinds result);cbn[trie_block_bytes];lia).
split.
+ split;[exact Layout|].
exact(witness_metadata_preserves_graph (memory s)(memory t)(w2n hp)kinds live
result 24 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live Room
(or_intror(or_intror eq_refl))Graph Values Keep).
+ split;[exact G|split;[exact L|]].
intros a Change;exists result;split;[exact Live|].
destruct(decide(a=(result+n2w 24)%w))as[Eq|Other];[exact Eq|].
exfalso;exact(Change(Keep a Other)).
- split;[unfold witness_forest;rewrite Mem;exact(conj Layout(conj Graph Values))|].
split;[exact G|split;[exact L|intros a Change;rewrite Mem in Change;contradiction]].
Qed.
End Qzc2b.

Module Qzc2c.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc1b Qzc1a Qzc19 Qz69 Qz4a Qz62 Qz973 Qz930 Qza8 Qz378.

Open Scope N_scope.

Definition witness_node_destination kinds live (addr:word 64):Prop:=
exists node off,live node /\off+8<=trie_block_bytes(kinds node) /\addr=(node+n2w off)%w.

Theorem descriptor_array_avoids_witness_writes {F}(s t:state 64 F) arr count (hp:word 64) lo hi kinds live:
bounded_descriptors s arr count lo hi ->
w2n arr+16*count<=w2n hp ->trie_blocks(w2n hp)live kinds ->
witness_range_separated(w2n arr)(w2n arr+16*count)kinds live ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a) ->
bounded_descriptors t arr count lo hi.
Proof.
intros Rows Extent Layout Disjoint Writes.
assert(Keep:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*count ->memory t a=memory s a).
{ intros a Low High;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Room & Eq).
exact(False_rect _(witness_node_word_avoids_range _ _ _ _ _ node a off Layout
ltac:(pose proof(w2n_lt hp);lia)In Room Disjoint Low High Eq)). }
intros i I;destruct(Rows i I)as(ptr & len & Data & Span);exists ptr,len;split;[|exact Span].
assert(Start:w2n(slice_address arr(n2w i))=w2n arr+16*i).
{ rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Length:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+16*i+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Data as(P & L);unfold descriptor;split.
- rewrite Keep;[exact P|rewrite Start;lia|rewrite Start;lia].
- rewrite Keep;[exact L|rewrite Length;lia|rewrite Length;lia].
Qed.

Theorem active_records_avoid_witness_writes {F}(s t:state 64 F) hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
trie_blocks(w2n hp)live kinds ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
active_witness_records t hp lo hi kinds live top frames /\
separated_record_arrays (memory t) top frames kinds live.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active SeparatedRanges Layout Writes Keep;
[exact(conj Logic.I Logic.I)|].
destruct Active as(arr & prev & Extent & (Pointer & Rows) & Branch & Link & Tail).
destruct SeparatedRanges as(other & earlier & Ptr & L & Range & Ranges).
rewrite Pointer in Ptr;injection Ptr as Eq;subst other.
rewrite Link in L;injection L as Eq;subst earlier.
destruct(IH prev Tail Ranges Layout Writes)as(Remaining & RemainingRanges).
{ intros a Cell;apply Keep;right;right;right;exists prev;exact(conj Link Cell). }
assert(Arr:memory t(top+n2w 24)%w=panSem.Word arr).
{ rewrite Keep;[exact Pointer|right;right;left;reflexivity]. }
assert(Older:memory t top=panSem.Word prev).
{ rewrite Keep;[exact Link|now left]. }
split.
- exists arr,prev;split;[exact Extent|split].
+ split;[exact Arr|].
exact(descriptor_array_avoids_witness_writes s t arr (witness_record_rows frame) hp lo hi
kinds live Rows Extent Layout Range Writes).
+ split;[|exact(conj Older Remaining)].
destruct frame;[exact Logic.I|].
destruct Branch as(node & In & Kind & Field).
exists node;split;[exact In|split;[exact Kind|]].
rewrite Keep;[exact Field|right;left;reflexivity].
- exists arr,prev;exact(conj Arr(conj Older(conj Range RemainingRanges))).
Qed.

Theorem active_records_have_branch_owners {F}(s:state 64 F) hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
trie_blocks(w2n hp)live kinds ->
branch_owners(memory s)top frames(w2n hp).
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Layout;[exact Logic.I|].
destruct Active as(arr & prev & _ & _ & Branch & Link & Tail).
split.
- destruct frame;[exact Logic.I|].
destruct Branch as(node & In & Kind & Field).
exists node;split;[exact Field|].
pose proof(proj1 Layout node In)as Bound;rewrite Kind in Bound;exact Bound.
- exists prev;exact(conj Link(IH prev Tail Layout)).
Qed.

Lemma live_child_header_bound kinds live (hp child:word 64):
32<=w2n hp ->trie_blocks(w2n hp)live kinds ->live_child live child ->
w2n child+32<=w2n hp.
Proof.
intros Min (Fit & _) [->|In];[exact Min|].
specialize(Fit child In);destruct(kinds child);cbn[trie_block_bytes]in Fit;lia.
Qed.
End Qzc2c.

Module Qzc2d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import Qzbe4 Qzbd3 Qzbe5 Qzc1b Qz159 Qz3ab Qz973 Qz930 Qzbe2 Qzbe3.

Open Scope N_scope.

Definition protected_witness_database {F}(s:state 64 F) tab arr n lo hi (end_db:word 64):Prop:=
exists keys nodes order cap,
database_index_owned s tab keys nodes order cap n (database_row_address arr n) /\
2*n<=cap /\w2n order+(cap+1)*8<=w2n end_db /\
w2n arr+16*n<=w2n end_db /\bounded_witness_rows s arr n lo hi.

Theorem protect_existing_witness_database {F}(s:state 64 F) tab arr n lo hi end_db:
owned_witness_database s tab arr n lo hi ->heap_ptr_at s end_db ->
w2n arr+16*n<=w2n end_db ->protected_witness_database s tab arr n lo hi end_db.
Proof.
intros(keys & nodes & order & cap & Index & Count & (hp & Ptr & Fit) & Rows) End Room.
unfold heap_ptr_at in End;rewrite End in Ptr;injection Ptr as Same;subst hp.
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj(proj1 Fit)(conj Room Rows)))).
Qed.

Theorem protected_witness_database_owned {F}(s:state 64 F) tab arr n lo hi end_db:
protected_witness_database s tab arr n lo hi end_db ->
allocated_through(w2n end_db)(globals s) ->owned_witness_database s tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & Count & Fit & _ & Rows)(hp & Ptr & Span).
exists keys,nodes,order,cap;split;[exact Index|split;[exact Count|split;[|exact Rows]]].
exists hp;split;[exact Ptr|lia].
Qed.

Theorem protected_witness_database_keeps {F}(s t:state 64 F) tab arr n lo hi end_db:
protected_witness_database s tab arr n lo hi end_db ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n end_db ->memory t a=memory s a) ->
protected_witness_database t tab arr n lo hi end_db.
Proof.
intros(keys & nodes & order & cap & Index & Count & Extent & Size & Rows) Dom Endian Keep.
exists keys,nodes,order,cap;split.
- exact(database_owned_interval_frame s t tab keys nodes order cap n _ end_db
Index Extent Count Dom Endian (fun a _ Fit=>Keep a Fit)).
- split;[exact Count|split;[exact Extent|split;[exact Size|]]].
exact(descriptor_rows_stay s t arr end_db n lo hi Size Rows(fun a _ Fit=>Keep a Fit)).
Qed.

Theorem witness_database_survives_node_writes {F}(s t:state 64 F) tab arr n lo hi end_db
limit kinds live:
protected_witness_database s tab arr n lo hi end_db ->
trie_blocks limit live kinds ->limit<=dimword 64 ->
witness_range_separated 0 (w2n end_db) kinds live ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->
exists node off,live node /\off+8<=trie_block_bytes(kinds node) /\a=(node+n2w off)%w) ->
protected_witness_database t tab arr n lo hi end_db.
Proof.
intros Db Layout Limit Sep Dom Endian Writes.
apply(protected_witness_database_keeps s t tab arr n lo hi end_db Db Dom Endian).
intros a Fits;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a Changed)as(node & off & Live & Room & Eq).
exact(False_rect _(witness_node_word_avoids_range 0 (w2n end_db) limit kinds live
node a off Layout Limit Live Room Sep ltac:(lia) Fits Eq)).
Qed.
End Qzc2d.

Module Qzc2e.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz98 Qz99 Qz93 Qzc2b Qzc2c Qzc2d Qzc1b Qzc1a Qz62 Qz60 Qz65 Qz63 Qz4f Qzc1c Qz973 Qz930 Qz40 Qz150 Qz1c Qz1 Qz18.

Open Scope N_scope.
Local Opaque evaluate.

Definition selected_resume frame:prog 64:=
match frame with ExtensionFrame=>resume_extension|BranchFrame _=>resume_branch end.

Local Definition resume_dispatch:prog 64:=
match resume_nonempty with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.

Local Lemma resume_dispatch_shape:
resume_dispatch=If (Cmp asm.Equal (panLang.Load One(increment top_key(n2w 8))) (Const(n2w 1)))
resume_extension resume_branch.
Proof. reflexivity. Qed.

Theorem witness_resume_hash_entry {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
evaluate(snd witness_loop,s)=(None,t) ->
exists entry last,
evaluate(selected_resume frame,entry)=(None,last) /\t=leave_local s last(strlit "hash") /\
mapped entry /\arena_pointers entry hp fp sp /\
witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\
witness_forest entry hp lo hi kinds live /\
active_witness_records entry hp lo hi kinds live top(frame::rest) /\
separated_record_arrays (memory entry) top(frame::rest) kinds live /\
protected_witness_database entry db arr n lo hi end_db /\
(forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(hash & last & _ & Body & ->).
set(start:=set_var (strlit "hash")hash s)in Body.
destruct(seq_done _ _ _ _ Body)as(entry & Store & Dispatch).
assert(S:forall key w,key<>strlit "hash" ->has_word s key w ->has_word start key w).
{ intros key w Ne W;unfold start;apply bind_other;[congruence|exact W]. }
destruct(witness_resume_hash_keeps_forest start entry hp child lo hi kinds live Forest Live
(S (strlit "result")child ltac:(discriminate)Child) Store)as(New & G & L & Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base & Heap & Fp & Sp & _).
change(2701131776<=w2n hp)in Base.
pose proof(live_child_header_bound kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(hash_store_effect start entry child sp
(S (strlit "result")child ltac:(discriminate)Child) HeadBound Store)
as(_ & _ & Above).
assert(Locs:forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
{ intros key w Ne W;unfold has_word;rewrite L;exact(S key w Ne W). }
assert(T:has_word entry top_key top)by exact(Locs top_key top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a (Low & _);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->witness_node_destination kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node & In & At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(active_records_avoid_witness_writes s entry hp lo hi kinds live top(frame::rest)
Records Separated (proj1 Forest)(fun a _=>NewWrites a))as(NewRecords & NewSeparated).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd
a Chain Limit A);lia. }
assert(FinalDb:protected_witness_database entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
exact(witness_database_survives_node_writes s entry db arr n lo hi end_db
(w2n hp)kinds live Db (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia) Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(selected_resume frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_ & _ & _ & Fields & _).
destruct frame;[eapply extension_kind_dispatch|eapply branch_kind_dispatch];
[exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(mapped_preserved _ _ _ _ Store M)|split;[unfold arena_pointers;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb Locs))))).
Qed.
End Qzc2e.

Module Qzc2f.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import Qz92 Qzc2a Qz91 Qz3e Qz65 Qzc1c Qz4a Qz8c Qz64 Qz973 Qz930 Qzbd1 Qz378 Qz1 Qz1c.

Open Scope N_scope.
Local Opaque evaluate.

Theorem finish_witness_fields_keep_forest {F}(s t:state 64 F) key (hp node top:word 64) lo hi kinds live:
has_word s key node ->has_word s top_key top ->live node ->
witness_forest s hp lo hi kinds live ->
evaluate(finish_node_fields key,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\globals t=globals s /\
(forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Top Live (Layout & Graph & Values) Run.
unfold finish_node_fields in Run.
destruct(seq_done _ _ _ _ Run)as(u & PutPtr & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & PutLen & Tail).
destruct(copy_frame_field_effect key 8 48 s u node top Node Top PutPtr)
as(Lu & Gu & _ & KeepU).
assert(Nu:has_word u key node)by(unfold has_word;rewrite Lu;exact Node).
assert(Tu:has_word u top_key top)by(unfold has_word;rewrite Lu;exact Top).
destruct(copy_frame_field_effect key 16 56 u v node top Nu Tu PutLen)
as(_ & Gv & _ & KeepV).
assert(Fit:forall off,off<=24 ->off+8<=trie_block_bytes(kinds node)).
{ intros off H;destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(witness_metadata_preserves_graph (memory s)(memory u)(w2n hp)kinds live
node 8 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live (Fit 8 ltac:(lia))
(or_introl eq_refl)Graph Values KeepU)as(GraphU & ValuesU).
destruct(witness_metadata_preserves_graph (memory u)(memory v)(w2n hp)kinds live
node 16 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live (Fit 16 ltac:(lia))
(or_intror(or_introl eq_refl))GraphU ValuesU KeepV)as(GraphV & ValuesV).
unfold finish_witness_node,restore_slot in Tail.
destruct(seq_done _ _ _ _ Tail)as(last & SetTop & SetResult).
destruct(assignment_state _ _ _ _ SetTop)as(next & _ & ->).
destruct(assignment_state _ _ _ _ SetResult)as(result & _ & ->).
split;[exact(conj Layout(conj GraphV ValuesV))|].
split;[change(globals v=globals s);congruence|].
intros a Ptr Len;change(memory v a=memory s a).
rewrite KeepV,KeepU;[reflexivity|exact Ptr|exact Len].
Qed.
End Qzc2f.

Module Qzc30.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz99 Qz62 Qz65 Qz63 Qz4f Qzc1c Qzc2f Qz92 Qz94 Qz67 Qz4a Qz972 Qz3 Qz1 Qz18 Qz973 Qz930 Qz975 Qzbd1 Qz378 Qz425 Qz1c Qz40 Qz150 Qzd4 Qz159 Qz344 Qz5 Qz1c5.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem fresh_extension_witness_forest {F}(s t:state 64 F) hp fp sp nib len child ret lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->
has_word s(strlit "child")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let ks:=extended_kind kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
fresh_node s t hp 56 ret /\witness_forest t (heap_next hp(n2w 56)) lo hi ks more.
Proof.
intros M Arena Order Nib Len Child Valid (Blocks & Graph & Values) Run ks more.
assert(Args:scalar_bindings(List.map strlit["nib";"nlen";"child"])s)
by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret (proj1 M)(proj1 Arena)(proj1(proj2 Order))Args Run)as Fresh.
destruct(extension_publishes_child s t hp nib len child ret (proj1 M)(proj1 Arena)Nib Len Child Run)
as(Tag & Link).
split;[exact Fresh|].
destruct Fresh as(_ & Extent & _ & _ & Outside).
assert(Edge:stored_edges more extension_block(memory t)hp).
{ cbn [stored_edges];rewrite Link;destruct Valid as[->|In];[left;reflexivity|right;left;exact In]. }
assert(Old:old_heap_words s t hp).
{ intros a Fit;apply Outside;left;lia. }
exact(publish_witness_graph_node (memory s)(memory t)hp(w2n(heap_next hp(n2w 56)))lo hi
kinds live extension_block Blocks Extent Graph Values
Old Tag Edge
(fun off H=>False_rect _ ltac:(discriminate H))).
Qed.

Theorem witness_extension_resume_keeps_forest {F}(s t:state 64 F) hp fp sp top child lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_extension,s)=(None,t) ->
let ks:=extended_kind kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
witness_forest t (heap_next hp(n2w 56)) lo hi ks more /\
old_heap_words s t hp.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(seq_done _ _ _ _ Run)as(u & Guard & Rest).
pose proof(mpt_fail_guard _ _ s u (proj1 M)Guard)as ->.
destruct(normal_decl _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(seq_done _ _ _ _ Tail)as(v & Check & Build).
pose proof(mpt_fail_guard _ _ start v (proj1 M)Check)as ->.
destruct(normal_bind _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:has_word start(strlit "result")child).
{ unfold start;exact(bind_other s (strlit "ck") ck (strlit "result") child ltac:(discriminate) Child). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment top_key(n2w 64));panLang.Load One(increment top_key(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment top_key(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment top_key(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(scalar_load_word _ _ _ P)as(nib & ->).
destruct(scalar_load_word _ _ _ Q)as(len & ->).
cbn [eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code (code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite (proj1 M),ext_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock start))in Call.
assert(Nib:has_word callee(strlit "nib")nib).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord nib)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:has_word callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(fresh_extension_witness_forest callee alloc hp fp sp nib len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & _ & _ & Keep) & Allocated).
set(entry:=set_var (strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
assert(T:has_word entry top_key top).
{ unfold entry,start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(finish_witness_fields_keep_forest entry y (strlit "ex") (heap_next hp(n2w 56)) hp
top lo hi ks more Ex T (or_intror eq_refl) Allocated Finish)as(End & _ & Bound).
split;[exact End|].
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite frame_slot_offset in Older by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a (or_introl OldAddr)).
Qed.
End Qzc30.

Module Qzc31.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc30 Qz99 Qzad Qzc2c Qzc1b Qzc2d Qzc1a Qzc19 Qz62 Qz65 Qz63 Qz4f Qzc1c Qz973 Qz930 Qz4a Qz18 Qz425 Qz1 Qz67 Qz4d.

Open Scope N_scope.

Theorem returning_witness_extension_state {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->
separated_record_arrays (memory s) top(ExtensionFrame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
w2n end_db<=w2n hp ->
evaluate(resume_extension,s)=(None,t) ->
let next:=heap_next hp(n2w 56) in
let ks:=extended_kind kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
exists parent,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w 0) /\
has_word t(strlit "result")hp /\
witness_chain(memory t)(w2n sp)scratchEnd parent rest /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent rest /\
separated_record_arrays(memory t)parent rest ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Run next ks more.
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(witness_extension_resume_keeps_forest s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept).
destruct(extension_resume_pops s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode
Ceiling Chain Run)as(parent & P & Result & Md & Ptr & Ord & Grow & Ch & _).
destruct Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(extension_resume_footprint s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved & Above).
assert(Same:parent=saved).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d & prev & _ & _ & _ & Link' & Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_ & prev & _ & Link' & _ & Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,extended_kind;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia. }
assert(NewNodes:witness_nodes_added_above(w2n hp)live more).
{ intros node [In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch parent rest (memory s)(w2n top+88)scratchEnd a
Tail Ceiling A);lia. }
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(preserve_active_witness_records s t hp next lo hi kinds live ks more parent rest Older);
[exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+ exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more parent rest Older Ranges
NewNodes OldKinds Scratch).
+ split;[exact Database|].
exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more
Prefix DbEnd NewNodes OldKinds).
Qed.
End Qzc31.

Module Qzc32.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz94 Qzbd1 Qz8c Qz50 Qz51 Qz1 Qz55 Qz3 Qz5 Qz1c.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition branch_payload_store off field:prog 64:=
Store(increment branch_node_key(n2w off))(RField field(Var Local branch_value_key)).
Definition branch_payload_occupancy:prog 64:=
match last_value_updates with If _ (Seq _ (Seq _ p)) _=>p|_=>Skip end.
Local Example branch_payload_program:
last_value_updates=If(Cmp Equal(RField 0(Var Local branch_value_key))(Const(n2w 0)))
(Seq(branch_payload_store 160 1)(Seq(branch_payload_store 168 2)branch_payload_occupancy))
Skip.
Proof. reflexivity. Qed.
Local Example branch_occupancy_read_only:read_only(fun _=>false)branch_payload_occupancy=true.
Proof. reflexivity. Qed.

Theorem last_branch_value_cells {F}(s t:state 64 F) br tag ptr len total:
code s=guest_table ->
bv_bindings s br ptr len (ValWord tag)(ValWord total) ->
evaluate(last_value_updates,s)=(None,t) ->
(forall a,a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory t a=memory s a) /\
((tag=n2w 0 /\memory t(br+n2w 160)%w=panSem.Word ptr /\
memory t(br+n2w 168)%w=panSem.Word len) \/
(tag<>n2w 0 /\memory t=memory s)).
Proof.
intros C (Node & Fields) Run.
assert(G:eval s(Cmp Equal(RField 0(Var Local branch_value_key))(Const(n2w 0)))=
Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Fields;reflexivity. }
rewrite branch_payload_program,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(bool_decide(tag=n2w 0))eqn:Kind;cbn[ValWord]in Run.
- apply bool_decide_spec in Kind.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
destruct(seq_done _ _ _ _ Run)as(u & WritePtr & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & WriteLen & Finish).
assert(Ptr:eval s(RField 1(Var Local branch_value_key))=Some(ValWord ptr))by(cbn[eval];now rewrite Fields).
destruct(stored_word s u _ _ _ _ (increment_eval s _ _ (n2w 160)Node) Ptr WritePtr)as(_ & Cell & KeepPtr).
destruct(store_keeps_bindings _ _ _ _ WritePtr)as(L & _).
assert(N:has_word u branch_node_key br)by(unfold has_word;now rewrite L).
assert(Sz:eval u(RField 2(Var Local branch_value_key))=Some(ValWord len))by(cbn[eval];now rewrite L,Fields).
destruct(stored_word u v _ _ _ _ (increment_eval u _ _ (n2w 168)N) Sz WriteLen)as(_ & Size & Other).
assert(Cv:code v=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ WriteLen)
(eq_trans(evaluate_code_invariant _ _ _ _ WritePtr)C)). }
pose proof(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad)
branch_payload_occupancy branch_occupancy_read_only v t None Cv Finish)as Frame.
pose proof(f_equal fst Frame:memory t=memory v)as Mem.
split.
+ intros a P L';rewrite Mem,Other,KeepPtr;assumption || reflexivity.
+ left;split;[exact Kind|split;[rewrite Mem,Other;[exact Cell|]|now rewrite Mem]].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
rewrite evaluate_eqn in Run;injection Run as <-.
split;[intros;reflexivity|].
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|reflexivity].
Qed.

Import extra.
Import Qz8b Qzc11 Qz69 Qz90 Qz63 Qz70 Qz40 Qz18 Qz4a.

Definition branch_value_scope:prog 64:=
match advance_branch with Seq _ (If _ _ (Dec _ _ _ p))=>p|_=>Skip end.
Definition branch_payload_finish:prog 64:=
match last_branch_tail with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.
Local Example branch_value_scope_shape:
branch_value_scope=DecCall branch_value_key(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr2")16)last_branch_tail.
Proof. reflexivity. Qed.
Local Example branch_value_tail_shape:
last_branch_tail=Dec occupancy_key One
(panLang.Load One(increment (strlit "top")(n2w 40)))
(Seq last_value_updates branch_payload_finish).
Proof. reflexivity. Qed.

Theorem decoded_witness_branch_value {F}(s t:state 64 F) hp fp sp arr br lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr2")arr ->bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
has_word s branch_node_key br ->w2n br+176<=w2n fp ->
trie_witness_span lo hi 160
(theWord(memory s(br+n2w 160)%w))(theWord(memory s(br+n2w 168)%w)) ->
evaluate(branch_value_scope,s)=(None,t) ->
exists (written last:state 64 F),
trie_witness_span lo hi 160
(theWord(memory written(br+n2w 160)%w))(theWord(memory written(br+n2w 168)%w)) /\
has_word written branch_node_key br /\code written=guest_table /\
evaluate(branch_payload_finish,written)=(None,last) /\memory t=memory last /\
(forall key word,key<>branch_value_key ->key<>occupancy_key ->
has_word last key word ->has_word t key word) /\
(forall key word,key<>branch_value_key ->key<>occupancy_key ->
has_word s key word ->has_word written key word) /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->
a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory written a=memory s a).
Proof.
intros Map Arena Ord Arr Rows Limit Node Before InitialSpan Run.
rewrite branch_value_scope_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & end_ & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr2") arr 16 17 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:Qz90.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & _ & _ & (_ & _ & Keep) & KeptAbove).
rewrite branch_value_tail_shape in Tail.
destruct(normal_decl _ _ _ _ _ _ Tail)as(occ & last & _ & R & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(to_write:=st)in * end.
destruct(seq_done _ _ _ _ R)as(written & Write & Finish).
assert(B:has_word to_write branch_node_key br)
by(unfold to_write,has_word,branch_node_key,branch_value_key,occupancy_key;
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Fields:bv_bindings to_write br ptr len (ValWord tag)(ValWord total)).
{ split;[exact B|unfold to_write,branch_value_key,occupancy_key;cbn[set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity]. }
assert(C:code to_write=guest_table)by exact(proj1 Mapped).
pose proof(value_prefix_sound _ guest_last_value_updates to_write written br ptr len
(ValWord tag)(ValWord total) ltac:(pose proof(w2n_lt fp);lia) Fields Write)as Preserved.
pose proof(proj1(value_bindings_preserved _ _ _ _ _ _ _ Preserved Fields))as Ws.
assert(Cw:code written=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Write)C).
destruct(last_branch_value_cells to_write written br tag ptr len total C Fields Write)
as(Frame & Choice).
exists written,last;split.
- destruct Choice as[(_ & P & N)|(_ & Mem)];[rewrite P,N;right;exact(conj Lo Hi)|].
rewrite Mem;change(trie_witness_span lo hi 160
(theWord(memory parsed(br+n2w 160)%w))(theWord(memory parsed(br+n2w 168)%w))).
rewrite !Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt fp);lia);lia).
exact InitialSpan.
- split;[exact Ws|split;[exact Cw|split;[exact Finish|split;[reflexivity|]]]].
split.
+ intros key w NotValue NotOcc W.
apply leave_word;[congruence|apply leave_word;[congruence|exact W]].
+ split.
* intros key w NotValue NotOcc W;unfold has_word.
destruct Preserved as[L _ _];rewrite L by exact NotOcc.
unfold to_write;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[congruence|].
destruct(decide _)as[E|_];[congruence|exact W].
* intros a [Below|Above] P' N';rewrite Frame by assumption;
[exact(Keep a Below)|exact(KeptAbove a Above)].
Qed.

Import Ast.
Import Qz651 Qz318 Qz17b Qz17a Qz81 Qze1 Qz1c5.
End Qzc32.

Module Qzc33.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzc32 Qz94 Qzc2f Qz92 Qzc2a Qzc1c Qz4a Qz3 Qzad Qz1 Qz1c Qz65 Qz63 Qz4f Qz18 Qz69 Qz973 Qz930 Qzbd1 Qz378.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma branch_fields_suffix:
exists guard,branch_payload_finish=
Seq(If guard (Call (Some(None,None))(strlit "mpt_fail")[Const(n2w 9)]) Skip)
(finish_node_fields branch_node_key).
Proof. eexists;reflexivity. Qed.

Theorem last_witness_branch_keeps_forest {F}(s t:state 64 F) hp fp sp arr branch top lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr2")arr ->bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
has_word s branch_node_key branch ->has_word s top_key top ->
live branch ->kinds branch=branch_block ->
witness_forest s hp lo hi kinds live ->
evaluate(branch_value_scope,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->has_word t top_key prev) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->
a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind (Layout & Graph & Values) Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_ & Low & High & _);change(w2n heap_limit)with scratchStart in Low;lia. }
assert(Span:trie_witness_span lo hi 160
(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(decoded_witness_branch_value s t hp fp sp arr branch lo hi M Arena Order
Arr Rows Hi Br ltac:(lia) Span Run)
as(written & last & Value & Node & Code & Finish & Mem & Leave & Locals & Keep).
assert(New:witness_forest written hp lo hi kinds live).
{ split;[exact Layout|].
refine(witness_branch_writes_value(memory s)(memory written)(w2n hp)kinds live
branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard & Suffix);rewrite Suffix in Finish.
destruct(seq_done _ _ _ _ Finish)as(u & Valid & End).
pose proof(mpt_fail_guard _ _ written u Code Valid)as ->.
assert(T:has_word written top_key top)by exact(Locals top_key top ltac:(discriminate) ltac:(discriminate) Top).
destruct(finish_witness_fields_keep_forest written last branch_node_key hp branch top lo hi
kinds live Node T Live New End)as(Forest & _ & Fields).
split;[unfold witness_forest;rewrite Mem;exact Forest|].
split.
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(finished_frame_footprint branch_node_key written last top branch prev (w2n sp)
Node T LinkW ltac:(lia) Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
Qed.
End Qzc33.

Module Qzc34.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzbd1 Qz378 Qzaff Qz973 Qz4a Qz425 Qz440 Qz931 Qz93 Qze7 Qz150 Qz50 Qz1c Qz930 Qz1.

Open Scope N_scope.

Local Lemma node_word_address (n:word 64) off kind limit:
w2n n+trie_block_bytes kind<=limit ->limit<=dimword 64 ->
off+8<=trie_block_bytes kind ->
w2n(n+n2w off)%w=w2n n+off.
Proof. intros;apply frame_slot_offset;lia. Qed.

Theorem write_witness_branch_child (before after:word_heap) limit kinds live
(branch child:word 64) index lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
live branch ->kinds branch=branch_block ->index<16 ->live_child live child ->
after(Qz425.slot_address branch index)=panSem.Word child ->
(forall a,a<>Qz425.slot_address branch index ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros (Fit & SeparatedRanges) Limit Graph Values Live Kind Index Child Put Keep.
assert(Width:forall n,live n ->forall off,off+8<=trie_block_bytes(kinds n) ->
w2n(n+n2w off)%w=w2n n+off).
{ intros n In off H;exact(node_word_address n off (kinds n)limit(Fit n In)Limit H). }
assert(At:w2n(Qz425.slot_address branch index)=w2n branch+32+index*8).
{ unfold Qz425.slot_address;rewrite Width;[lia|exact Live|rewrite Kind;cbn [trie_block_bytes];lia]. }
assert(Different:forall n,live n ->n<>branch ->forall off,off+8<=trie_block_bytes(kinds n) ->
(n+n2w off)%w<>Qz425.slot_address branch index).
{ intros n In Ne off H Eq;apply(f_equal w2n)in Eq;rewrite(Width n In off H),At in Eq.
destruct(SeparatedRanges n branch In Live Ne)as[Earlier|Later];[lia|rewrite Kind in Later;cbn [trie_block_bytes]in Later;lia]. }
split.
- intros n In;destruct(Graph n In)as(Tag & Edges);split.
+ rewrite Keep;[exact Tag|intro Eq;apply(f_equal w2n)in Eq;rewrite At in Eq].
destruct(decide(n=branch))as[->|Ne];[lia|].
destruct(SeparatedRanges n branch In Live Ne)as[E|E];[destruct(kinds n);cbn [trie_block_bytes]in E;lia|].
rewrite Kind in E;cbn [trie_block_bytes]in E;lia.
+ destruct(kinds n)eqn:K;cbn [stored_edges]in *;try exact I.
* rewrite Keep;[exact Edges|].
apply Different;[exact In|congruence|rewrite K;reflexivity].
* intros j J;unfold slot_at.
destruct(decide(Qz425.slot_address n j=Qz425.slot_address branch index))as[->|Ne].
-- rewrite Put;exact Child.
-- rewrite Keep;[exact(Edges j J)|exact Ne].
- apply(holds_local _ before after);[|exact Values].
intros a (n & off & In & Offset & Seat).
destruct(kinds n)eqn:K;cbn [trie_value_offset]in Offset;try discriminate Offset;
injection Offset as <-.
all:destruct Seat as[->| ->];apply Keep.
all:try solve[apply Different;[exact In|congruence|rewrite K;cbn [trie_block_bytes];lia]].
all:destruct(decide(n=branch))as[->|Ne].
all:try solve[apply Different;[exact In|exact Ne|rewrite K;cbn [trie_block_bytes];lia]].
all:try solve[congruence].
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Width,At in Eq;
[lia|exact Live|rewrite Kind;cbn [trie_block_bytes];lia].
Qed.

Definition witness_branch_child_store:prog 64:=Store child_address(loc "result").

Theorem evaluated_witness_branch_child {F}(s t:state 64 F) limit kinds live branch child index lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
live branch ->kinds branch=branch_block ->index<16 ->live_child live child ->
has_word s(strlit "br")branch ->has_word s(strlit "i")(n2w index) ->
has_word s(strlit "result")child ->
evaluate(witness_branch_child_store,s)=(None,t) ->
holds(trie_graph_assertion kinds live)(memory t) /\
holds(witness_value_slices lo hi kinds live)(memory t).
Proof.
intros Layout Limit Graph Values Live Kind Index Child Br I R Put.
destruct(stored_word s t child_address (loc "result") _ child
(child_address_eval s branch index Br I) R Put)as(_ & Cell & Frame).
exact(write_witness_branch_child (memory s)(memory t)limit kinds live branch child index lo hi
Layout Limit Graph Values Live Kind Index Child Cell Frame).
Qed.
End Qzc34.

Module Qzc35.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzc33 Qz8b Qz93 Qz95 Qz94 Qz65 Qz63 Qz4f Qz62 Qzc32 Qzc34 Qzc1c Qzc10 Qz378 Qz973 Qz930 Qzbd1 Qz18 Qz69 Qz51 Qz50 Qz4a Qz8c Qzd4 Qz64 Qz1c Qz1 Qz150 Qz40 Qz425 Qz5c Qzc1b Qzc19.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma advancing_branch_occupancy {F}(s t:state 64 F) top guard:
has_word s top_key top ->
evaluate(If guard (Store(increment top_key(n2w 40))
(Op Add[panLang.Load One(increment top_key(n2w 40));Const(n2w 1)])) Skip,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\
(forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(stored_value _ _ _ _ Run)as(value & Value).
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 40)Top) Value Run)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
Qed.

Definition witness_branch_value_offset off:Prop:=
off=8 \/off=16 \/off=160 \/off=168.

Theorem witness_advance_branch_keeps_forest {F}(s t:state 64 F)
(hp fp sp branch top arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s branch_node_key branch ->
has_word s(strlit "i")(n2w slot) ->slot<16 ->
memory s(top+n2w 24)%w=panSem.Word arr ->
bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
live branch ->kinds branch=branch_block ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(advance_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(seq_done _ _ _ _ Run)as(u & Inc & Test).
destruct(assignment_state _ _ _ _ Inc)as(index & Step & ->).
pose proof(increment_eval s _ _ (n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as <-.
set(start:=set_var (strlit "i")(ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test.
assert(I:has_word start(strlit "i")(n2w(slot+1)))by apply bind_same.
assert(T:has_word start top_key top)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))top_key top ltac:(discriminate) Top)).
assert(B:has_word start branch_node_key branch)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))branch_node_key branch ltac:(discriminate)Br)).
rewrite I in Test;cbn [ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(seq_done _ _ _ _ Test)as(v & PutSlot & Finish).
pose proof(increment_eval start _ _ (n2w 32)T)as Addr;unfold increment,top_key in Addr.
destruct(stored_word start v _ (Var Local(strlit "i")) _ _ Addr I PutSlot)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ PutSlot)as(L & _).
destruct(seq_done _ _ _ _ Finish)as(z & StepSlot & StepMode).
destruct(assignment_state _ _ _ _ StepSlot)as(new_slot & _ & ->).
destruct(assignment_state _ _ _ _ StepMode)as(new_mode & _ & ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite frame_slot_offset in Fit by lia.
destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct Forest as(Layout & Graph & Values).
split.
+ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Old)).
+ split.
* intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold has_word,top_key in *;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
* intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(last_slot,start)=(None,t))in Test.
destruct(normal_decl _ _ _ _ _ _ Test)as(src & v & Read & Rest & ->).
rewrite(frame_load_value start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var (strlit "arr2")(ValWord arr)start)in Rest.
assert(A:has_word entry(strlit "arr2")arr)by apply bind_same.
assert(T':has_word entry top_key top)
by(exact(bind_other start (strlit "arr2")(ValWord arr)top_key top ltac:(discriminate)T)).
assert(B':has_word entry branch_node_key branch)
by(exact(bind_other start (strlit "arr2")(ValWord arr)branch_node_key branch ltac:(discriminate)B)).
destruct(last_witness_branch_keeps_forest entry v hp fp sp arr branch top lo hi kinds live
M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End & Parent & Keep).
split;[exact End|].
split.
+ intros prev Link;change(has_word (leave_local start v(strlit "arr2"))top_key prev).
apply leave_word;[discriminate|exact(Parent prev Above Link)].
+ intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|
apply Off;now right;right;left|apply Off;now right;right;right].
Qed.

Theorem witness_branch_resume_keeps_forest {F}(s t:state 64 F)
(hp fp sp branch top child arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->
memory s(top+n2w 16)%w=panSem.Word branch ->
frame_fields(memory s)top(BranchFrame slot) ->
record_descriptor_array s top arr 17 lo hi ->
w2n arr+272<=w2n hp ->
witness_range_separated(w2n arr)(w2n arr+272)kinds live ->
hi<dimword 64 ->live branch ->kinds branch=branch_block ->live_child live child ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->
a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->
memory t a=memory s a).
Proof.
intros M Arena Order Top Child Br (Index & Tag & Cursor) (Arr & Rows)
Extent SeparatedRanges Hi Live Kind Valid Low Upper (Layout & Graph & Values) Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct(normal_decl _ _ _ _ _ _ Run)as(b & u & BRead & Body & ->).
rewrite(frame_load_value s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var (strlit "br")(ValWord branch)s)in Body.
assert(T:has_word outer top_key top)
by(exact(bind_other s (strlit "br")(ValWord branch)top_key top ltac:(discriminate)Top)).
destruct(normal_decl _ _ _ _ _ _ Body)as(i & v & Read & Updates & ->).
rewrite(frame_load_value outer top 32 (n2w slot) i T Cursor Read)in Updates.
set(entry:=set_var (strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:has_word entry top_key top /\has_word entry(strlit "i")(n2w slot) /\
has_word entry branch_node_key branch /\has_word entry(strlit "result")child).
{ unfold entry,outer,has_word,top_key,branch_node_key;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as(Te & I & B & Ch).
destruct(seq_done _ _ _ _ Updates)as(linked & PutChild & Rest).
destruct(seq_done _ _ _ _ Rest)as(ready & Occ & Advance).
destruct(evaluated_witness_branch_child entry linked (w2n hp)kinds live branch child slot lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)
as(Linked & VLinked).
destruct(stored_word entry linked child_address(Var Local(strlit "result")) _ child
(child_address_eval entry branch slot B I)Ch PutChild)as(_ & _ & KeepChild).
destruct(store_keeps_bindings _ _ _ _ PutChild)as(L & G).
assert(Tl:has_word linked top_key top)by(unfold has_word;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr & Gr & KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Forest:witness_forest ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Linked KeepHeap)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
assert(Saved:memory ready(top+n2w 24)%w=panSem.Word arr).
{ rewrite KeepOcc,KeepChild.
- exact Arr.
- change((top+n2w 24)%w<>slot_address branch slot).
intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
assert(KeepRow:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+272 ->memory ready a=memory s a).
{ intros a From To;rewrite KeepHeap by lia.
apply KeepChild.
change(a<>(branch+n2w(32+slot*8))%w).
exact(witness_node_word_avoids_range (w2n arr)(w2n arr+272)(w2n hp)kinds live
branch a (32+slot*8) Layout ltac:(pose proof(w2n_lt hp);lia)Live
ltac:(rewrite Kind;cbn [trie_block_bytes];lia)SeparatedRanges From To). }
assert(ReadyRows:bounded_descriptors ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr & len & Data & Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in *;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)
by(exact(mapped_preserved _ _ _ _ Occ(mapped_preserved _ _ _ _ PutChild M))).
assert(Ptrs:arena_pointers ready hp fp sp)by(unfold arena_pointers;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,has_word entry k w ->has_word ready k w).
{ intros k w W;unfold has_word;rewrite Lr,L;exact W. }
destruct(witness_advance_branch_keeps_forest ready v hp fp sp branch top arr slot lo hi kinds live
Map Ptrs Order (Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind
Low Upper Forest Advance)as(End & Parent & Last).
split;[exact End|].
split.
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;lia. }
apply leave_word;[discriminate|apply leave_word;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
Qed.
End Qzc35.

Module Qzc36.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc35 Qz97 Qz93 Qzc2c Qzc1b Qzc2d Qzc1a Qzc19 Qz62 Qz65 Qz63 Qz4f Qzc1c Qz973 Qz930 Qz4a Qz18 Qz425 Qz1.

Open Scope N_scope.

Theorem returning_witness_branch_state {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays (memory s) top(BranchFrame slot::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
evaluate(resume_branch,s)=(None,t) ->
exists parent frames mode,
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
arena_pointers t hp fp sp /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t hp lo hi kinds live /\
active_witness_records t hp lo hi kinds live parent frames /\
separated_record_arrays (memory t) parent frames kinds live /\
protected_witness_database t db arr n lo hi end_db /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child live node) \/
(mode=2 /\exists j,frames=BranchFrame j::rest /\has_word t(strlit "slot")(n2w j))).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Run.
pose proof Record as (ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as (Ds & _).
pose proof Sep as (ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
assert(Width:w2n branch+176<=w2n hp).
{ pose proof(proj1(proj1 Forest)branch Branch)as Size;rewrite Kind in Size;exact Size. }
destruct(witness_branch_resume_keeps_forest s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)
Branch Kind Live Low ltac:(lia) Forest Run)as(New & Parent & Keep).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,witness_branch_value_offset off ->off+8<=trie_block_bytes(kinds branch)).
{ intros off H;unfold witness_branch_value_offset in H;rewrite Kind;cbn [trie_block_bytes].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index & _);rewrite Kind;cbn [trie_block_bytes];lia.
- destruct(classical_dec(exists off,witness_branch_value_offset off /\a=(branch+n2w off)%w))
as[(off & Off & Equal)|Outside].
+ exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+ exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
* intros off Off Eq;apply Outside;exists off;auto.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(active_record_observations_in_scratch top (BranchFrame slot::rest)
(memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above & _).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite frame_slot_offset in Above by
(pose proof(OffsetRoom off Off);rewrite Kind in *;cbn [trie_block_bytes]in *;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn [trie_block_bytes]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I & _);lia.
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 32 Chain Ceiling A (or_introl eq_refl)).
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 40 Chain Ceiling A (or_intror(or_introl eq_refl))). }
destruct(active_records_avoid_witness_writes s t hp lo hi kinds live top (BranchFrame slot::rest)
Record Sep (proj1 Forest)Writes Scratch)as(After & Separated).
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Space & Eq).
exact(False_rect _(witness_node_word_avoids_range 0 (w2n end_db)(w2n hp)kinds live
node a off (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(resume_branch_decreases s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent & frames & mode & P & Md & End & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot <? 15 then top else saved)).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small & Slot & -> & ->)|(Last & Result & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(advance_owned_branch_record _ _ _ _ _ _ _ _ slot (slot+1) After)|].
split;[exact Separated|split;[exact Database|right;split;[reflexivity|exists(slot+1);auto]]].
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_ & older & _ & _ & _ & Stored & Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_ & older & _ & Stored & _ & TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|left;split;[reflexivity|]]]].
exists branch;split;[exact Result|now right].
Qed.
End Qzc36.

Module Qzc37.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzc2e Qzc31 Qzc36 Qz98 Qz62 Qz65 Qz63 Qz4f Qz60 Qzc1c Qzc2c Qzc1b Qzc2d Qzc1a Qz973 Qz930 Qzc29 Qz40 Qz1 Qz42 Qz18 Qz67 Qz4d.

Open Scope N_scope.

Theorem resume_witness_iteration {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
has_word s(strlit "db")db ->has_word s go_key(n2w 1) ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next parent frames mode ks more,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
has_word t(strlit "db")db /\has_word t go_key(n2w 1) /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent frames /\
separated_record_arrays (memory t) parent frames ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child more node) \/
(mode=2 /\exists f tail,frames=f::tail /\has_word t(strlit "slot")(n2w(witness_frame_item f)))).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Run.
destruct(witness_resume_hash_entry s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)
as(entry & last & Arm & Exit & Map & Ptrs & Ch & Trees & Records' & Sep & Owned' & Locals).
assert(Final:forall name w,name<>strlit "hash" ->has_word last name w ->has_word t name w).
{ intros name w Ne W;rewrite Exit;apply leave_word;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,
active_witness_records last heap lo hi ks more parent frames ->
active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(preserve_active_witness_records last t heap heap lo hi ks more ks more parent frames Recorded);
[reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:protected_witness_database last db arr n lo hi end_db ->
protected_witness_database t db arr n lo hi end_db).
{ intros H;apply(protected_witness_database_keeps last t db arr n lo hi end_db H);
[rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
assert(Db':has_word t(strlit "db")db).
{ unfold has_word;rewrite(Qz42.framed_sound (strlit "db") resume_nonempty eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':has_word t go_key(n2w 1)).
{ unfold has_word;rewrite(Qz42.framed_sound go_key resume_nonempty eq_refl s t None Run Logic.I).
exact Go. }
assert(T:has_word entry top_key top)by exact(Locals top_key top ltac:(discriminate)Top).
assert(Md:has_word entry empty_mode(n2w 0))by exact(Locals empty_mode (n2w 0) ltac:(discriminate)Mode).
assert(R:has_word entry(strlit "result")child)by exact(Locals (strlit "result") child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(returning_witness_extension_state entry last hp fp sp top child db arr end_db n lo hi
rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End Arm)
as(parent & Rise & A & O & P & Mode' & Result & C & New & Active & S & Database & Disjoint).
exists(heap_next hp(n2w 56)),parent,rest,0,(extended_kind kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]].
- destruct(returning_witness_branch_state entry last hp fp sp top child db arr end_db n lo hi
slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End Arm)
as(parent & frames & mode & P & Mode' & A & C & New & Active & S & Database & Cases).
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> & node & Node & In)|(-> & j & Frames & Slot)].
+ left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]].
+ right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|]].
apply Final;[discriminate|exact Slot].
Qed.
End Qzc37.

Module Qzc38.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzc23 Qzc29 Qzc37 Qzc1c Qzc2c Qzc1b Qzc2d Qzbe4 Qzc1a Qzb2 Qzf0 Qz61 Qz62 Qz65 Qz60 Qz63 Qz4f Qz66 Qz8a Qza7 Qz159 Qz973 Qz930 Qz1 Qz42 Qz150 Qz18 Qz344 Qz64 Qz1c.

Open Scope N_scope.
Local Opaque evaluate.

Definition witness_assembly_payload {F}(s:state 64 F) lo hi live frames mode:Prop:=
(mode=0 /\exists child,has_word s(strlit "result")child /\live_child live child) \/
(mode=1 /\exists p n,has_word s(strlit "cur_p")p /\has_word s(strlit "cur_n")n /\
lo<=w2n p /\w2n p+w2n n<=hi) \/
(mode=2 /\exists frame rest,frames=frame::rest /\
has_word s(strlit "slot")(n2w(witness_frame_item frame))).

Record witness_assembly {F}(s:state 64 F) db arr end_db n lo hi fp hp sp top frames mode kinds live:Prop:={
assembly_mapped:mapped s;
assembly_pointers:arena_pointers s hp fp sp;
assembly_order:ordered_arenas hp fp sp;
assembly_top:has_word s top_key top;
assembly_mode:has_word s empty_mode(n2w mode);
assembly_go:has_word s go_key(n2w 1);
assembly_db_word:has_word s(strlit "db")db;
assembly_chain:witness_chain(memory s)(w2n sp)scratchEnd top frames;
assembly_forest:witness_forest s hp lo hi kinds live;
assembly_records:active_witness_records s hp lo hi kinds live top frames;
assembly_ranges:separated_record_arrays (memory s) top frames kinds live;
assembly_db:protected_witness_database s db arr n lo hi end_db;
assembly_db_range:witness_range_separated 0 (w2n end_db)kinds live;
assembly_end:w2n end_db<=w2n hp;
assembly_cap:hi<=w2n hp;
assembly_payload:witness_assembly_payload s lo hi live frames mode
}.

Definition witness_building {F}(s:state 64 F) db arr end_db n lo hi fp:Prop:=
exists hp sp top frames mode kinds live,
witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live.

Definition witness_built {F}(s:state 64 F) (end_db fp:word 64) lo hi:Prop:=
exists hp sp kinds live root,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
witness_forest s hp lo hi kinds live /\
witness_range_separated 0 (w2n end_db)kinds live /\
has_word s go_key(n2w 0) /\has_word s(strlit "result")root /\live_child live root.

Local Lemma witness_database_rows_fit {F}(s:state 64 F) db arr n lo hi end_db:
protected_witness_database s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Fit & _);exact Fit. Qed.

Theorem witness_assembly_step {F}(s t:state 64 F) db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
evaluate(snd witness_loop,s)=(None,t) ->
witness_building t db arr end_db n lo hi fp \/witness_built t end_db fp lo hi.
Proof.
intros(hp & sp & top & frames & mode & kinds & live &
[M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload])Run.
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)
by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:owned_witness_database s db arr n lo hi).
{ apply(protected_witness_database_owned _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:old_heap_words s t hp ->protected_witness_database t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> & child & Result & Live)|[(-> & p & length & P & N & Lo & Hi)|(-> & frame & rest & -> & Slot)]].
- destruct frames as[|frame rest].
+ change(top=n2w 0)in Chain;subst top.
rewrite(empty_witness_body s Mode Top)in Run.
destruct(assignment_state _ _ _ _ Run)as(value & [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply bind_same|]]]]].
split;[exact(bind_other _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|exact Live].
+ destruct(resume_witness_iteration s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Run)
as(next & parent & frames & mode & ks & more & Rise & P & O & T & Md & D & G & Ch & Trees &
Rs & S & Database & Sep & Choice).
left;exists next,sp,parent,frames,mode,ks,more.
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:witness_configuration s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(decode_iteration_keeps_graph s t hp fp sp db arr top p length n lo hi frames kinds live
Config Owned DbFit Records Ranges Forest DbWord P N Lo Hi Cap Run)
as(next & scratch & parent & frames' & mode & ks & more & Rise &
(_ & Ptr & Ord' & T & Md & Ch & _ & _) & _ & Rs & S & Trees & Added & Old & Same & Locals & Choice).
left;exists next,scratch,parent,frames',mode,ks,more.
constructor;try assumption;try lia.
+ exact(Locals go_key (n2w 1) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Go).
+ exact(Locals (strlit "db") db ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) DbWord).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct Choice as[Child|(-> & f & Frames & Shape & Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(resolve_iteration_keeps_graph s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)
as(next & ks & more & descends & Rise & P & O & T & Md & Ch & Rs & S & _ & Trees &
NewPayload & Added & Old & Same & DbWord' & Go').
left;exists next,sp,top,(frame::rest),(resolve_mode descends),ks,more.
constructor;try assumption;try lia.
+ exact(Go' _ Go).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct descends.
* right;left;exact(conj eq_refl NewPayload).
* left;exact(conj eq_refl NewPayload).
Qed.

Local Lemma witness_assembly_after_tick {F}(s:state 64 F)db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
witness_building (dec_clock s) db arr end_db n lo hi fp.
Proof.
intros(hp & sp & top & frames & mode & kinds & live & Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(preserve_active_witness_records s (dec_clock s) hp hp lo hi kinds live kinds live
top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.

Theorem returning_witness_loop_builds_forest {F}(s t:state 64 F)db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
evaluate(witness_scan,s)=(None,t) ->
witness_built t end_db fp lo hi.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build Run.
pose proof Build as (_ & _ & _ & _ & _ & _ & _ & [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _]).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
assert(Guard:eval s(fst witness_loop)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn [eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn [ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd witness_loop,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(witness_ordinary _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(witness_assembly_step (dec_clock s)u db arr end_db n lo hi fp
(witness_assembly_after_tick _ _ _ _ _ _ _ _ Build)Body)as[Next|Finished].
+ pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn [dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next Run).
+ destruct Finished as(hp & sp & ks & more & root & Arena & Ord & Forest & Sep & Stop & R & Live).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(stopped_witness u Stop)in Run;injection Run as <-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R Live)))))).
Qed.
End Qzc38.

Module Qzc39.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc38 Qz61 Qzf0 Qzb2 Qz60 Qzc1c Qz63 Qz4f Qz62 Qz65 Qzc2d Qzbe4 Qzc1b Qzc1a Qz973 Qz930 Qz3 Qz1 Qz159 Qz18 Qz19 Qz1c Qz40 Qz75 Qza7 Qz4d.

Open Scope N_scope.
Local Opaque evaluate.

Definition returns_witness_forest {F}(s:state 64 F) program (initial fp:word 64) lo hi:Prop:=
forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->
exists hp sp kinds live root,
ret=ValWord root /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\
witness_forest t hp lo hi kinds live /\witness_range_separated 0 (w2n initial)kinds live /\live_child live root.

Local Lemma witness_forest_declarations {F} p (s:state 64 F) initial fp lo hi:
after_declarations s p (fun u=>returns_witness_forest u (drop_declarations p) initial fp lo hi) ->
returns_witness_forest s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn [after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg & u & V & Eval & ->).
exact(IH p _ (H _ V) ret u Eval).
Qed.

Theorem returning_witness_body_graph {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest s (function_body guestFn__decode_witness_node_body) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply witness_forest_declarations.
change(drop_declarations(function_body guestFn__decode_witness_node_body))with
(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold returns_witness_forest.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp PV curn NV mode [= <-] slot [= <-] go [= <-].
cbn [eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as <-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as <-.
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st) end.
assert(T:has_word entry top_key(n2w 0)).
{ unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:has_word entry empty_mode(n2w 1)).
{ unfold entry,has_word,empty_mode;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:witness_building entry db arr hp n lo hi fp).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
constructor.
- exact M.
- exact Arena.
- exact Order.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+ split;[intros node []|intros a b []].
+ split;[intros node []|intros node off []].
- exact Logic.I.
- exact Logic.I.
- apply(protected_witness_database_keeps s entry db arr n lo hi hp
(protect_existing_witness_database s db arr n lo hi hp Db (proj1 Arena)Extent));reflexivity.
- intros node [].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:witness_ranked entry(decoder_rank(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:ordered_at_frame entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad & _);discriminate Bad.
- destruct(returning_witness_loop_builds_forest entry u db arr hp n lo hi fp Build Loop)
as(next & scratch & kinds & live & root & Pointers & ArenaOrder & Forest & Sep & _ & Result & Live).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep Live))))).
Qed.
End Qzc39.

Module Qzc3a.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc39 Qzf5 Qz359 Qz63 Qz4f Qzc2d Qzbe4 Qzbe5 Qzbd3 Qzc1b Qz159 Qzf0 Qzc1c Qz4d Qz1c Qz1 Qz3 Qz5 Qz18 Qz150 Qz4a Qz40 Qz8f Qz8c Qz356 Qz930 Qz67.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail (s t:state 64 F) out:
evaluate(Seq (panLang.Call (Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key cleanup cleanup_args)))) f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn [evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(releasing_handler _ _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(releasing_handler _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply releasing_handler_exit;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F) hp db arr n lo hi:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owned_witness_database s db arr n lo hi ->owned_witness_database t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(owned_witness_database_keeps s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(descriptor_rows_stay s t arr hp n lo hi Fits
(proj2(owned_witness_database_lookup s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.

Theorem mpt_cleanup_returns_witness_forest {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest s (function_body guestFn__decode_witness_node_mpt) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap ret t Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & Tail & ->).
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(args & pc & ls & shape & value & mid & Args & Look & Call & Finish).
cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node_body")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:owned_witness_database callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi (proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:has_word callee(strlit "db")db /\has_word callee(strlit "p")input /\has_word callee(strlit "n")size).
{ unfold callee,has_word;cbn [set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(returning_witness_body_graph callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(Ret:has_word returning(strlit "nd")root)
by(unfold returning,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_cached_local returning z (strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep In))))).
Qed.

Theorem returning_witness_node_graph {F}(s t:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->
exists next kinds live root,
ret=ValWord root /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
witness_forest t next lo hi kinds live /\witness_range_separated 0 (w2n hp)kinds live /\live_child live root.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & mark & z & u & [= <-] & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
destruct(mark_result pc ls rt s z sp mark Look (proj2(proj2 Arena))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & exit & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(vs & block & bindings & shape & item & parsed & Args & Lookup & Parse & After).
assert(A:extra.OPT_MMAP(eval start)
[Var Local(strlit "db");Var Local(strlit "p");Var Local(strlit "n");Var Local(strlit "mark")]=
Some[ValWord db;ValWord input;ValWord size;ValWord sp]).
{ unfold start;cbn [extra.OPT_MMAP eval set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,DB,P,N;reflexivity. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node_mpt")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],
(function_body guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=guest_table)by exact(proj1 M).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Parse with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:owned_witness_database callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi (proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:has_word callee(strlit "db")db /\has_word callee(strlit "p")input /\has_word callee(strlit "n")size).
{ unfold callee,has_word;cbn [set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(mpt_cleanup_returns_witness_forest callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In).
assert(NoReturn:forall (a b:state 64 F) w,
evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<>
(Some(panSem.Return w),b)).
{ intros a b w H.
destruct(ordinary_call_exit _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _).
discriminate Bad. }
destruct(seq_return_after _ _ _ _ _ NoReturn After)as(released & Rel & Finish).
destruct(ordinary_call_exit _ _ _ _ _ Rel Logic.I)
as(args' & pc' & ls' & rt' & value & done0 & Args' & Look' & Ran & _ & ->).
set(before:=set_var (strlit "nd")(ValWord root)(set_locals(locals start)parsed))in *.
assert(Mark:has_word before(strlit "mark")sp).
{ unfold before,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn [extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as <-.
unfold before in Look';cbn [set_var set_locals code]in Look'.
rewrite(proj1(mapped_preserved _ _ _ _ Parse M))in Look'.
destruct(release_result _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(R:has_word returning(strlit "nd")root).
{ unfold returning,before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(returned_cached_local returning exit (strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(arena_pointers done0 next fp sp).
destruct Ptrs as(Hp & Fp & _);unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base & Limit & _ & _ & _ & Al & _).
destruct Order as(_ & _ & Floor & Between & High' & _ & Fp & Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|exact(conj Sep In)].
change(witness_forest done0 next lo hi kinds live);unfold witness_forest in *.
rewrite Mem;exact Forest.
Qed.
End Qzc3a.

Module Qzc3b.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc21 Qzc1c Qzc2a Qz359 Qz65 Qz63 Qz4f Qz4a Qz51 Qz50 Qz159 Qz4d Qz67 Qz1 Qz3 Qz5 Qz1c Qz40 Qz150 Qz1c6 Qz679 Qz81 Qz54 Qzfd Qz16a Qz9d Qz973 Qz930 Qzbd1 Qz378 Qz3ab Qzc10.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition root_hash_copy:prog 64:=
Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].

Local Definition root_hash_bind:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq root_hash_copy
(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).

Local Definition root_hash_guard:exp 64:=
Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).

Local Lemma witness_suffix_shape:
witness_hash_suffix=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.

Local Lemma witness_hash_copy_frame {F}(s t:state 64 F) dst src:
code s=guest_table ->has_word s(strlit "h")dst ->has_word s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 32.
Proof.
intros C D H Space Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & rv & z & (args & A & L & _) & Call & Frame & Locals).
cbn [extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Destination:has_word callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(copied_range callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(state_frame t)=globals(state_frame callee));rewrite Frame.
exact(memcpy_globals callee z _ C Call).
- intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.

Theorem returning_root_hash_suffix {F}(s t:state 64 F) (hp node hash:word 64) lo hi kinds live ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nd")node ->has_word s(strlit "root_hash")hash ->
live_child live node ->witness_forest s hp lo hi kinds live ->
evaluate(witness_hash_suffix,s)=(Some(panSem.Return ret),t) ->
ret=ValWord node /\witness_forest t hp lo hi kinds live /\allocated_through(w2n hp)(globals t).
Proof.
intros C Hp Limit Nd Hash Live Forest Run.
rewrite witness_suffix_shape in Run.
destruct(returning_sequence (If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))) s t ret eq_refl Run)as(u & Cache & Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn [eval];rewrite Nd;cbn [ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite take_false in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as <-.
destruct(returned_cached_local s t (strlit "nd")node ret Nd Return)as(-> & ->).
split;[reflexivity|split;[exact Forest|exists hp;exact(conj Hp(conj(N.le_refl _)Limit))]].
- rewrite take_true in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(normal_bind _ _ _ _ _ _ _ Cache)as(args & b & ls & rt & v & z & finish & A & L & Alloc & Tail & ->).
injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Bytes:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(heap_alloc_return callee z (n2w 32)v C Bytes Alloc)as(allocated & Old & Room & Top & -> & Mem & Global).
change(heap_ptr_at s allocated)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(heap_next hp(n2w 32)))as WordLimit.
set(entry:=set_var (strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:has_word entry(strlit "h")hp)by apply bind_same.
assert(Hs:has_word entry(strlit "root_hash")hash)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:has_word entry(strlit "nd")node)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(seq_done _ _ _ _ Tail)as(copied & Copy & Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc & CopyG & Keep).
assert(Nc:has_word copied(strlit "nd")node)by(unfold has_word;rewrite Loc;exact Node).
assert(Who:has_word copied(strlit "h")hp)by(unfold has_word;rewrite Loc;exact H).
destruct(stored_word copied finish _ (Var Local(strlit "h")) _ hp
(increment_eval copied _ _ (n2w 24)Nc) Who Put)as(_ & _ & Write).
destruct(store_keeps_bindings _ _ _ _ Put)as(Same & StoreG).
assert(Ret:has_word(leave_local s finish(strlit "h"))(strlit "nd")node).
{ apply leave_word;[discriminate|unfold has_word;rewrite Same;exact Nc]. }
destruct(returned_cached_local _ t (strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout & Graph & Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
split;[reflexivity|split].
+ split;[exact Layout|].
exact(witness_metadata_preserves_graph (memory copied)(memory finish)(w2n hp)kinds live node 24 lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)In
ltac:(destruct(kinds node);cbn[trie_block_bytes];lia)(or_intror(or_intror eq_refl))
(preserve_older_witness_graph _ _ hp _ _ Layout Graph OldHeap)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values OldHeap)Write).
+ exists(heap_next hp(n2w 32));split;[|lia].
change(heap_ptr_at finish(heap_next hp(n2w 32))).
unfold heap_ptr_at;rewrite StoreG,CopyG.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32)))).
rewrite Global,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzc3b.

Module Qzc3c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzc21 Qzc3a Qzc3b Qz63 Qz4f Qzbd3 Qzbe4 Qzc25 Qz90 Qzc1c Qz973 Qz930 Qzbd1 Qz378 Qzc1b Qz18 Qz3 Qz1 Qz3ab Qz888 Qz159.

Open Scope N_scope.

Theorem decoded_witness_root_returns_forest {F}(s t:state 64 F)
(hp fp sp db hash arr:word 64)n lo hi ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->
has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists bound kinds live root,ret=ValWord root /\allocated_through(w2n bound)(globals t) /\
witness_forest t bound lo hi kinds live /\witness_range_separated 0 (w2n hp)kinds live /\live_child live root.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(public_decoder_heap_floor s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node []|now left]].
split;[split;[intros node []|intros a b []]|split;[intros node []|intros node off []]].
- destruct(returned_witness_root_input s t db hash arr n lo hi ret
(proj1 M)D Hash(owned_witness_database_lookup s db arr n lo hi Db)Run Nonzero)
as(en & decoded & p & length & child & post & closed & _ & DbWord & P & N & Low & High & Decode &
Frame & Nd & H & C & Mem & G & Tail & Memory & GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:owned_witness_database en db arr n lo hi).
{ exact(rlp_frame_keeps_registered_database s en hp fp sp db arr n lo hi
(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map & Ord & Pointers & _ & _).
destruct(returning_witness_node_graph en decoded hp fp sp db arr p length n lo hi child
Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)
as(next & kinds & live & root & -> & Ptrs & O & Forest & Sep & In).
assert(Heap:heap_ptr_at post next)by(unfold heap_ptr_at;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:witness_forest post next lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct(returning_root_hash_suffix post closed next root hash lo hi kinds live ret
C Heap (proj1(proj2 O))Nd H In AtPost Tail)as(-> & End & Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|exact(conj Sep In)].
unfold witness_forest;rewrite Memory;exact End.
Qed.
End Qzc3c.

Module Qzc3d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc1c Qz930 Qzc1b Qzc1d Qz3ab Qz159 Qz4a.

Open Scope N_scope.

Definition published_witness_forest {F}(s:state 64 F)(ws:word 64)lo hi:Prop:=
exists bound kinds live child,
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
memory s(ws+n2w 24)%w=panSem.Word child /\
allocated_through(N.max(w2n ws+40)(w2n bound))(globals s) /\
witness_forest s bound lo hi kinds live /\
witness_range_separated 0 (w2n ws+40)kinds live /\
live_child live child.

Lemma published_witness_forest_frame {F}(s t:state 64 F)(ws hp:word 64)lo hi:
published_witness_forest s ws lo hi ->heap_ptr_at s hp ->
allocated_through(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
published_witness_forest t ws lo hi.
Proof.
intros (bound & kinds & live & child & Ws & Root & Alloc & Forest & Sep & In)
Heap (stop & Stop & NoShrink & Ceiling) Key Keep.
destruct Alloc as(base & Base & Space & _).
unfold heap_ptr_at in Heap;rewrite Heap in Base;injection Base as <-.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Root| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exists stop;split;[exact Stop|lia]|split;[|exact(conj Sep In)]].
apply(preserve_witness_forest_in_region s t bound (w2n ws+40) lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.
End Qzc3d.

Module Qzc3e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc3d Qz3ab Qz159.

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
End Qzc3e.

Module Qzc3f.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc3e Qzc3d Qzc1d Qzc1c Qz930 Qzc1b Qz3ab Qz159 Qz4a.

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
End Qzc3f.

Module Qzc40.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz884 Qzc0d Qz5ba Qz3ab Qz41a Qz7ab Qzef Qz1 Qz1c6 Qz51 Qz6a3 Qz8d4 Qz17c Qz18 Qz5 Qz3 Qz159 Qz81.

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
End Qzc40.

Module Qzc41.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzc1f Qz889 Qzc3c Qzc1e Qz884 Qz887 Qz888 Qz3ab Qzbe4 Qz63 Qz4f Qz159 Qz3 Qz1 Qz18 Qz973 Qz930 Qzc1c Qzc1b Qz17c Qzc3f Qzc40 Qz4a.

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
End Qzc41.

Module Qzc42.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc1f Qzbe4 Qzbd3 Qz88f Qz2ac Qz159 Qz4f Qz18 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz51 Qz64 Qz67 Qz55 Qz1c5 Qz81 Qz8f Qz7 Qzc21 Qz1c4 Qz171 Qz890 Qze3 Qzc41 Qz3ab Qz63 Qz930 Qzc1c Qz973 Qzc1b Qzc3f.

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
End Qzc42.

Module Qzc43.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qzbe4 Qzbe5 Qz3ab Qz159.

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
End Qzc43.

Module Qzc44.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz889 Qz88e Qzbe4 Qzc43 Qz63 Qz4f Qz3ab Qz159 Qz18 Qz5 Qz3 Qz8f Qz173 Qz7 Qz88f.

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
End Qzc44.

Module Qzc45.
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
Import Qzbfa Qzbe4 Qzbfb Qzc42 Qzc44 Qzc43 Qz883 Qzbf7 Qzbf4 Qz876 Qz88f Qz881 Qz882 Qz87a Qzbd3 Qz3ab Qz159 Qz63 Qz4f Qz18 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qzd4 Qz1c5 Qz64 Qz171 Qz81 Qz7 Qzc1c Qz930 Qzc1b Qzc3f.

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
End Qzc45.

Module Qzc46.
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
Theorem initialized_setup_descriptors_with_registry input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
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
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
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
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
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

Import Qzb5b.
Definition initialized_descriptor_geometry {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\raw_descriptor_values s arr hp n.

Theorem initialized_setup_descriptors input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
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
End Qzc46.

Module Qzc47.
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
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c Qz1c5 Qzd4 Qz64 Qz72f Qz65.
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
End Qzc47.

Module Qzc48.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzbad Qzbae Qz83f Qz794 Qz840 Qz989 Qz82c Qz159 Qz3ab Qz83c.
Import Qzc47 Qzb5c Qzb5b.
Theorem validate_scanned_descriptors {F}(before after:state 64 F)arr h next n:
raw_descriptor_values before arr h n ->positive_tx_lengths after arr n ->
w2n h<=w2n next ->w2n arr+16*n<=w2n next ->
(forall j,j<n ->memory after(arr+n2w(16*j))%w=memory before(arr+n2w(16*j))%w /\memory after(tx_length_cell arr j)=memory before(tx_length_cell arr j)) ->
indexed_descriptor_values after arr next n.
Proof.
intros Raw Positive Grow Room Words j J;destruct(Raw j J)as(ptr & len & P & L & V);destruct(Positive j J)as(w & Cell & Nz);destruct(Words j J)as(Pj & Lj).
rewrite Lj,L in Cell;injection Cell as <-;exists ptr,len;rewrite Pj,Lj;exact(conj P(conj L(conj(indexed_values_raise h next ptr len Grow V)Nz))).
Qed.
End Qzc48.

Module Qzc49.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8e6 Qz32a Qz8c7 Qz8e9 Qz8cb.
Example block_pointer_after_init:
forallb(Qz17c.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz8ea Qz8de Qz42 Qz4a6 Qz56 Qz87a Qze6 Qz883 Qz8b9 Qz54 Qz55 Qz88f Qz2f0 Qz26 Qze1.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qzc47 Qz1 Qz2d2 Qz1c5 Qzd4.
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
End Qzc49.

Module Qzc4a.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qzc46 Qzbbf Qzc48 Qzc49 Qz6ad Qzc47.
Theorem initialized_header_descriptor_binding input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr si pl arr n,reached Qz1e.entry_call start header_binding h /\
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
End Qzc4a.

Module Qzc4b.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Theorem returning_header_tries_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qzc4b.

Module Qzc4c.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz362.
Import Qzb1c Qzafc Qzaf9.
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
mapped s ->base_addr s=n2w sourceBase ->reached Qz1e.entry_call s after_request_encoding u ->
sha_globals u sha_state_address sha_pad_address.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(before_hash_suffix first_initializer _ entry u (proj1 M) eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(before_hash_suffix sha_start _ a u (eq_trans Ca(proj1 M)) eq_refl eq_refl T1)as(b & Sha & T2).
exact(fixed_sha_runtime entry a b M Base Mem Sha _ u T2).
Qed.
End Qzc4c.

Module Qzc4d.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz3ae Qz3ac.
Import Qz362.
Import Qzb1c Qzafc Qzaf9.
Import Qzc4c Qz41a Qz44f.
Theorem request_hash_keccak_layout {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1e.entry_call s after_request_encoding u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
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
End Qzc4d.

Module Qzc4e.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb04 Qzb0a Qzb1c Qzae6 Qz908 Qz362 Qze0 Qzae5 Qz318 Qz81.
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
End Qzc4e.

Module Qzc4f.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qz8f3 Qz41a Qz698 Qze0 ProtectedGlobal Qz2b5 Qz1c4 Qz8f.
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
End Qzc4f.

Module Qzc50.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb0a Qzc4f Qzb1c Qz41a Qz8f3 Qz159.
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
End Qzc50.

Module Qzc51.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.

Import Qz8f6 Qz170.
Import Qz908 Qz8f9 Qze0 Qz957 Qz8fe Qz362 Qz2ac.
Import Qzae5 Qzae4 Qzae6.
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
End Qzc51.

Module Qzc52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qzae4.
Import Qzb01 Qzae6.
Import Qz957 Qz5d5 Qz1c4 Qzb00 Qzb19 Qzb15 Qzb1c Qzc4c Qzc4d Qzc4e Qzc50 Qzc51 Qzae5 Qz320 Qz8b8 Qz9b9 Qze0.
Theorem returning_header_with_request_table input ctxt s0 k en fin hdr ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre post,reached payload_header_body en indexed_transactions pre /\reached indexed_transactions pre after_header_trie post /\
((exists u,reached payload_header_body en after_request_encoding u /\sponge_block_table u hdr) \/ ((eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w 0)) /\eval post(header_load(strlit "pl")56)=Some(ValWord(n2w 0))) \/
(unpaired_releases_from Qz1e.entry_call start lower /\saved_pair_words Qz1e.entry_call start lower /\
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
End Qzc52.

Module Qzc53.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qzc4b Qzc52 Qzb1c.
Theorem returning_validated_header_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qzc53.

Module Qzc54.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.

Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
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
End Qzc54.

Module Qzc55.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Theorem initialized_validated_header_return input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr ret fin,reached Qz1e.entry_call start header_binding h /\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin) in
reached Qz1e.entry_call start constructor_tail out /\reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals out) /\
(forall lower,lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body (set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction) sys (proj1 Mh) (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en) in *;exists h,hp,rv,last;
assert(At:reached Qz1e.entry_call start payload_header_body entry) by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]);
assert(S:has_word entry(strlit "si")si)by reflexivity;
split;[exact Site|];split;[eapply reached_child;[exact Site|exact Edge]|];split;[exact Tail|split;[exact(returning_payload_header_floor entry last (w2n hp) rv (proj1 Mh) ltac:(exists hp;split;[exact H|lia]) E)|]];
intros lower Cut Prior Saved;pose proof(path_clock_bound _ _ _ _ Tail) as Cl;change(clock sys<=clock last) in Cl;
exact(returning_validated_header_table input ctxt s0 k entry last hp si pl arr n rv lower D At H Hi Table S Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved E ltac:(lia)) end.
Qed.
End Qzc55.

Module Qzc56.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz31f Qz318 Qz32a Qz327 Qz32b Qz31b Qze1 Qz1b4 Qz73 Qzf.
Definition decode_binding(p:prog 64):=match p with DecCall k _ f _ (Seq panLang.Skip(Seq(panLang.Call _ g _) _))=>bool_decide(k=strlit "tx")&&bool_decide(f=strlit "decode_transaction")&&bool_decide(g=strlit "process_transaction")|_=>false end.
Definition installed_tx_loop(p:prog 64):=match p with While _ b=>decode_binding b|_=>false end.
Example transaction_loop_origins:
sole_parent decode_binding tx_loop /\
origins_checked installed_tx_loop (immediate_mark installed_tx_loop) no_origin /\
guest_sites(immediate_mark installed_tx_loop) Qz1e.entry_call=[Seq tx_loop tx_loop_tail;tx_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.

Inductive earlier_transactions {F}:state 64 F ->state 64 F ->nat ->Prop:=
| first_transaction s:earlier_transactions s s O
| next_transaction initial prior s j:earlier_transactions initial prior j ->
enters_loop tx_guard prior=true ->evaluate(tx_iteration,dec_clock prior)=(None,s) ->
earlier_transactions initial s (S j).

Theorem reached_loop_prefix {F}(start s:state 64 F):mapped start ->reached Qz1e.entry_call start tx_loop s ->
exists initial j,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail) initial /\earlier_transactions initial s j.
Proof.
intros M Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct transaction_loop_origins as(_ & (Decl & Parents) & Listed).
destruct(reached_incoming installed_tx_loop (immediate_mark installed_tx_loop) no_origin Decl Parents Qz1e.entry_call start s tx_loop (proj1 M) eq_refl eq_refl Site eq_refl)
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
End Qzc56.

Module Qzc57.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Definition tx_dispatch_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Example iteration_dispatch_route:unique_route[binding_tail;seq_second;seq_first]tx_dispatch_mark tx_iteration tx_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem decoder_before_dispatch_path {F}(start u:state 64 F):mapped start ->reached Qz1e.entry_call start tx_call u ->
exists iter ls rv last,reached Qz1e.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz81.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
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
End Qzc57.

Module Qzc58.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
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
Definition transaction_init_observer(p:prog 64):=match p with Seq(panLang.Call _ f []) _=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example tx_init_external:forallb(excluded_entry transaction_init_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tx_init_after_entry:forallb(excluded_entry transaction_init_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1e.entry_call start tx_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena transaction_init_observer start u tx_body 0 tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qzc58.

Module Qzc59.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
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
reached Qz1e.entry_call start tx_body en ->
exists u,reached Qz1e.entry_call start tx_call u /\child_run tx_call u tx_body en /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "index")=FLOOKUP(locals u)(strlit "i").
Proof.
intros M Site;destruct process_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming process_body_mark no_origin process_name Decl Parents Qz1e.entry_call start en tx_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach bad_process_call (fun _=>true) Calls Qz1e.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_process_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[exact Edge|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "tx")) as[tx|] in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "i")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Ix;reflexivity.
Qed.
End Qzc59.

Module Qzc5a.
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
Import Qz1c2 Qz1c7 Qz26 Qz2 Qz1 Qzf Qz5 Qz3 Qz4f Qze7.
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





(** A returning loop that started at zero rules out wraparound of a positive
    transaction count in the allocation expression. A negative signed count
    produces an empty trace. *)
End Qzc5a.

Module Qzc5b.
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
Import Qzc5a Qz1c2 Qz1c7 Qze6 Qze0 Qz81 Qzf7 Qz8c Qz51 Qz4f Qz159 Qz154 Qz67 Qz3 Qz1 Qz5 Qze7 Qze3 Qzc Qz10 Qz18.
Open Scope N_scope.
Local Opaque guest_table evaluate.
(** Both array allocations use the declared transaction count. *)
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



Import Qz4d.
End Qzc5b.

Module Qzc5c.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383 Qze3.
Open Scope N_scope.
Definition block_tx_spine(p:prog 64):=match p with Seq loop _=>installed_tx_loop loop|_=>false end.
Example txn_zero_origin:sole_parent block_tx_spine index_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_first_ordinal {F}(start s:state 64 F):mapped start ->
reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)s ->has_word s(strlit "i")(n2w 0).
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
Theorem reached_transaction_history_path {F}(start en:state 64 F):mapped start ->reached Qz1e.entry_call start tx_body en ->
exists initial head j ls rv last,
reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail) initial /\reached (Seq tx_loop tx_loop_tail)initial tx_body en /\earlier_transactions initial head j /\
enters_loop tx_guard head=true /\
has_word en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=transaction_capacity /\
Qz81.entry_call (dec_clock head)(strlit "decode_transaction")decode_args tx_decoder_body ls One /\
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

Theorem reached_transaction_history {F}(start en:state 64 F):mapped start ->reached Qz1e.entry_call start tx_body en ->
exists initial head j ls rv last,
reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail) initial /\earlier_transactions initial head j /\
enters_loop tx_guard head=true /\
has_word en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=transaction_capacity /\
Qz81.entry_call (dec_clock head)(strlit "decode_transaction")decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M R;destruct(reached_transaction_history_path start en M R)as(initial & head & j & ls & rv & last & At & _ & Fields).
exists initial,head,j,ls,rv,last;exact(conj At Fields).
Qed.
End Qzc5c.

Module Qzc5d.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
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
reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->earlier_transactions init head j ->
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
reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->
exists pub,reached Qz1e.entry_call start receipt_alloc pub /\
follows_route publication_to_loop receipt_alloc pub (Seq tx_loop tx_loop_tail)init /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals pub)(strlit "ntx").
Proof.
intros M At;destruct array_loop_path as(Route & Slot).
destruct(recover_route _ _ _ _ start init Route (proj1 M) At) as(pub & Site & Steps).
exists pub;split;[exact Site|split;[exact Steps|exact(lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Site)) Steps)]].
Qed.
End Qzc5d.

Module Qzc5e.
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
Import Qz1c1 Qz1c0 Qz9f Qz63 Qz3 Qz5 Qz18 Qz8f Qza1 Qz1bf Qz1 Qzd4 Qz81 Qze0 Qz173 Qz1c2 Qzf0 Qzf7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1c3 Qzc5b Qz4f Qz385 Qzc5a Qz50 Qz8c Qze7 Qz4a Qz51 Qzf0 Qz1c6 Qz2b5.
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







Import Qzc Qz10 Qzf Qz26 Qz2 Qz1c7 Qz69 Qz73 Qz4d.
Import Parameters SourceSemantics.
End Qzc5e.

Module Qzc5f.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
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
Import Qz159 Qz1c3 Qzc5b Qz1c2 Qzc5e Qz2ac Qz3b8 Qz4f9 Qzc5a Qz50 Qz51 Qz1 Qz8c Qz2b5 Qzd4 Qze7 Qz9f.
Definition at_receipt_array(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "rcs")&&bool_decide(f=strlit "alloc")|_=>false end.
Definition allocation_route:=[seq_second;seq_second;binding_tail;seq_second].
Example block_array_path:unique_route allocation_route at_receipt_array output_init receipt_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_observer_external:forallb(excluded_entry alloc_output_mark arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_observer_init:forallb(excluded_entry alloc_output_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reached_array_publication_locals {F}(start u:state 64 F):mapped start -> base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1e.entry_call start receipt_alloc u ->
exists bo array n top,(exists init,reached Qz1e.entry_call start output_init init /\heap_ptr_at init bo) /\has_word u(strlit "txs")array /\has_word u(strlit "ntx")n /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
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
{ rewrite(Qz2b5.preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);change(globals(set_locals ls(dec_clock b))) with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid)) in *.
assert(Wrote:evaluate(tx_store,bound)=(None,d)) by(inversion Ed;subst;assumption).
assert(V:has_word bound(strlit "txs")array) by(unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(stored_word bound d _ (loc "txs") _ array (gas_address_eval bound _ _ 24 Gb) V Wrote) as(D & Value & _).
destruct(store_keeps_bindings _ _ _ _ Wrote) as(Ld & Gd).
exists bo,array,n,top;split;[exists s;exact(conj Begin(proj1 P))|];split;[unfold has_word;rewrite Ld;exact V|];split;[unfold has_word;rewrite Ld;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold heap_ptr_at;rewrite Gd;exact(proj1 Pm)|exact(proj1(proj2 Om))]]]]]].
Qed.
End Qzc5f.

Module Qzc60.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qz1c3 Qz362 Qz1c5.
Import extra.
Import option.
Import asm.
Import Qz1c6 Qzc5e Qz9f Qz1bf Qzf0 Qz74 Qz786 Qz2e9 Qzfc Qz4fa Qz51 Qz1c.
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
End Qzc60.

Module Qzc61.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
Import Qz1c6 Qzc5f Qz3b8 Qzc5b.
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
End Qzc61.

Module Qzc62.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qz1c3 Qz362 Qz1c5.
Example count_read_path:unique_route [declaration_tail;declaration_tail] (path_mark allocation_route at_receipt_array) block_body output_init /\
slot_route(strlit "ntx")[seq_second;binding_tail;seq_second](Seq clear_output output_tail)=true.
Proof. split.
- vm_compute;repeat split;reflexivity.
- reflexivity.
Qed.
End Qzc62.

Module Qzc63.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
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
End Qzc63.

Module Qzc64.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.












Lemma active_loop_edges {F}(start head:state 64 F):reached Qz1e.entry_call start tx_loop head ->
enters_loop tx_guard head=true ->reached Qz1e.entry_call start tx_iteration (dec_clock head) /\
forall u,evaluate(tx_iteration,dec_clock head)=(None,u) ->reached Qz1e.entry_call start tx_loop u.
Proof.
intros Site G;unfold enters_loop in G;destruct(eval head tx_guard) as [[[w]| | ]|] eqn:E;try discriminate G.
apply Bool.andb_true_iff in G as(Nz & Tick);apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0) by(intro Eq;subst;discriminate Nz).
split;[eapply reached_child;[exact Site|eapply while_body_run;eassumption]|intros u Run;eapply reached_child;[exact Site|eapply while_next_run;[exact E|exact W|exact Tick|exact Run|now left]]].
Qed.
End Qzc64.

Module Qzc65.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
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
Import Qz383.
Definition decoder_entry_observer(p:prog 64):=match p with Dec k _ _ (Dec r _ _ _) =>bool_decide(k=strlit "tx") && bool_decide(r=strlit "rc")|_=>false end.
Example decoder_entry_external:forallb(excluded_entry decoder_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_entry_after_entry:forallb(excluded_entry decoder_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1e.entry_call start tx_decoder_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena decoder_entry_observer start u tx_decoder_body 0 decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qzc65.

Module Qzc66.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz378 Qz37e.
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
End Qzc66.

Module Qzc67.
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
Import Qz377 Qz379 Qz37b.
Import Qz37c.
Import Qz1fe Qz16a Qz156 Qzfd Qz9d Qz41 ProtectedGlobal Qz42 Qz1 Qz26.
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
pose proof(Qz156.copy_call_range start u (indexed_address(strlit "buf")(strlit "i")32) (loc "h") (Const(n2w 32))
(indexed_word buf i 32) 32 Cs (indexed_eval _ _ _ _ _ _ B I) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Addr;lia) Copy) as [_ Clean].
lazymatch type of Copy with evaluate(?pr,_)=_=>pose proof(Qz86.globals_check_sound _ copy_globals_env pr eq_refl start u _ Cs Copy) as G end.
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
assert(Bu:has_word u(strlit "buf")buf) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "buf") blob_row eq_refl _ _ _ Step Logic.I);exact Buf).
assert(Cu:eval u blob_count=Some(ValWord count)).
{ change(eval (dec_clock s) blob_count=Some(ValWord count)) in Count;cbn [blob_count loc eval] in Count|-*.
rewrite(Qz42.framed_sound (strlit "lst") blob_row eq_refl _ _ _ Step Logic.I);exact Count. }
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
assert(Pf:has_word finish(strlit "buf")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "buf") blob_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish blob_count=Some(ValWord count)).
{ unfold blob_count,loc in *;cbn [eval] in Cnt |- *;rewrite(Qz42.framed_sound (strlit "lst") blob_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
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
End Qzc67.

Module Qzc68.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c.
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
assert(Pre:Qz90.framed (set_locals ls(dec_clock s)) (set_locals ls(dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call) as (_ & _ & Pm & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
exact(access_binding_table bound last _ _ _ _ (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Pm O Tb Before Body).
Qed.





Import Qz37e Qz42.
Lemma other_tag_skips {F} (s:state 64 F) tag value arm:
has_word s(strlit "t")tag ->tag<>value ->
evaluate(If (Cmp asm.Equal(Var Local(strlit "t"))(Const value)) arm Skip,s)=(None,s).
Proof.
intros T Other;rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite T;cbn [ValWord asm.word_cmp].
rewrite (bool_decide_eq_false_2 _ Other);change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
End Qzc68.

Module Qzc69.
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

Import Qzc68.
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
End Qzc69.

Module Qzc6a.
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
Import Qzc69 Qzc68.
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
assert(Tp:has_word post(strlit "tx")tx) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in Run;destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run) as (b & Blob & Tail).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:has_word b(strlit "t")tag) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tagp).
assert(B:installed_table b tx hp fp sp).
{ destruct(classical_dec(tag=n2w 3)) as [->|Other];[exact(installed_after_blob _ _ _ _ _ _ Mp Tp Tagp Size Table Blob)|].
assert(SkipB:evaluate(blob_arm,post)=(None,post)) by (apply(other_tag_skips post tag (n2w 3));assumption);rewrite SkipB in Blob;injection Blob as <-;exact Table. }
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail) as (z & Auth & Done).
assert(Tz:has_word z(strlit "tx")tx) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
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
End Qzc6a.

Module Qzc6b.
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
Lemma access_dispatch_word {F} (s t:state 64 F):
evaluate(optional_access,s)=(None,t) ->exists tag,has_word s(strlit "t")tag.
Proof.
unfold optional_access;rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(FLOOKUP(locals s)(strlit "t")) as [[[w]| |]|] eqn:T;try discriminate.
intros _;exists w;exact T.
Qed.
End Qzc6b.

Module Qzc6c.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz3b3.
Import Qzab Qz75 Qz2e9 Qz1bf Qz1c1 Qz74 Qzc3 Qz42.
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
Lemma region_seq {F} p q:Qz42.framed tx_key p=true ->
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
assert(Pre:Qz90.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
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
Import Qz37a.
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
assert(Pre:Qz90.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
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
End Qzc6c.

Module Qzc6d.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz3b3.
Import Qzab Qz75 Qz2e9 Qz1bf Qz1c1 Qz74 Qzc3 Qz42.
Import alignment.
Import Qzc6c Qz378.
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
End Qzc6d.

Module Qzc6e.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz378 Qz37e.
Import Qzc66 Qzc69 Qzc68 Qzc6b Qzc6d.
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
assert(Pre:Qz90.framed (set_locals ls(dec_clock s)) (set_locals ls(dec_clock s)) hp fp sp) by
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
assert(Tp:has_word post(strlit "tx")tx) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in End;destruct(returning_sequence blob_arm _ post t ret eq_refl End) as(b & Blob & Tail).
assert(B:exists q,arena_pointers b q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory b a=memory post a).
{ destruct(classical_dec(tag=n2w 3)) as[->|Other].
- exact(blob_arm_preserves _ _ _ _ Mp Tp Tagp ltac:(intros;apply Away;lia) Blob next fp sp Ptr Ord ltac:(lia)).
- change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match blob_arm with If _ arm _=>arm|_=>Skip end) Skip,post)=(None,b)) in Blob;rewrite(other_tag_skips post tag (n2w 3) _ Tagp Other) in Blob;injection Blob as <-;exists next;split;[assumption|split;[assumption|split;reflexivity]]. }
destruct B as(q & Q & Ok & Gq & MemB).
assert(Tb:has_word b(strlit "tx")tx) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:has_word b(strlit "t")tag) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tagp).
destruct(returning_sequence tagged_arm signature_fields b t ret eq_refl Tail) as(u & Auth & Sig).
assert(U:exists final,arena_pointers u final fp sp /\ordered_arenas final fp sp /\w2n q<=w2n final /\memory u a=memory b a).
{ destruct(classical_dec(tag=n2w 4)) as[->|Other].
- exact(authorizations_preserve_cell _ _ _ _ (mapped_preserved _ _ _ _ Blob Mp) Tb Tagb (Away 272 ltac:(lia)) (Away 280 ltac:(lia)) Auth q fp sp Q Ok ltac:(lia)).
- unfold tagged_arm,tag_test in Auth;rewrite(other_tag_skips b tag (n2w 4) _ Tagb Other) in Auth;injection Auth as <-;exists q;split;[assumption|split;[assumption|split;reflexivity]]. }
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mu:=mapped_preserved _ _ _ _ Auth (mapped_preserved _ _ _ _ Blob Mp)).
destruct U as(final & Pf & Ofn & Growth & U);exists final;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ (proj1 Mu) Tu Sig);exact Pf|split;[exact Ofn|split;[lia|]]].
rewrite(proj2(signature_record_outside _ _ _ _ a ltac:(intros;apply Away;lia) (proj1 Mu) Tu Sig)),U,MemB,A;reflexivity.
Qed.
End Qzc6e.

Module Qzc6f.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qzc64 Qzc65 Qzc6e Qzc6d Qz37c Qz376 Qz90 ProtectedGlobal Qz2b5 Qz42 Qz18.
Import Qz40 Qz1c2 Qzc Qz10 Qze3.


Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Qz81.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End Qzc6f.

Module Qzc70.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qzc64 Qzc65 Qzc6e Qzc6d Qz37c Qz376 Qz90 ProtectedGlobal Qz2b5 Qz42 Qz18.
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
End Qzc70.

Module Qzc71.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz378 Qz37e.
Import Qzc66 Qzc69 Qzc68 Qzc6b Qzc6d.
Import Qzc70 Qz383 Qz75 Qz56.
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
End Qzc71.

Module Qzc72.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qzc71 Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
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
End Qzc72.

Module Qzc73.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz1c2 Qze6 Qz5cf.
Import Qz38d Qz3f5 Qz1c5 Qz5d0.
Import Qz901 Qz903 Qz371 Qz159 Qz9f Qz2ef.
Import alignment.
Import Qz173 Qz904 Qz414 Qz698 Qz41a Qz416 Qz77b Qz378 Qz197 Qz4f6 Qz4f7 Qz7.
Import Qz907 ProtectedGlobal Qz2b5 Qz63 Qz8c Qz3 Qz42 Qz8f.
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
End Qzc73.

Module Qzc74.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8e6 Qz32a Qz8c7 Qz8e9 Qz8cb.
Example block_pointer_after_init:
forallb(Qz17c.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzc74.

Module Qzc75.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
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
End Qzc75.

Module Qzc76.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz362.
Import Qzc75 Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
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
reached Qz1e.entry_call s block_hash_allocation u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start block_hash_allocation s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B Prior Saved At Cut.
eapply(paired_source_arena header_buffer_mark start s block_hash_allocation lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity].
Qed.
End Qzc76.

Module Qzc77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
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
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ C E Allowed)as No end.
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
End Qzc77.

Module Qzc78.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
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
End Qzc78.

Module Qzc79.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78.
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
End Qzc79.

Module Qzc7a.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qzc79 Qz9d Qz9c Qz40 Qz77b Qz416 Qz697 Qz378 Qz698 Qz414 Qz50.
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
by(intros key K;rewrite(full_globals_sound key _ (@Qz2b5.preserves_key_sound F key 8) empty_hash_op (empty_hash_keys key K) u v _ (proj1 Mu) Hash),Gu;reflexivity).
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
End Qzc7a.

Module Qzc7b.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qzc7a Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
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
[rewrite(Qz2b5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ Find (set_locals ps(dec_clock marked)) mid _ (proj1 M) Allocate);exact St
|rewrite(Qz2b5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ Find (set_locals ps(dec_clock marked)) mid _ (proj1 M) Allocate);exact Pad]. }
set(next:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n next) in Fit.
destruct(validation_buffer_frame b end_ next fp sp st pad frontier hp hp ret Mb Pm Om Sb Tmp Mark ltac:(pose proof(w2n_lt next);lia) Tail) as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low;change(memory end_ a=memory s a);rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qzc7b.

Module Qzc7c.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qzc7a Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
Import Qz64f Qz64e Qze1 Qz54 Qz49 Qzc7b.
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
End Qzc7c.

Module Qzc7d.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qzc7a Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
Import Qz64f Qz64e Qze1 Qz54 Qz49 Qzc7b.
Import Qzc7c.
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
End Qzc7d.

Module Qzc7e.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qzc7a Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
Import Qz64f Qz64e Qze1 Qz54 Qz49 Qzc7b.
Import Qzc7c.
Import Qzc7d Qzc75.
Import ProtectedGlobal Qz2b5.
Lemma versioned_keccak_slots key:List.In key [strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key (preserves_key key 14)(function_body guestFn_is_valid_versioned_hashes)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
End Qzc7e.

Module Qzc7f.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qz44f Qzc75 Qzc76 Qzc77 Qz8f3 Qz5d5 Qz5d7 Qz31b Qzc7e.
Theorem system_versioned_table_frame_with_route {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz1e.entry_call start vvh_site t /\reached block_hash_allocation s vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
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
[rewrite(Qz2b5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz2b5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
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
exact(Qz2b5.preserves_key_sound (strlit "bs") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run).
Qed.

Theorem system_versioned_table_frame {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz1e.entry_call start vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(system_versioned_table_frame_with_route start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)
as(t & Reach & _ & Path & Arenas & Credit & Si & Keep & Table).
exists t;exact(conj Reach(conj Path(conj Arenas(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem system_versioned_table {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz1e.entry_call start vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(system_versioned_table_frame start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qzc7f.
