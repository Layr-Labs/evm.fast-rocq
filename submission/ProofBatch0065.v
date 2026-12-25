From Candidate Require Import ProofBatch0044 ProofBatch0000 ProofBatch0004 ProofBatch0040 ProofBatch0039 ProofBatch0037 ProofBatch0010 ProofBatch0002 ProofBatch0012 ProofBatch0006 ProofBatch0038 ProofBatch0011 ProofBatch0043 ProofBatch0014 ProofBatch0028 ProofBatch0003 ProofBatch0029 ProofBatch0052 ProofBatch0048 ProofBatch0036 ProofBatch0007 ProofBatch0021 ProofBatch0045 ProofBatch0051 ProofBatch0054 ProofBatch0053 ProofBatch0063 ProofBatch0031 ProofBatch0057 ProofBatch0056 ProofBatch0058 ProofBatch0064 ProofBatch0055 ProofBatch0022 ProofBatch0001 ProofBatch0027 ProofBatch0013 ProofBatch0023 ProofBatch0030 ProofBatch0035 ProofBatch0024 ProofBatch0009 ProofBatch0041 ProofBatch0049 ProofBatch0025 ProofBatch0034 ProofBatch0042 ProofBatch0050 ProofBatch0032 ProofBatch0005 ProofBatch0059 ProofBatch0026 ProofBatch0061 ProofBatch0062 ProofBatch0060 ProofBatch0008 ProofBatch0016.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.

Module Qz1300.
Import Qz8b7.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz12bc Qz12fe Qz12ff Qz1299 Qz1296 Qz1293.
Lemma low_lookup_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->w2n key+20<=w2n bs ->lookup_key s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & _ & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I & O)E D B;exact(conj(lookup_indexes_data s t bs pl rows n bo arr tx log builder msg fence first I E D B)(handles_data s t bs msg E O)).
Qed.
End Qz1300.

Module Qz1301.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Lemma message_output_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop (blk:bool) spec item:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,List.In i [104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,List.In i [104;112;120;168] ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply frame_slot_offset;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| |]].
+ unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in *;destruct blk;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(_ & _ & Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem message_output_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,List.In i [104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(message_output_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(message_output_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop false (Build_record_table 8 20 24 32) a G H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(message_output_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qz1301.

Module Qz1302.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Lemma bounded_message_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop (blk:bool) spec item:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i Hi;apply frame_slot_offset;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| |]].
+ unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in *;destruct blk;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(_ & _ & Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart;lia.
Qed.
Theorem bounded_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(bounded_message_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(bounded_message_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop false (Build_record_table 8 20 24 32) a G H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(bounded_message_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qz1302.

Module Qz1303.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Lemma lookup_handles_heap_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((Rt & Cache & Idx) & Handles) Keys D B Keep.
pose proof Rt as(hp & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H P Al (conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]]|].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Off;unfold load_table;rewrite W;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End Qz1303.

Module Qz1304.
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
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qz2ac.
Import Qz68 Qzf1f Qze97 Qzef6 Qzf0c.
Import Qzf21.
Import Qz1303 Qz12fe.
Lemma slot_helper_lookup_handles {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->frame_record ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & Look & _);rewrite(proj1 M)in Look.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i mark_safe_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(frame_slots_separate p en ev _ _ addr (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en addr (proj1 M) Safe (p,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(allowed_callee k _ Closed s f args p ls rt (proj1 M) Enter Name)as Bdy.
exact(run_keeps_key _ _ Closed (p,en)(proj1 M) Bdy r t Run).
- intros addr H;apply Keep;intros i [<-|[<-|[<-|[<-|[]]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia.
Qed.
Lemma pop_lookup_handles {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->active_child s ev ->frame_record ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
exact(proj2(proj2(stack_pop_frame s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(pop_exception_memory s t tag exn (proj1 M) Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read);now rewrite(proj1(stack_pop_frame s t ev sp rv Ev Read Run)).
+ now rewrite(f_equal snd(pop_exception_memory s t tag exn (proj1 M) Run):globals t=globals s).
- intros addr H;apply Keep;apply scratch_frame_slot_disjoint;try exact Fr;lia.
Qed.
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
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze6e Qze6d Qze67 Qz4c4.
Import Qzf23 Qzf24 Qzf21 Qze6f Qzde Qz68.
Lemma push_lookup_handles {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
{ intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_table_keys k In) s t _ (proj1 M) Run). }
all: destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[left;lia|apply scratch_frame_slot_disjoint;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr Small).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qz1304.

Module Qz1305.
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
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qz1300 Qz12fe Qz1304.
Definition indexed_stack_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
startup_stack s ev rec /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_transfer {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
state_frame t=state_frame s ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Frame (Stack & G).
assert(E:memory_globals t=memory_globals s)by(change(memory_globals(state_frame t)=memory_globals(state_frame s));now rewrite Frame).
split;[exact(startup_stack_data s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E (f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))].
Qed.
Lemma indexed_stack_same_data {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B (Stack & G);split;[exact(startup_stack_data s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E D B)].
Qed.
Lemma indexed_stack_phrase_flow {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>indexed_stack_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) Live Run Flow).
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k (map strlit ["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ split;[unfold active_child;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_lookup_handles x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_lookup_handles (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr (lookup_handles_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl) Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_lookup_handles (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width (lookup_handles_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl) Body Good).
Qed.
End Qz1305.

Module Qz1306.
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
Import Qzf26 Qzf21 Qzf06.
Import Qz1305 Qz1303.
Lemma indexed_stack_store {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Low High A Width ((V & C & B & Stack) & G) E.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia) ltac:(intros v Read;pose proof(Width v Read);lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite frame_slot_offset by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
Qed.
End Qz1306.

Module Qz1307.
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
Import Qzf06 Qz8ce Qz4d Qz150 Qz149 Qz3d2.
Import Qzf29 Qzf26.
Import Qz1306 Qz1305.
Lemma stack_swap_indexed_return {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k [8;16] ->gas_cell s ev k=panSem.Word v ->eval s(gas_load(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(frame_slot_read s ev k v Ev);[apply(scalar_frame_access s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(gas_load(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto) Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(gas_load(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(gas_load(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto) Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(swap_address(strlit "i"))=Some v3)in A3.
assert(Sa:has_word s2(strlit "stk")base)by(apply bind_same).
assert(Sh:has_word s2(strlit "sp")sp)by(apply bind_other;[discriminate|apply bind_same]).
assert(Si:has_word s2(strlit "i")i)by(unfold s2,s1;repeat apply bind_other;try discriminate;exact I).
rewrite(swap_address_value s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=swap_pointer base sp i);set(pb:=swap_pointer base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(swap_address(strlit "j"))=Some v4)in A4.
assert(Sj:has_word s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply bind_other;try discriminate;exact J).
assert(Sa3:has_word s3(strlit "stk")base)by(apply bind_other;[discriminate|exact Sa]).
assert(Sh3:has_word s3(strlit "sp")sp)by(apply bind_other;[discriminate|exact Sh]).
rewrite(swap_address_value s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(quad_setup_width _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(quad_setup_width _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(return_after_store _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(return_after_store _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(swap_pointer_bounds base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(swap_pointer_bounds base sp j cap ev Gap Size Lj)as(LoB & HiB).
pose proof(indexed_stack_store s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pa;lia) HiA A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) (indexed_stack_transfer s s6 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) WriteA)as Lu.
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(indexed_stack_store u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pb;lia) HiB B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA) Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;eapply(indexed_stack_transfer z);[reflexivity|exact Lz]|discriminate End].
Qed.
End Qz1307.

Module Qz1308.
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
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower (Var Local(strlit "item")) (gas_load(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:function_body guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard (Raise(strlit "EvmErr")(panLang.Const(n2w 2))) panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import Qzf26 Qzf2a.
Import Qz1305 Qz1307.
Lemma swap_call_indexed_bounds {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(indexed_stack_transfer u (set_locals (locals s) u) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(stack_swap_indexed_return en u ev rec (n2w 0) item sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_indexed {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Flow).
- pose proof(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(indexed_stack_transfer x (empty_locals x) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_indexed_bounds x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_indexed_bounds x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(indexed_stack_phrase_flow swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End Qz1308.

Module Qz1309.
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
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.


Import Qzf26 Qzf21 Qze99 Qzf1e Qze97 Qzef6 Qzf0c.
Import Qz12bc Qz1305 Qz12bd Qz12fe Qz12cd Qz6f5.
Theorem immediate_suffix_indexed {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V & C & B & Stack) & Ix).
pose proof Ix as((G & Cache & Idx) & Handles).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
assert(W:forall addr,w2n addr+8<=w2n hp ->memory u addr=memory s addr)by(intros;rewrite Outside by(left;assumption);now rewrite Mem).
assert(Key:lookup_key s bs tx heap_limit)by(left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]).
split;[exact(proj1(lookup_heap_frame s u bs pl rows n bo arr tx log builder msg fence first hp heap_limit (proj1 Ix) Key Hp Gl ltac:(now rewrite(proj2 Mu),(proj2 M)) ltac:(congruence) W))|].
pose proof G as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & Top & Fin & _);unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Slots:forall j,j+8<=176 ->load_table(memory u)msg j=load_table(memory s)msg j)by(intros j Off;unfold load_table;rewrite W;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]).
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles. }
pose proof(indexed_stack_phrase_flow immediate_push_end u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(indexed_stack_same_data z t ev rec bs pl rows n bo arr tx log builder msg fence first (eq_trans End Last));[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qz1309.

Module Qz130a.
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
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz7 Qzed Qz74d Qz74e Qz757.
Definition push_charge n:=panLang.Call (Some(None,None)) (strlit "charge_gas") [Const (immediate_price n)].
Import Qzf26 Qzf2c Qzf07.
Import Qz1309 Qz1305.
Lemma immediate_body_indexed {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow (push_charge nbytes) s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked nbytes) M Fr Live E Good).
- pose proof(indexed_stack_phrase_flow (push_charge nbytes) s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked nbytes) M Fr Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
exact(immediate_suffix_indexed u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ E M) Fr A Size Lu Run Good).
Qed.
Theorem immediate_dispatch_indexed {F} b (s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(push_byte_route b Range)as L.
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
pose proof(immediate_body_indexed en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A Size (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body G)as Lu.
apply(indexed_stack_same_data u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End Qz130a.

Module Qz130b.
Import Qz301.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz1da Qz5ff.
Import Qzdf1 Qzcca.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdf7 Qzdc9 Qze06.
Import Qze11.
Import Qz1da.
Import Qze5a Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64 Qz184.
Import Qz3d2 Qz3c8 Qzde Qz8b4 Qz3c9 Qz4e8 Qz2c2 Qz1af Qzddd Qz17c Qz8b1.
Import Qzf1f Qze97 Qzef6 Qzf0c.
Import Qzf21 Qzdde.
Import Qz12fe Qz1303.
Lemma exception_lookup_handles {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t ev rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
all: pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz130b.

Module Qz130c.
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
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qz1305 Qz130b.
Theorem indexed_handler_frame_call {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(indexed_stack_transfer z (set_locals (locals s) z) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(indexed_stack_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(indexed_stack_transfer u t ev rec bs pl rows n bo arr tx log builder msg fence first End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(exception_lookup_handles entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem stack_frame_lookup_handles {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(indexed_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost [leaf|]]|]eqn:Path;try discriminate Check.
destruct(dispatch_route_sound _ _ _ Path (dispatch_entry s op) eq_refl)as(_ & Eq & _);rewrite Eq in Run.
eapply(indexed_stack_phrase_flow leaf (dispatch_entry s op) z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr (indexed_stack_transfer s (dispatch_entry s op) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl L) Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qz130c.

Module Qz130d.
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
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz7 Qzed Qz74d Qz74e Qz757.
Import Qzf08 Qzf09 Qzf0a.
Import Qzf26 Qzf28 Qzf2b Qzf2d Qzf2e.
Import Qz1308 Qz130a Qz130c Qz1305.
Theorem swap_dispatch_indexed {F} b (s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf09.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_indexed en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body G)as Lu.
apply(indexed_stack_same_data u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem indexed_byte_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
swap_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold swap_byte_check,placed_byte_check in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A & B);apply N.leb_le in A,B.
apply(indexed_handler_frame_call s t ev rec (n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(swap_dispatch_indexed b (dispatch_entry s(n2w b)) z ev rec r bs pl rows n bo arr tx log builder msg fence first (conj A B) eq_refl M Fr (indexed_stack_transfer s (dispatch_entry s(n2w b)) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(stack_frame_lookup_handles s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
apply(indexed_handler_frame_call s t ev rec (n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(immediate_dispatch_indexed b (dispatch_entry s(n2w b)) z ev rec r bs pl rows n bo arr tx log builder msg fence first (conj A B) eq_refl M Fr (indexed_stack_transfer s (dispatch_entry s(n2w b)) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Run Good).
Qed.
End Qz130d.

Module Qz130e.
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
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz7 Qzed Qz74d Qz74e Qz757.
Import Qzf08 Qzf09 Qzf0a.
Import Qzf26 Qzf28 Qzf2b Qzf2d Qzf2e.
Import Qze70 Qzf3a.
Import Qz130d Qz130c Qz1305.
Definition indexed_opcode_case {F}(s:state 64 F)(op:word 8):=
swap_byte_check(w2n op)=true \/(pop_opcode(w2w op)=true /\eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem indexed_case_frame {F}(s t:state 64 F)ev rec (op:word 8) bs pl rows n bo arr tx log builder msg fence first:
indexed_opcode_case s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros [Static|(Pop & Empty)] Fetch M Fr Low Gap Live Call;[exact(indexed_byte_frame s t ev rec (w2n op) bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)|].
apply(indexed_handler_frame_call s t ev rec (w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(w2w op))in *.
pose proof(proj2(empty_pop_dispatch en z (w2w op) r Pop eq_refl (proj1 M) Empty Run))as Eq.
exact(indexed_stack_transfer s z ev rec bs pl rows n bo arr tx log builder msg fence first Eq Live).
Qed.
End Qz130e.

Module Qz130f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46d Qzf42 Qze3 Qzf43.
Import Qz301.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz5ff.
Import Qzdf1.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd46.
Import Qzd58 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdf7 Qzdc9 Qze06.
Import Qze11.
Import Qz1da Qz8b1.
Import Qz1bc Qz46e Qz1c Qz1b9 Qz1bd Qzd4 Qz1b3 Qz1b0 Qz464 Qzf3d Qz46b Qz46c Qz2e4 Qzddd.
Import Qz17c Qz55 ProtectedGlobal Qzf21 Qzf26 Qze97.
Import Qz1300 Qz12fe Qz1303.
Lemma root_finish_indexed {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->evaluate(root_finish,s)=(None,t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Run;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k (fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k [<-|[<-|[<-|[]]]];apply Keys;reflexivity.
- intros;now rewrite(root_restore_memory _ _ Run).
Qed.
Theorem framed_root_indexed_stops {F}(mid fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
mapped mid ->lookup_handles mid bs pl rows n bo arr tx log builder msg fence first ->
has_word mid(strlit "done")(n2w 1) ->(forall ep,evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid) ->
eval mid kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,mid)=(None,fin) ->
lookup_handles fin bs pl rows n bo arr tx log builder msg fence first /\has_word fin(strlit "go")(n2w 0).
Proof.
intros M G Done Preserve Kind Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep kind_test=Some(ValWord(n2w 1)))by(change(eval(state_frame ep)kind_test=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold choose_child in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
split;[|exact(root_finish_clears_go ep fin Branch)].
apply(root_finish_indexed ep fin bs pl rows n bo arr tx log builder msg fence first);[change(mapped(state_frame ep));rewrite Same;exact M| |exact Branch].
apply(lookup_handles_data mid ep bs pl rows n bo arr tx log builder msg fence first G);[change(memory_globals(state_frame ep)=memory_globals(state_frame mid));now rewrite Same|exact(f_equal (@memaddrs _ _)Same)|exact(f_equal (@be _ _)Same)].
Qed.
End Qz130f.

Module Qz1310.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qz130e Qz1305 Qz130f Qz1300 Qz12fe Qzf45.
Definition indexed_driver_live {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\exists ev rec,frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec.
Lemma indexed_handles_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame t=state_frame s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E I;exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first I (f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)). Qed.
Theorem indexed_iteration_at {F} root(s:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>indexed_driver_live u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>lookup_handles u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached root s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->~unmodified_root a ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached root s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(~indexed_opcode_case a op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
forall x y j,reached root s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->L x -> G y /\(enters_loop frame_guard y=true ->L y).
Proof.
intros L G M Finish Other.
assert(Gf:forall x y:state 64 F,state_frame y=state_frame x ->G x ->G y)by(exact(fun x y=>indexed_handles_frame x y _ _ _ _ _ _ _ _ _ _ _ _)).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
intros x y j At Iter Work Time Before.
destruct(iteration_launch_results root s x y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- pose proof(Lf _ _ Frame Before)as Lm.
assert(Branch:G fin /\(has_word fin(strlit "go")(n2w 0) \/L fin)).
{ destruct(classic(unmodified_root mid))as[(Kind & Clean)|Rest];[|exact(Finish _ _ Site Done End Time Rest Lm)].
pose proof(path_mapped _ _ _ _ M Site)as Mm.
assert(Epi:forall ep,evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
{ destruct Clean as[Ok|(w & Snap & Count)];intro ep;[exact(clean_epilogue_state mid ep (proj1 Mm) Ok)|exact(matched_epilogue_state mid ep w (proj1 Mm) Snap Count)]. }
destruct(framed_root_indexed_stops mid fin bs pl rows n bo arr tx log builder msg fence first Mm (proj1 Lm) Done Epi Kind End)as(Gend & Stop);split;[exact Gend|now left]. }
destruct Branch as(R & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(indexed_opcode_case a op))as[Test|Test];[|exact(Other a out op Site Fetch Test Body Time La)].
destruct La as(Ix & ev & rec & Fr & Low & Gap & Stack).
destruct(indexed_case_frame a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap (conj Stack Ix) Body)as(S & Io).
split;[exact Io|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.

Theorem indexed_driver_iteration {F}(s:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>indexed_driver_live u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>lookup_handles u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->~unmodified_root a ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(~indexed_opcode_case a op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
forall x y j,reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->L x -> G y /\(enters_loop frame_guard y=true ->L y).
Proof. exact(indexed_iteration_at driver s lower bs pl rows n bo arr tx log builder msg fence first). Qed.
End Qz1310.

Module Qz1311.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dd Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Import Qz325 Qz2b2.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Definition suspended_operand_stack {F}(s:state 64 F) parent:=exists base sp cap,
gas_cell s parent 8=Word base /\ gas_cell s parent 16=Word sp /\ gas_cell s parent 232=Word cap /\
w2n sp<=w2n cap /\ 0<w2n cap<=1024 /\ scratchStart<=w2n base /\ w2n base+32*w2n cap<=w2n parent.
Lemma suspend_placed_stack {F}(s:state 64 F) parent:
placed_stack s parent ->suspended_operand_stack s parent.
Proof. intros(base & sp & cap & fp & top & A & B & C & D & E & H & J & _);exists base,sp,cap;tauto. Qed.
Lemma suspended_stack_frame {F}(s t:state 64 F) parent:
(forall i,List.In i [8;16;232] ->gas_cell t parent i=gas_cell s parent i) ->
suspended_operand_stack s parent ->suspended_operand_stack t parent.
Proof.
intros Keep (base & sp & cap & A & B & C & Rest);exists base,sp,cap;
rewrite !Keep by(cbn;auto);auto.
Qed.
Lemma parent_switch_index {F}(s:state 64 F) child rec parent previous bs pl rows n bo arr tx log builder msg fence first:
startup_stack s child rec ->w2n child<=w2n parent ->suspended_operand_stack s parent ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
let u:=switch_parent s parent previous in
startup_stack u parent previous /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(_ & _ & Empty & base0 & sp0 & cap0 & fp & top & _ & _ & _ & _ & _ & _ & _ & T & P & Low & Ord & High) Above
(base & sp & cap & A & B & C & Bounds & Cap & Floor & Roof) Ix u.
assert(Keys:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros key Ev Cur;unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- split;[unfold active_child,u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold empty_word in *;rewrite Keys by discriminate;exact Empty|].
exists base,sp,cap,fp,top;rewrite !Keys by discriminate;repeat split;try assumption;try lia.
- apply(lookup_handles_heap_words s u _ _ _ _ _ _ _ _ _ _ _ _ Ix);try reflexivity.
intros key [<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.



Import Qzf3d Qzf42 Qz1b3 Qz2e5 Qz1b4 Qz1da Qz46d Qz1b9 Qz2e2 Qze3.
End Qz1311.

Module Qz1312.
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

Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463.
Import Qz466 Qz468 Qz467 Qz462.
Import Qzf3c Qz473 Qz465 Qz3de.
Import Qz1b3 Qz1b4 Qz8f Qzd4 Qz54 Qz8c Qz325 Qz40 Qz64 Qz46d Qz471 Qz46e Qz469 Qz46f Qz1bc Qz1b9 Qz1bd Qz46c Qz81 Qz5 Qz1e Qz472 Qz489 Qz1b0 Qzc Qz10 Qz3 Qze1.
Import Qz2ee Qz3d3 Qz3df Qz3d2 Qz3d1 Qz2e2 Qz3b9 Qz1af.
Lemma finish_catch_body {F}(s t:state 64 F) exn:
code s=guest_table ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(child_catch,s)=(None,t) ->
exists err ls u rv,exn=ValWord err /\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(function_body guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\state_frame t=state_frame u.
Proof.
intros C Err Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(vs & b & ls & sh & rv & z & Args & L & Body & _ & ->).
cbn [child_catch extra.OPT_MMAP eval] in Args;rewrite Err in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:A;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(single_arg_word _ _ Shape) as [err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body || reflexivity.
Qed.
End Qz1312.

Module Qz1313.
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
Import Qz7 Qzfd Qz414 Qz9d.


Lemma return_copy_preserves_meter {F}(s t:state 64 F) ev rec tail dst src len base n:
code s=guest_table ->separated_records ev rec tail ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
w2n base+n<=w2n rec ->evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo D N Before Run a A;pose proof(proj1(placed_basic _ _ _ Geo)) as Room.
pose proof(proj1(proj2 Geo)) as Gap.
apply(copy_call_range s t dst src len base n C D N ltac:(lia) ltac:(lia) Run);right.
lia.
Qed.
End Qz1313.

Module Qz1314.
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
Import Qzfd.
Import Qz1313 Qze4 Qz1c5 Qzd1 Qz2b4 Qz7 Qz40.
Import Qz414 Qz9d.
Definition selected_output_range {F}(s:state 64 F)(floor roof:N):=exists size,
has_word s(strlit "out_size")size /\forall len,eval s(child_gas_load 128)=Some(ValWord len) ->
let copied:=N.min(w2n size)(w2n len) in copied=0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
floor<=w2n(base+off)%w /\w2n(base+off)%w+copied<=roof.
Theorem selected_copy_frame {F}(s t:state 64 F) floor roof:
code s=guest_table ->roof+32<dimword 64 ->selected_output_range s floor roof ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n a+8<=floor \/roof<=w2n a ->memory t a=memory s a.
Proof.
intros C Fit (size & Size & Window) Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & u & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");child_gas_load 128]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Mem:memory st=memory s) by exact(f_equal (@memory 64 F) Same).
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:has_word st(strlit "actual")actual) by(unfold has_word,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual=N.min(w2n size)(w2n len)) by(unfold actual;rewrite selected_nat;reflexivity).
specialize(Window len eq_refl).
rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;rewrite A in Body;cbn [ValWord word_cmp] in Body.
destruct(decide(actual=n2w 0)) as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;injection Body as <-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base & off & Base & Off & Lo & W)].
+ change(N.min(w2n size)(w2n len)=0)in Z;rewrite Z in Bound;exfalso;apply NZ;rewrite <-(n2w_w2n actual);f_equal;lia.
+ assert(Here:has_word st(strlit "out_start")off) by(unfold st,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base)) by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=guest_table) by(change(code(state_frame st)=guest_table);rewrite Fr;exact C).
pose proof(sum_of_loads st (gas_load(strlit "ev")24)(Var Local(strlit "out_start")) base off Bs Here) as Dst.
intros a I;change(memory u a=memory s a);rewrite <-Mem.
apply(Qz414.copy_call_range st u _ (gas_load(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w (w2n actual) Cs Dst);[rewrite n2w_w2n;exact A|lia|lia|exact Body|lia].
Qed.
End Qz1314.

Module Qz1315.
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
Import Qzfd Qz414 Qz9d.
Import Qz1313 Qze4 Qz1c5 Qzd1 Qz2b4 Qz7 Qz40.
Import Qz1314.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
has_word s(strlit "out_size")size /\ forall len,eval s(child_gas_load 128)=Some(ValWord len) ->
let copied:=N.min(w2n size)(w2n len) in copied=0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
w2n(base+off)%w+copied<=w2n rec.




Lemma copied_message_output {F}(s t:state 64 F) ev rec tail:
code s=guest_table ->separated_records ev rec tail ->output_window s rec ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo (size & Size & Window) Run a High.
assert(Range:selected_output_range s 0 (w2n rec)).
{ exists size;split;[exact Size|intros len Read;destruct(Window len Read)as[Z|(base & off & Base & Off & W)]];
[now left|right;exists base,off;auto 7 using N.le_0_l]. }
pose proof(proj1(placed_basic _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
exact(selected_copy_frame s t 0 (w2n rec) C ltac:(lia) Range Run a (or_intror High)).
Qed.
End Qz1315.

Module Qz1316.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dd Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Import Qz325 Qz2b2.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1 Qz2ac.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz17c Qz4a.





Import Qz127b Qz6f5 Qz1315.


Lemma empty_copy_range {F}(s:state 64 F) size (ev:word 64):
has_word s(strlit "out_size")size -> (size=n2w 0 \/eval s(child_gas_load 128)=Some(ValWord(n2w 0))) ->
selected_output_range s scratchStart(w2n ev).
Proof.
intros Size Empty;exists size;split;[exact Size|intros len Read;left].
destruct Empty as[->|E];[change(N.min 0 (w2n len)=0);apply N.min_0_l|rewrite E in Read;injection Read as <-;apply N.min_0_r].
Qed.

Import Qz48a Qz714 Qz489 Qz48c Qz494 Qz2b2 Qz492 Qz48e Qz2dd.



Import Qz5d5.
End Qz1316.

Module Qz1317.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Import Qz325 Qz2b2.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz17c Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Lemma zero_retdata_index {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr ((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Len Run.
destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(G & Keep).
destruct Fr as(FloorEv & Limit & _);change(w2n ev+280<=2965299200)in Limit.
assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;rewrite G;exact Ev|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite G;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;now rewrite G.
+ intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.
Lemma message_result_push_check p:p=failed_message_result \/p=cleanup_result ->
checked_effects(effect_function stack_effect 1)(message_result_push p)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End Qz1317.

Module Qz1318.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qzd4 Qzd2 Qz1d0 Qz8f Qzd3 Qz7 Qza1 Qz51 Qz50 Qz18 Qz12f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Lemma empty_union_state {F}(s t:state 64 F) src rv:
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s /\ globals t=globals s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply return_zero_state in Run;subst last;split;reflexivity.
Qed.
Lemma empty_return_table_state {F}(s t:state 64 F) ev child src rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "child")child ->
gas_cell s child 136=panSem.Word src ->gas_cell s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(log_loop_tail,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros C Ev Ch Src Count Apart Header Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Store & Tail).
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval s _ ev 96 Ev) Store)as Keep.
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) C).
assert(K:has_word u(strlit "child")child)by(unfold has_word;rewrite L;exact Ch).
assert(S:gas_cell u child 136=panSem.Word src)by(unfold gas_cell;rewrite Keep by exact Apart;exact Src).
assert(N:gas_cell u src 24=panSem.Word(n2w 0))by(unfold gas_cell;rewrite Keep by exact Header;exact Count).
destruct(call_then_return _ _ _ _ _ _ Tail)as(args & b & ls & sh & out & z & Args & Look & Call & End).
change(extra.OPT_MMAP(eval u)[frame_slot 136;child_gas_load 136]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval u(frame_slot 136))as[dst|]eqn:D;[|discriminate].
destruct(eval u(child_gas_load 136))as[srcv|]eqn:R;[|discriminate].
injection Args as <-;pose proof(list_field_value u _ child 136 src srcv K S R)as ->.
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>assert(B:has_word entry(strlit "src")src)by(unfold has_word;reflexivity);
pose proof(empty_union_state entry z src out B N Call)as[Same Keys] end.
apply return_zero_state in End;subst t;split;[change(globals z=globals s);rewrite Keys;exact Gl|];intros a Ne;change(memory z a=memory s a);rewrite Same;apply Keep,Ne.
Qed.
Theorem empty_collections_state {F}(s t:state 64 F) ev child logs src rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "child")child ->
gas_cell s child 88=panSem.Word logs ->gas_cell s logs 8=panSem.Word(n2w 0) ->
gas_cell s child 136=panSem.Word src ->gas_cell s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Logs Empty Src Count Apart Header Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cl & last & Read & Body & ->).
pose proof(list_field_value s _ child 88 _ _ Child Logs Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & z & N & B & ->).
set(one:=set_var(strlit "cl")(ValWord logs)s)in *.
assert(Cl:has_word one(strlit "cl")logs)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(list_field_value one _ logs 8 _ _ Cl Empty N)as ->.
destruct(returned_decl _ _ _ _ _ _ _ B)as(ptr & v & P & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i & w & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in Tail end.
assert(G:eval entry log_loop_guard=Some(ValWord(n2w 0))).
{ change(eval entry(Cmp Less (Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))).
unfold entry,one;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),w))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite evaluate_eqn in Tail;cbn[log_while evaluate_body]in Tail;rewrite G in Tail;cbn iota in Tail.
assert(Ch:has_word entry(strlit "child")child)by(unfold entry,one,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Child).
exact(empty_return_table_state entry w ev child src rv Code Ev Ch Src Count Apart Header Tail).
Qed.
End Qz1318.

Module Qz1319.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4.

Import Qz149 Qz3b9 Qz3c3 Qz50.
Import Qz483 Qz485 Qz81 Qze3.
Import Qz2c2 Qzde Qza1 Qz42 Qz55 Qz56 ProtectedGlobal Qz378 Qz9e Qz486 Qzf0.
Definition refund_prefix_state {F}(p tail:prog 64):=forall(s t:state 64 F) parent child ret,
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
w2n parent+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=guest_table /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\has_word u(strlit "child")child /\
globals t=globals last /\ globals u=globals s /\ (forall a,outside_refund parent a ->memory u a=memory s a).
Lemma adjust_prefix_state {F} i op q tail:List.In i [64;72;184;192] ->@refund_prefix_state F q tail ->
@refund_prefix_state F (Seq(adjust_slot i op)q)tail.
Proof.
intros I Next s t parent child ret C Ev Ch Room Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Rest).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite G;exact Ev).
assert(K:has_word u(strlit "child")child)by(unfold has_word;rewrite L;exact Ch).
destruct(Next u t parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Put) C) Eu K Room Rest)
as(z & last & T & Mem & Cz & Ez & Chz & Gz & Gs & Kept).
exists z,last;split;[exact T|split;[exact Mem|split;[exact Cz|split;[exact Ez|split;[exact Chz|]]]]].
split;[exact Gz|split;[now rewrite Gs,G|]].
intros a Sep;rewrite Kept by exact Sep.
destruct(stored_value _ _ _ _ Put)as(v & V);destruct(op_returns_word _ _ _ _ V)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ parent i Ev) V Put)as(_ & _ & Other).
apply Other,Sep,I.
Qed.
Lemma refund_stores_state {F} tail:@refund_prefix_state F (repay_stores tail)tail.
Proof.
do 3(apply adjust_prefix_state;[cbn;auto|]).
intros s t parent child ret C Ev Ch _ Run;exists s,t;auto 8.
Qed.
Lemma refund_region_state {F} tail:@refund_prefix_state F (repay_region tail)tail.
Proof.
intros s t parent child ret C Ev Ch Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & _ & Body & ->).
set(entry:=set_var repay_key v s)in *.
set(test:=If (Cmp Lower (frame_slot 192) repay_value)(Assign Local repay_key(frame_slot 192))panLang.Skip).
change(evaluate(Seq test (repay_stores tail),entry)=(Some(panSem.Return ret),last))in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(test,entry))as[[ex|]u]eqn:Test.
{ injection Body as -> ->;exfalso;exact(falls_through_sound test eq_refl entry _ _ Test). }
pose proof(read_only_sound _ (@no_reads_sound F) test eq_refl entry u _ C Test)as MG.
assert(Mu:memory u=memory s)by exact(f_equal fst MG).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite(f_equal snd MG : globals u=globals entry);exact Ev).
assert(ChU:has_word u(strlit "child")child).
{ unfold has_word;rewrite(framed_sound (strlit "child") test eq_refl _ _ _ Test Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ch. }
destruct(refund_stores_state tail u last parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Test) C) Eu ChU Room Body)
as(z & fin & End & Mlast & Cz & Ez & K & Gz & Gs & Keep).
exists z,fin;split;[exact End|split;[exact Mlast|split;[exact Cz|split;[exact Ez|split;[exact K|]]]]].
split;[exact Gz|split;[rewrite Gs;exact(f_equal snd MG)|]].
intros a Sep;rewrite Keep,Mu by exact Sep;reflexivity.
Qed.
End Qz1319.

Module Qz131a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4.

Import Qz149 Qz3b9 Qz3c3 Qz50.
Import Qz483 Qz485 Qz81 Qze3.
Import Qzde Qz4a Qza1 Qz378 Qz719 Qz486.
Import Qz1318 Qz1319.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->outside_refund parent a.
Proof. intros P Low i [<-|[<-|[<-|[<-|[]]]]] Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
disjoint_cells(cells(empty_collection child field handle count))(fun a=>~outside_refund parent a).
Proof.
intros Fd H Kid P a [A|A] Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem empty_child_success_state {F}(s t:state 64 F) parent child logs tab ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
has_word s(strlit "child")child ->w2n parent+280<=dimword 64 ->w2n child+280<=w2n parent ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(empty_collection child 88 logs 8)(memory s) ->holds(empty_collection child 136 tab 24)(memory s) ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ (forall a,outside_refund parent a ->a<>(parent+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Room Gap Lr Tr Logs Table Run.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite success_merge_site in Run;destruct(merge_call_cut _ _ _ _ _ Code Child Run)as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(child_return_cells _ _ _ _ _ G Kid Sep Merge)as(Gl & _ & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(Ch:has_word mid(strlit "child")child)by(unfold has_word;rewrite Lmid;exact Child).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Add & Repay).
destruct(merge_slot_effect _ _ _ _ 192 Parent Ch Add)as(ps & cs & _ & _ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Add)as(Lw & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Kw:has_word w(strlit "child")child)by(unfold has_word;rewrite Lw;exact Ch).
assert(Cmid:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ First) Code).
destruct(refund_region_state after_repayment w t parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Add) Cmid) Ew Kw Room Repay)
as(u & last & Finish & End & Cu & Eu & Ku & LastG & EntryG & Keep).
assert(Prefix:forall a,outside_refund parent a ->memory u a=memory s a).
{ intros a Out;rewrite Keep,Other,Mmid,Outside,Men;try reflexivity;try exact Out.
- intros i In;apply Out;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
- apply Out;cbn;auto. }
assert(W:writes_within(fun a=>~outside_refund parent a)(memory s)(memory u)).
{ intros a Clear;apply Prefix;destruct(classical_dec(outside_refund parent a));tauto. }
destruct(heap_frame _ _ _ _ W (collection_below_parent child 88 logs 8 parent ltac:(lia) ltac:(lia) Gap Room) Logs)as(_ & Ptr & Len).
destruct(heap_frame _ _ _ _ W (collection_below_parent child 136 tab 24 parent ltac:(lia) ltac:(lia) Gap Room) Table)as(_ & Src & Count).
destruct(empty_collections_state u last parent child logs tab ret Cu Eu Ku Ptr Len Src Count)as[Gs Last];try exact Finish;
try (intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia).
split;[now rewrite LastG,Gs,EntryG,Gw,Gmid,Gl,Gen|].
intros a Out Miss;rewrite End,Last,Prefix by assumption;reflexivity.
Qed.
End Qz131a.

Module Qz131b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Definition failed_accounting:prog 64:=Seq child_merge_call refund_if_charged.
Definition accounting_helpers:=List.map strlit ["incorporate_child_on_error";"credit_state_gas_refund";"min"].
Definition accounting_slots:list N:=[64;72;184;192].
Example accounting_footprint_check:
forallb(bound_slot_routine(member_name accounting_helpers)accounting_slots)accounting_helpers=true /\
forallb(preserves_key(strlit "ev")4)accounting_helpers=true /\
bound_frame_writes(member_name accounting_helpers)accounting_slots failed_accounting=true /\checked_writes failed_accounting=true.
Proof. vm_compute;auto. Qed.
Lemma failed_accounting_key {F}(s t:state 64 F) r key:
code s=guest_table ->evaluate(failed_accounting,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run;refine(run_keeps_key key (member_name accounting_helpers) _ (failed_accounting,s) C _ r t Run);vm_compute;reflexivity.
Qed.
Lemma failed_accounting_frame {F}(s t:state 64 F) ev r:
code s=guest_table ->active_child s ev ->evaluate(failed_accounting,s)=(r,t) ->
forall a,(forall i,List.In i accounting_slots ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros C E Run a Apart;destruct accounting_footprint_check as(Calls & Keys & Writes & Check).
assert(Sep:table_writes_separate failed_accounting s a)by(exact(bound_slots_separate _ _ _ _ _ _ C E (slot_globals_checked _ _ Keys)(bound_slot_calls_checked _ _ Calls) Writes Apart)).
exact(run_memory_cell failed_accounting s a C Sep (failed_accounting,s)(reached_root _ _) Check r t Run).
Qed.
Theorem failed_accounting_index {F}(s t:state 64 F) ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(failed_accounting,s)=(r,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (FloorEv & Limit & _) ((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(failed_accounting_frame s t ev r(proj1 M)Ev Run)as Keep.
pose proof(failed_accounting_key s t r)as All;assert(Keys:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intro k;exact(All k(proj1 M)Run)).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;apply Keys.
+ intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.

Import Qz489 Qz48e.
Lemma cleanup_step_then {F} p q(s t:state 64 F) r:
@avoids_evm_error F p ->code s=guest_table ->evaluate(Seq p q,s)=(r,t) ->
(r=None \/exists x,r=Some(Exception(strlit "EvmErr")x)) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intros Safe C Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[o|]u]eqn:P;[|eauto].
injection Run as <- <-;destruct Flow as[Bad|(exn & [= ->])];[discriminate|exfalso;exact(Safe s u exn C P)].
Qed.



Import Qz5d5 Qz1316 Qz1314 Qz1b9 Qz2e2 Qz2ac.
End Qz131b.

Module Qz131c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition retdata_copy:=discard "memcpy"[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")].
Definition retdata_length_store:prog 64:=Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 152)])(Var Local(strlit "n")).
Definition retdata_publish:=Seq retdata_length_store (panLang.Return(panLang.Const(n2w 0))).
Definition retdata_tail:=Seq retdata_copy retdata_publish.
Definition retdata_nonzero:=match function_body guestFn_set_retdata with Seq _ p=>p|_=>panLang.Skip end.
Definition retdata_capacity_test:=match retdata_nonzero with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Example retdata_tail_site:retdata_nonzero=Dec(strlit "cap")One(gas_load(strlit "ev")216)
(Dec(strlit "dst")One(gas_load(strlit "ev")144)(Seq retdata_capacity_test retdata_tail)).
Proof. reflexivity. Qed.
Example retdata_publish_quote:guest_quote statement_steps 0 retdata_publish=Some 8.
Proof. vm_compute;reflexivity. Qed.
Theorem retdata_tail_frame {F}(s t:state 64 F) ev dst len rv k:
code s=guest_table ->active_child s ev ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(retdata_tail,s)=(Some(panSem.Return rv),t) ->source_work statement_steps retdata_tail s=Some k ->
k<=51+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ gas_cell t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev D N Fit Room E W.
destruct(returned_seq_grade _ _ _ _ _ _ (fun st en v Run=>frame_statement_exit retdata_copy eq_refl st en v Run) E W)
as(u & i & j & Copy & I & Rest & J & ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy) C)as Cu.
pose proof(Qz414.copy_call_range s u (Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n")) dst (w2n len) C D ltac:(rewrite n2w_w2n;exact N) Fit Room Copy)as Bytes.
pose proof(Qz156.copy_call_fine s (Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n"))(w2n len) C ltac:(rewrite n2w_w2n;exact N) Fit None u i Copy ltac:(discriminate) I)as Price.
pose proof(guest_quote_sound statement_steps 0 retdata_publish 8 retdata_publish_quote u j Cu J)as Tail.
assert(Keys:forall key,FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intro key;exact(full_globals_sound key _ (preserves_key_sound key 3) retdata_copy ltac:(vm_compute;reflexivity) s u None C Copy). }
destruct(discard_done _ _ _ _ Copy)as(Loc & _).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & Put & End).
apply return_zero_state in End;subst t.
destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
assert(Eu:active_child u ev)by(unfold active_child;rewrite Keys;exact Ev).
assert(Nu:has_word u(strlit "n")len)by(unfold has_word;rewrite Loc;exact N).
destruct(stored_word u v _ (Var Local(strlit "n")) _ len (gas_address_eval u _ ev 152 Eu) Nu Put)as(_ & Len & Other).
split;[change(i<=4+(38+96*(w2n len/8+w2n len mod 8)))in Price;lia|].
cbn[empty_locals set_locals globals memory];split;[intro key;rewrite G;apply Keys|split;[exact Len|intros a Out Miss;rewrite Other by exact Miss;apply Bytes;exact Out]].
Qed.
End Qz131c.

Module Qz131d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Definition retdata_zero_test:exp 64:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)).
Definition retdata_grow_test:exp 64:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "n")).
Lemma skipped_test_work {F}(s:state 64 F) g yes q k:
eval s g=Some(ValWord(n2w 0)) ->source_work statement_steps q s=Some k ->
source_work statement_steps(Seq(If g yes panLang.Skip)q)s=Some(3+operand_steps g+k).
Proof.
intros G W;assert(Skip:evaluate(If g yes panLang.Skip,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. }
rewrite source_work_unfold;cbn[work_layer];rewrite Skip,G.
change(prefix_grade 1(sum_grades(Some((1+operand_steps g)+1))(work_layer statement_steps(source_work statement_steps)q s))=Some(3+operand_steps g+k)).
rewrite <-source_work_unfold,W.
change(Some(1+((1+operand_steps g+1)+k))=Some(3+operand_steps g+k));f_equal;lia.
Qed.
Theorem reused_retdata_body {F}(s t:state 64 F) ev dst cap len rv k:
code s=guest_table ->active_child s ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps(function_body guestFn_set_retdata)s=Some k ->
k<=73+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ gas_cell t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
assert(Z:eval s retdata_zero_test=Some(ValWord(n2w 0))).
{ cbn[retdata_zero_test eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
lazymatch type of E with _=>change(evaluate(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero,s)=(Some(panSem.Return rv),t))in E end.
apply(skipped_guard _ _ _ _ _ _ Z)in E.
rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & a & EC & R & ->).
rewrite Cap in EC;injection EC as <-.
set(sc:=set_var(strlit "cap")(ValWord cap)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & ED & Run & ->).
change(eval s(gas_load(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as <-.
set(sd:=set_var(strlit "dst")(ValWord dst)sc)in *.
assert(D:has_word sd(strlit "dst")dst /\has_word sd(strlit "n")len /\has_word sd(strlit "cap")cap)
by(unfold sd,sc,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as(D & N' & B).
assert(G:eval sd retdata_grow_test=Some(ValWord(n2w 0))).
{ cbn[retdata_grow_test eval];rewrite B,N';cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_ge _ _) Reuse);reflexivity. }
apply(skipped_guard _ _ retdata_grow_test _ _ _ G)in Run.
destruct(source_work_total statement_steps retdata_tail sd)as(j & J).
destruct(retdata_tail_frame sd b ev dst len rv j C Ev D N' Fit Room Run J)as(Price & Results).
split;[|exact Results].
unfold retdata_capacity_test,retdata_nonzero in Run || idtac.
let yes:=eval cbv [retdata_capacity_test retdata_nonzero function_body guestFn_set_retdata body] in retdata_capacity_test in lazymatch yes with If _ ?a _=>pose proof(skipped_test_work sd retdata_grow_test a retdata_tail j G J)as EJ end.
change(source_work statement_steps(Seq retdata_capacity_test retdata_tail)sd=Some(6+j))in EJ.
destruct(source_work_total statement_steps retdata_nonzero s)as(h & H).
assert(PriceH:h=10+(6+j)).
{ rewrite retdata_tail_site in H.
destruct(returned_decl_grade _ _ _ _ _ _ _ _ E H)as(c & x & v & EC & R1 & V & ->);rewrite Cap in EC;injection EC as <-.
destruct(returned_decl_grade _ _ _ _ _ _ _ _ R1 V)as(d & y & w & ED & R2 & W2 & ->).
change(eval s(gas_load(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as <-.
change(source_work statement_steps(Seq retdata_capacity_test retdata_tail)sd=Some w)in W2;rewrite EJ in W2;injection W2 as <-;change(5+(5+(6+j))=10+(6+j));lia. }
lazymatch type of W with _=>change(source_work statement_steps(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero)s=Some k)in W end.
lazymatch type of W with context[If _ ?yes _]=>pose proof(skipped_test_work s retdata_zero_test yes retdata_nonzero h Z H)as K end.
rewrite K in W;injection W as <-;change(6+h<=73+96*(w2n len/8+w2n len mod 8));lia.
Qed.

Import Qz492 Qz18d Qz1314.
Theorem reused_message_retdata {F}(s t:state 64 F) ev dst cap len k:
code s=guest_table ->active_child s ev ->eval s(child_gas_load 128)=Some(ValWord len) ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(message_set_retdata,s)=(None,t) ->source_work statement_steps message_set_retdata s=Some k ->
k<=82+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ gas_cell t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & pc & ls & sh & rv & z & j & Args & Look & Body & J & -> & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(child_gas_load 120))as[v|]eqn:P in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(reused_retdata_body en z ev dst cap len rv j C Ev eq_refl Cap Dst NZ Reuse Fit Room Body J)as(Price & Frame)end.
split;[change(9+j<=82+96*(w2n len/8+w2n len mod 8));lia|exact Frame].
Qed.
End Qz131d.

Module Qz131e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Definition retdata_allocate:prog 64:=panLang.Call(Some(Some(Local,strlit "dst"),None))(strlit "alloc")
[Qz1.increment(strlit "n")(n2w 8)].
Definition retdata_store i k:prog 64:=panLang.Store(gas_addr(strlit "ev")i)(Var Local k).
Definition grown_retdata_heap hp len:=heap_next hp (len+n2w 8)%w.
Theorem retdata_allocation {F}(s t:state 64 F) hp len:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")len ->w2n len+32<dimword 64 ->
evaluate(retdata_allocate,s)=(None,t) ->
let stop:=grown_retdata_heap hp len in
has_word t(strlit "dst")hp /\ has_word t(strlit "n")len /\ memory t=memory s /\
globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n heap_limit.
Proof.
intros C HP Lim Len Fit E stop;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & sh & out & u & Args & L & Call & ->).
cbn[extra.OPT_MMAP]in Args;rewrite(increment_eval s _ _ _ Len)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en u (len+n2w 8)%w out C eq_refl Call)as(base & P & Ext & Max & -> & Mem & G)end.
change(heap_ptr_at s base)in P;unfold heap_ptr_at in P,HP;rewrite HP in P;injection P as <-.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len|].
split;[exact Mem|split;[exact G|specialize(Ext Lim);rewrite frame_slot_offset in Ext by lia;unfold stop,grown_retdata_heap;lia]].
Qed.
Example retdata_grow_shape:retdata_capacity_test=If retdata_grow_test
(Seq retdata_allocate(Seq(retdata_store 144 (strlit "dst"))(retdata_store 216 (strlit "n")))) panLang.Skip.
Proof. reflexivity. Qed.
Theorem fresh_retdata_capacity {F}(s t:state 64 F) ev hp len cap:
code s=guest_table ->active_child s ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")len ->has_word s(strlit "cap")cap ->w2n cap<w2n len ->w2n len+32<dimword 64 ->
w2n ev+280<=dimword 64 ->evaluate(retdata_capacity_test,s)=(None,t) ->
let stop:=grown_retdata_heap hp len in
globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n heap_limit /\
has_word t(strlit "dst")hp /\has_word t(strlit "n")len /\ gas_cell t ev 144=Word hp /\gas_cell t ev 216=Word len /\
(forall a,a<>(ev+n2w 144)%w ->a<>(ev+n2w 216)%w ->memory t a=memory s a).
Proof.
intros C Ev HP Lim N Cap Small Fit Room E stop.
assert(G:eval s retdata_grow_test=Some(ValWord(n2w 1))).
{ cbn[retdata_grow_test eval];rewrite Cap,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_lt _ _)Small);reflexivity. }
rewrite retdata_grow_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn iota in E.
destruct(seq_done _ _ _ _ E)as(u & Alloc & Stores).
destruct(seq_done _ _ _ _ Stores)as(v & Ptr & Count).
destruct(retdata_allocation s u hp len C HP Lim N Fit Alloc)as(D & Nu & Mu & Gu & Bounds).
assert(Eu:active_child u ev)by(unfold active_child;rewrite Gu,FLOOKUP_UPDATE;exact Ev).
destruct(stored_word u v _ (Var Local(strlit "dst")) _ hp (gas_address_eval u _ ev 144 Eu) D Ptr)as(_ & P & Other).
destruct(store_keeps_bindings _ _ _ _ Ptr)as(Lv & Gv).
assert(Ev':active_child v ev)by(unfold active_child;rewrite Gv;exact Eu).
assert(Nv:has_word v(strlit "n")len)by(unfold has_word;rewrite Lv;exact Nu).
destruct(stored_word v t _ (Var Local(strlit "n")) _ len (gas_address_eval v _ ev 216 Ev') Nv Count)as(_ & S & Other').
destruct(store_keeps_bindings _ _ _ _ Count)as(Lt & Gt).
split;[now rewrite Gt,Gv,Gu|split;[exact Bounds|]].
split;[unfold has_word;rewrite Lt,Lv;exact D|split;[unfold has_word;rewrite Lt;exact Nv|]].
split;[unfold gas_cell;rewrite Other';[exact P|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|].
split;[exact S|intros a X Y;now rewrite Other',Other,Mu by assumption].
Qed.
End Qz131e.

Module Qz131f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Definition fresh_retdata_frame {F}(s t:state 64 F) ev hp len:=
let stop:=grown_retdata_heap hp len in
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s|+(strlit "heap_ptr",ValWord stop))key) /\
w2n hp+w2n len+8<=w2n stop<=w2n heap_limit /\
gas_cell t ev 144=Word hp /\gas_cell t ev 152=Word len /\gas_cell t ev 216=Word len /\
(forall a,(w2n a+8<=w2n hp \/ w2n hp+w2n len<=w2n a) ->
(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
Theorem fresh_retdata_body {F}(s t:state 64 F) ev hp len cap rv:
code s=guest_table ->active_child s ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n ev ->w2n ev+280<=dimword 64 ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->fresh_retdata_frame s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
assert(NZ:len<>n2w 0)by(intro Eq;subst len;change(w2n cap<0)in Grow;lia).
assert(Z:eval s retdata_zero_test=Some(ValWord(n2w 0)))by(cbn[retdata_zero_test eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
change(evaluate(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero,s)=(Some(panSem.Return rv),t))in E.
apply(skipped_guard _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & x & EC & R & ->);rewrite Cap in EC;injection EC as <-.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & _ & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(seq_return_after retdata_capacity_test retdata_tail entry b rv (fun a b v Run=>falls_through_sound retdata_capacity_test eq_refl a b _ Run) Body)as(u & Put & Tail).
assert(B:has_word entry(strlit "n")len /\has_word entry(strlit "cap")cap)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(fresh_retdata_capacity entry u ev hp len cap C Ev H Lim (proj1 B)(proj2 B) Grow Fit Room Put)
as(G & Bound & D & Nu & Ptr & Size & Before).
assert(Eu:active_child u ev)by(unfold active_child;rewrite G,FLOOKUP_UPDATE;exact Ev).
destruct(source_work_total statement_steps retdata_tail u)as(k & W).
destruct(retdata_tail_frame u b ev hp len rv k (eq_trans(evaluate_code_invariant _ _ _ _ Put) C) Eu D Nu Fit ltac:(pose proof(w2n_lt (grown_retdata_heap hp len));lia) Tail W)
as(_ & Keys & Len & After).
assert(Slots:forall i,List.In i [144;216] ->gas_cell b ev i=gas_cell u ev i).
{ intros i [<-|[<-|[]]];apply After;try(right;rewrite frame_slot_offset by lia;lia);intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
unfold fresh_retdata_frame;split;[intro key;cbn[set_locals globals];rewrite Keys,G;reflexivity|split;[exact Bound|]].
split;[change(gas_cell b ev 144=Word hp);rewrite Slots by(cbn;auto);exact Ptr|split;[exact Len|]].
split;[change(gas_cell b ev 216=Word len);rewrite Slots by(cbn;auto);exact Size|].
intros a Out Away;change(memory b a=memory entry a);rewrite After by(auto;apply Away;cbn;auto);apply Before;apply Away;cbn;auto.
Qed.
Theorem fresh_message_retdata {F}(s t:state 64 F) ev hp len cap:
code s=guest_table ->active_child s ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n ev ->w2n ev+280<=dimword 64 ->
eval s(child_gas_load 128)=Some(ValWord len) ->eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->
evaluate(message_set_retdata,s)=(None,t) ->fresh_retdata_frame s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & pc & ls & sh & rv & z & j & Args & Look & Run & J & -> & _).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(child_gas_load 120))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(fresh_retdata_body en z ev hp len cap rv C Ev H Lim High Room eq_refl Cap Grow Fit Run)end.
Qed.
End Qz131f.

Module Qz1320.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Lemma growing_lookup_handles {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros ((Rt & Cache & Idx) & Order) [H P Al Span BG TG D B Old].
pose proof Rt as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Top & End & _).
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
split;[split;[eapply runtime_message_frame;eassumption|apply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop Rt H P (proj1 Span) Cache Idx D B);auto]|].
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Old;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
End Qz1320.

Module Qz1321.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qz670 Qzc08 Qze99 Qze97 Qz6a5 Qz159 Qzc06 Qzd5b Qzd60 Qz8c5 Qz4f.
Open Scope N_scope.

Definition lookup_layout_cell bs tx msg (items:list table_instance) (a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/
exists r b len,List.In r items /\instance_segments r b len /\contained_word b len a.
Definition runtime_lookup_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
reusable_instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma runtime_lookup_layout_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros (H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Stop Al Span BG TG Dom Byte Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.


Lemma lookup_layout_below {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->w2n a+8<=w2n hp.
Proof.
intros(H & Al & Lim & Block & Tx & Msg & Top & End & _ & _ & _ & _ & _ & Group & _) a [B|[T|[M|(r & b & len & I & Seg & W)]]];unfold contained_word in *;try lia.
destruct(proj1(proj1 Group r I))as(Base & Width & Stride & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Limit);lia.
Qed.
End Qz1321.

Module Qz1322.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1321 Qz670.
Lemma cold_layout_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg (old++fresh) a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Member base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len;auto.
Qed.
Theorem cold_layout_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg (old++fresh) a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(cold_layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(cold_layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false (Build_record_table 8 20 24 32) a G (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(cold_layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.

Lemma lookup_layout_without_warm bs tx msg old fresh warm a:
lookup_layout_cell bs tx msg (old++fresh) a ->lookup_layout_cell bs tx msg ((old++fresh)++warm) a.
Proof. intros[H|[H|[H|(r & b & len & In & Seg & Cell)]]];[left;exact H|right;left;exact H|right;right;left;exact H|right;right;right;exists r,b,len;split;[apply in_or_app;auto|auto]]. Qed.
Lemma layout_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros Layout Member base Off Slot R Grow Dom Byte Keep.
exact(cold_layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm blk spec item Layout Member Off Slot R Grow Dom Byte (fun a In=>Keep a (lookup_layout_without_warm bs tx msg old fresh warm a In))).
Qed.
Theorem layout_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros Layout H P Grow Cache Idx Dom Byte Keep.
exact(cold_layout_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout H P Grow Cache Idx Dom Byte (fun a In=>Keep a (lookup_layout_without_warm bs tx msg old fresh warm a In))).
Qed.
End Qz1322.

Module Qz1323.
Import Qz8b7.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz1322 Qz378 Qz670.
Definition indexed_lookup_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Lemma lookup_layout_exists {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
exists hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm.
Proof. intro H;pose proof H as(((hp & old & fresh & warm & Rest) & _) & _);exists hp,old,fresh,warm;split;assumption. Qed.
Theorem indexed_lookup_layout_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
indexed_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(Layout & ((_ & Cache & Idx) & Order)) P Al Span BG TG D B Keep.
pose proof(runtime_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout P Al Span BG TG D B Keep)as New.
pose proof Layout as(H & _ & _ & _ & _ & _ & Top & End & _).
split;[exact New|split;[split;[exists stop,old,fresh,warm;exact New|exact(layout_message_indexes s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout H P (proj1 Span) Cache Idx D B Keep)]|]].
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Keep;[reflexivity|right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
Definition lookup_layout_assertion {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first hp:word 64)(old fresh warm:list table_instance):heap_assertion.
Proof.
refine {|cells:=lookup_layout_cell bs tx msg ((old++fresh)++warm);
holds:=fun m=>indexed_lookup_layout(set_memory m s)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm|}.
intros m m' Keep Layout;pose proof(proj1 Layout)as(H & Al & Lim & _).
exact(indexed_lookup_layout_frame (set_memory m s)(set_memory m' s) _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout H Al (conj(N.le_refl _)Lim) eq_refl eq_refl eq_refl eq_refl Keep).
Defined.
End Qz1323.

Module Qz1324.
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
Import Qzfd Qz414 Qz9d.
Import Qz1313 Qze4 Qz1c5 Qzd1 Qz2b4 Qz7 Qz40.
Import Qzc Qz10 Qz11 Qz2b Qzcb Qz156 Qz84.






Import Qz1bc.







Import Qz1314.



Import Qz48a Qz489 Qz2b2 Qz48c Qz494 Qz1b9 Qz167 Qz18f.
Lemma copy_false_grade {F} g p q (s:state 64 F) k m:
eval s g=Some(ValWord(n2w 0)) ->source_work statement_steps(If g p q)s=Some k ->
source_work statement_steps q s=Some m ->k=1+operand_steps g+m.
Proof.
intros G W M;rewrite source_work_unfold in W;cbn[work_layer]in W;rewrite G in W.
change(prefix_grade (statement_steps(If g p q))(work_layer statement_steps (source_work statement_steps) q s)=Some k)in W.
rewrite source_work_unfold in M;rewrite M in W;now injection W.
Qed.
End Qz1324.

Module Qz1325.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz131b Qz2b Qzc Qz10 Qz11 Qz1b3 Qz1324 Qz415 Qz712 Qz1bc Qz18d.




Definition length_guard:=Cmp Equal (Var Local(strlit "n"))(panLang.Const(n2w 0)):exp 64.
End Qz1325.

Module Qz1326.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz131d Qz2dd Qz167 Qz18f Qz1325 Qz489 Qz492 Qz18d.
Import Qz5d9 Qzf0 Qz1c5.
Lemma returned_retdata_copy_length {F}(s t:state 64 F) len:mapped s ->has_word s(strlit "n")len ->
evaluate(retdata_copy,s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "n"))=Some(ValWord len))in N;rewrite N in Args.
destruct(eval s(Var Local(strlit "dst")))as[av|]in Args;try discriminate Args;destruct(eval s(Var Local(strlit "p")))as[src|]in Args;try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in *;auto).
destruct av as[[dst]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?en)=_=>apply(memcpy_unsigned_limit en z dst len rv M);[| |exact Call]end;
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma returned_retdata_body_length {F}(s t:state 64 F) len rv:mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(decide(len=n2w 0))as[->|NZ];[change(0<=heapEnd+31);lia|].
assert(Z:eval s retdata_zero_test=Some(ValWord(n2w 0)))by(cbn[retdata_zero_test eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
change(evaluate(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero,s)=(Some(panSem.Return rv),t))in E.
apply(skipped_guard _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & a & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & _ & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(seq_return_after retdata_capacity_test retdata_tail entry b rv (fun a b v Run=>falls_through_sound retdata_capacity_test eq_refl a b _ Run) Body)as(u & Grow & Tail).
destruct(seq_return_after retdata_copy retdata_publish u b rv (frame_statement_exit retdata_copy eq_refl) Tail)as(v & Copy & _).
apply(returned_retdata_copy_length u v len (mapped_preserved _ _ _ _ Grow M));[|exact Copy].
unfold has_word;rewrite(frame_slot_sound(strlit "n")retdata_capacity_test eq_refl entry u None Grow Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Theorem returned_message_retdata_length {F}(s t:state 64 F):mapped s ->evaluate(message_set_retdata,s)=(None,t) ->
exists len,eval s(child_gas_load 128)=Some(ValWord len) /\ w2n len<=heapEnd+31.
Proof.
intros M E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & _).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(child_gas_load 120))as[v|]in Args;try discriminate Args.
destruct(eval s(child_gas_load 128))as[x|]eqn:N;try discriminate Args.
destruct(scalar_load_word _ _ _ N)as(len & ->);injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
exists len;split;[reflexivity|lazymatch type of Run with evaluate(_,?en)=_=>exact(returned_retdata_body_length en z len rv M eq_refl Run)end].
Qed.
End Qz1326.

Module Qz1327.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz131f Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.
Import Qz1323 Qz1321 Qz414 Qz378 Qzc08.
Definition owned_return_buffer {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:=
exists hp old fresh warm dst cap,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
gas_cell s ev 144=Word dst /\gas_cell s ev 216=Word cap /\ w2n dst+w2n cap<=w2n hp /\
disjoint_cells (lookup_layout_cell bs tx msg ((old++fresh)++warm)) (overlaps_bytes(w2n dst)(w2n cap)).
Theorem allocated_owned_return_buffer {F}(s t:state 64 F) ev len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Floor & Roof & _) Ev Ix Len Cap Grow Fit Run.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & Layout).
pose proof(proj1 Layout)as(H & Ah & Lim & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev H Lim Floor ltac:(lia) Len Cap Grow Fit Run)
as(Keys & Bounds & Ptr & Count & Alloc & Words).
set(stop:=grown_retdata_heap hp len)in *.
pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout))as Below.
exists stop,old,fresh,warm,hp,len;split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout);try assumption.
+ unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+ unfold stop,grown_retdata_heap,heap_next;apply aligned_align.
+ lia.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ intros a Live;specialize(Below a Live);apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Below by lia;lia].
- split;[exact Ptr|split;[exact Alloc|split;[lia|intros a Live [_ Hit];specialize(Below a Live);lia]]].
Qed.
Lemma retdata_parent_read {F}(s:state 64 F) ev i w:
mapped s ->frame_record ev ->active_child s ev ->List.In i [144;216] ->gas_cell s ev i=Word w ->
eval s(gas_load(strlit "ev")i)=Some(ValWord w).
Proof. intros M Fr Ev I Mem;apply(frame_slot_read s ev i w Ev);[apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[]]];reflexivity || lia|exact Mem]. Qed.
Theorem reused_owned_return_buffer {F}(s t:state 64 F) ev rec len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->startup_stack s ev rec ->
owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->gas_cell s ev 216=Word cap ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
startup_stack t ev rec /\ owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr (Ev & Cur & (empty & Empty) & base & sp & capacity & fp & top & A & B & C & Height & Cap & BaseFloor & End & Top & Fp & Low & Ord & High)
(hp & old & fresh & warm & dst & saved & Layout & Dst & Size & Room & Disj) Len SC NZ Reuse Fit Run.
rewrite SC in Size;injection Size as <-.
pose proof(proj1 Layout)as(H & Al & Lim & _);pose proof Fr as(Floor & Roof & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len
(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) SC)
(retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Reuse Fit ltac:(lia) Run W)as(_ & Keys & Count & Words).
assert(Cells:forall i,List.In i [8;16;232;144;216] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Words;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite ?frame_slot_offset in * by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- exists hp,old,fresh,warm,dst,cap;split;[|rewrite (Cells 144 ltac:(cbn;tauto)),(Cells 216 ltac:(cbn;tauto));tauto].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption;try apply Keys.
+ unfold heap_ptr_at;rewrite Keys;exact H.
+ lia.
+ intros a Live;apply Words.
* specialize(Disj a Live);unfold overlaps_bytes in Disj;lia.
* intro Eq;subst a;pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout) _ Live)as Below.
rewrite frame_slot_offset in Below by lia;lia.
Qed.
End Qz1327.

Module Qz1328.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz131f Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.
Theorem fresh_retdata_index {F}(s t:state 64 F) ev rec len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Floor & Roof & Al) ((Ev & Cur & (empty & Empty) & base & sp & capacity & fp & top & A & B & C & Height & Cap & BaseFloor & End & Top & Fp & Low & Ord & High) & Ix) Len Size Grow Fit Run.
pose proof Ix as (((hp & old & fresh & warm & H & AH & Lim & _) & _) & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev H Lim Floor ltac:(lia) Len Size Grow Fit Run)
as(Keys & Bounds & Ptr & Count & Alloc & Words).
set(stop:=grown_retdata_heap hp len)in *.
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i In;apply Words;[right;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys,FLOOKUP_UPDATE|split;[now rewrite Keys,FLOOKUP_UPDATE|split;[exists empty;now rewrite Keys,FLOOKUP_UPDATE|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys,!FLOOKUP_UPDATE;tauto.
- apply(growing_lookup_handles s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop Ix).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
constructor;try assumption.
+ unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+ unfold stop,grown_retdata_heap,heap_next;apply aligned_align.
+ lia.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ intros a Below;apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Below by lia;lia].
Qed.
End Qz1328.

Module Qz1329.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz131f Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.
Import Qz1323 Qz1321 Qz414 Qz378 Qzc08.
Import Qz1326 Qz1327 Qz1328 Qz1317 Qz1c5.
Definition ready_message_retdata {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
forall len cap,eval s(child_gas_load 128)=Some(ValWord len) ->gas_cell s ev 216=Word cap ->len<>n2w 0 ->
w2n len<=w2n cap ->owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first.
Theorem returning_retdata_index {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(message_set_retdata,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\
(eval s(child_gas_load 128)<>Some(ValWord(n2w 0)) ->owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros M Fr I Ready Run;destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ];[split;[exact(zero_retdata_index s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Run)|tauto]|].
destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr (proj1(proj1 I)) ltac:(cbn;auto) Capacity)as Cap.
pose proof(Ready _ _ Len Capacity NZ)as Reuse.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
- split;[exact(fresh_retdata_index s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Cap Grow Fit Run)|intro;exact(allocated_owned_return_buffer s t ev len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr (proj1(proj1 I)) (proj2 I) Len Cap Grow Fit Run)].
- specialize(Reuse Within).
destruct(reused_owned_return_buffer s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr (proj1 I) Reuse Len Capacity NZ Within Fit Run)as(Stack & Own).
split;[split;[exact Stack|destruct Own as(hp & old & fresh & warm & dst & cap' & Layout & _);exact(proj2 Layout)]|auto].
Qed.
End Qz1329.

Module Qz132a.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2bc Qz2b9 Qz2bb.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import Qz18.
Import Qz3d5 Qz2c2 Qz2bf.
Import Qz4c8 Qz4ca.
Import Qz4cb.
Import Qz4cc.
Theorem returned_buffer_fields_kept {F} (s t:state 64 F) e msg fp sp ret :
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
scratch_below t fp sp /\forall i,i<80 ->gas_cell t e i=gas_cell s e i.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;destruct(memory s (msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
pose proof(returning_bitmap_length entry z len rv Map eq_refl Call)as Fit.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next) with (globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Lu;exact En).
assert(MapU:mapped u)by exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call Map:mapped next)).
split.
- assert(Ceiling:scratch_below u fp sp)by(exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia).
exact(bitmap_tail_retains_ceiling u last fp sp ret MapU Ceiling End).
- intros i Bound;assert(Addr:w2n(e+n2w i)%w=w2n e+i)by(apply frame_slot_offset;lia).
unfold gas_cell;change(memory last (e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(proj2(frame_constructor_tail_safe u last fp e _ ret MapU Ar Eu Room ltac:(rewrite Addr;lia) End)),Other.
+ change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;lia.
+ intro Eq;apply(f_equal w2n)in Eq;rewrite Addr,frame_slot_offset in Eq by lia;lia.
Qed.
End Qz132a.

Module Qz132b.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz18.
Import Qz2ba.
Import Qz3d4 Qz4c8.
Import Qz6f5 Qz12f2 Qz132a Qz4cc Qz2c2 Qz2bf Qz127b Qz4f.
Import Parameters.
Theorem installed_buffer {F}(s t:state 64 F)e msg fm fp sp ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->has_word s(strlit "mem_mark")fm ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e<=scratchEnd ->w2n e+280<=dimword 64 ->
gas_cell s e 32=panSem.Word(n2w 0) ->evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 24=panSem.Word fp /\gas_cell t e 32=panSem.Word(n2w 0) /\gas_cell t e 40=panSem.Word(n2w 1024) /\placed_frame_buffer t e.
Proof.
intros Mapping De Sr Mark Fp Sp Floor Ord Below Roof Bounds Zero E;pose proof(proj1 Mapping)as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert (Fn:FLOOKUP guest_table (strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by (vm_compute;reflexivity).
rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (proj1 (evaluate_invariants _ _ _ _ E)) as Dt.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(frame_allocation_end en z fp sp(n2w 1024) rv C Fp Sp Ord ltac:(lia) eq_refl Call)as(-> & M & Gl & Fit & Top)end.
set(q:=heap_next fp(n2w 1024))in *;change(w2n fp+1024<=w2n q)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Bind:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "mem") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as (De0 & Sr0 & Mk & Mp).
destruct(return_after_store _ _ _ _ _ _ Body) as (v & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
destruct(stored_word entry v _ (local_arg "mem_mark") _ fm (increment_eval _ _ _ (n2w 224) De0) Mk Put) as (_ & W224 & Ov).
assert (Dev:has_word v (strlit "e") e /\ has_word v (strlit "mem") fp) by (unfold has_word;rewrite Lv;auto).
destruct Dev as (Dev & Pv).
destruct(return_after_store _ _ _ _ _ _ T1)as(w & Put24 & T2).
destruct(store_keeps_bindings _ _ _ _ Put24)as[Lw Gw].
destruct(stored_word v w _ (local_arg "mem") _ fp (increment_eval v _ _ (n2w 24) Dev) Pv Put24)as(_ & W24 & Ow).
assert(Dew:has_word w(strlit "e")e)by(unfold has_word;now rewrite Lw).
destruct(return_after_store _ _ _ _ _ _ T2)as(y & Put40 & T3).
destruct(store_keeps_bindings _ _ _ _ Put40)as[Ly Gy].
destruct(stored_word w y _ (panLang.Const(n2w 1024)) _ (n2w 1024) (increment_eval w _ _ (n2w 40) Dew) eq_refl Put40)as(_ & W40 & Oy).
assert (Keys:has_word y (strlit "e") e /\ has_word y (strlit "msg") msg) by (unfold has_word;rewrite Ly,Lw,Lv;auto).
destruct Keys as [DeY SrY].
change(evaluate(copied_header,y)=(Some(panSem.Return ret),last)) in T3;rewrite actual_header_copies in T3.
destruct(message_copies_run header_offsets after_header y last e msg ret DeY SrY T3) as (u & Lu & Gu & Mu & Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i) by(intros;apply frame_slot_offset;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n) in Eq;rewrite !Off in Eq by lia;lia).
assert(K:forall i,i=24 \/i=32 \/i=40 ->gas_cell u e i=gas_cell y e i).
{ intros i I;unfold gas_cell;rewrite Mu;apply copies_keep_other;intros d j In;cbn[header_offsets List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as <- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros [Code Dom];rewrite Finish in Ct,Dt;change(code last=code s) in Ct;change(memaddrs last=memaddrs s) in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail) as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as Ld;split;congruence. }
assert(Gu':globals u=globals s |+ (strlit "frame_mem_ptr",ValWord q))by(rewrite Gu,Gy,Gw,Gv;exact Gl).
assert(Fu:FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord q))by(rewrite Gu',FLOOKUP_UPDATE;reflexivity).
assert(Su:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gu',FLOOKUP_UPDATE;exact Sp).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Lu;exact DeY).
assert(Msg:has_word u(strlit "msg")msg)by(unfold has_word;rewrite Lu;exact SrY).
destruct(returned_buffer_fields_kept u last e msg q sp ret (Map Mapping) Eu Msg Fu Su Top Below Bounds Tail)as[(lastsp & Final & _) Saved].
subst t;change(gas_cell last e 24=panSem.Word fp /\gas_cell last e 32=panSem.Word(n2w 0) /\gas_cell last e 40=panSem.Word(n2w 1024) /\placed_frame_buffer last e).
assert(B:gas_cell last e 24=panSem.Word fp)by(rewrite Saved,K by lia;unfold gas_cell;rewrite Oy by(apply DistinctSlots;lia);exact W24).
assert(L:gas_cell last e 32=panSem.Word(n2w 0))by(rewrite Saved,K by lia;unfold gas_cell;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 32)%w=panSem.Word(n2w 0));rewrite M;exact Zero).
assert(Cap:gas_cell last e 40=panSem.Word(n2w 1024))by(rewrite Saved,K by lia;exact W40).
split;[exact B|split;[exact L|split;[exact Cap|]]].
unfold placed_frame_buffer,load_table;unfold gas_cell in B,L,Cap;rewrite B,L,Cap;exists q;change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord q) /\scratchStart<=w2n fp /\0<=1024 /\w2n fp+1024<=w2n q);repeat split;try assumption;lia.
Qed.
End Qz132b.

Module Qz132c.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d4 Qz3d6 Qz2c2.
Import Qz3d7.
Import Qz1c1 Qz1c0 Qz4c9 Qz4cc Qz4c8.
Import Qz4cd Qz132b Qz127b.
Import Parameters.
Lemma fresh_frame_zero_words {F} (s z:state 64 F) base pc ls sh value:
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->zero_words_before z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(zeroed_word_range 280 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room E).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem initialized_frame_buffer {F}(s t:state 64 F)e msg sm fm fp top ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "stack_mark")sm ->has_word s(strlit "mem_mark")fm ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n e ->frame_record e ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 24=panSem.Word fp /\gas_cell t e 32=panSem.Word(n2w 0) /\gas_cell t e 40=panSem.Word(n2w 1024) /\placed_frame_buffer t e.
Proof.
intros Map De Sr Sm Fm Fp Sp Floor Ord Below (Lo & Roof & Align) E.
pose proof(proj1 Map)as C;assert(Bounds:w2n e+280<=dimword 64)by(change(w2n e+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 4 ltac:(lia))as Fresh.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & Clean).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cv.
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\
has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "stack_mark") sm /\ has_word entry (strlit "stk") stack)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(return_after_store _ _ _ _ _ _ Stores) as (x & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lx Gx].
destruct(stored_word entry x _ (local_arg "stack_mark") _ sm (increment_eval _ _ _ (n2w 208) De0) Sm0 Put) as (_ & W208 & Ox).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct(return_after_store _ _ _ _ _ _ T1) as (y & Put8 & T2).
destruct(store_keeps_bindings _ _ _ _ Put8) as (Ly & Gy).
destruct(stored_word x y _ (local_arg "stk") _ stack (increment_eval _ _ _ (n2w 8) Ex) Sx Put8) as (_ & W8 & Oy).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct(return_after_store _ _ _ _ _ _ T2) as (w & Put232 & Tail).
destruct(store_keeps_bindings _ _ _ _ Put232) as (Lw & Gw).
destruct(stored_word y w _ (panLang.Const(n2w 32)) _ (n2w 32) (increment_eval _ _ _ (n2w 232) Ey) eq_refl Put232) as (_ & W232 & Ow).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).

assert(Mw:mapped w)by exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map)).
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Sp in Hi;injection Hi as <-;rewrite Gz,Fp in Low;injection Low as <-.
specialize(Cap Ord);change(w2n stack+1024<=w2n top)in Cap.
assert(Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
assert(Fw':FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gs,FLOOKUP_UPDATE,Gz;exact Fp).
assert(Sw':FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord stack))by(rewrite Gs,FLOOKUP_UPDATE;reflexivity).
assert(W32:gas_cell w e 32=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 32)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
apply(installed_buffer w endstate e msg fm fp stack ret Mw Ew Sw Fw Fw' Sw' Floor Avail ltac:(lia) ltac:(lia) Bounds W32 Tail).
Qed.
End Qz132c.

Module Qz132d.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d4 Qz3d6 Qz2c2.
Import Qz3d7.
Import Qz1c1 Qz1c0 Qz4c9 Qz4cc Qz4c8.
Import Qz4cd Qz132b Qz127b.
Import Parameters.
Import Qz132c.
Theorem frame_new_buffer {F}(s t:state 64 F) msg fp sp ret:
mapped s ->has_word s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\frame_record child /\w2n child+280<=w2n sp /\
gas_cell t child 24=panSem.Word fp /\gas_cell t child 32=panSem.Word(n2w 0) /\gas_cell t child 40=panSem.Word(n2w 1024) /\placed_frame_buffer t child.
Proof.
intros Map Msg Fp Sp Low Order Hi E;pose proof(proj1 Map)as C.
assert (SM:FLOOKUP guest_table (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (vm_compute;reflexivity).
assert (FM:FLOOKUP guest_table (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as
(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;rewrite <-C in SM.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ SM Sp Look M) as (Gu & Cu & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as
(vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.

rewrite <-C,<-Cu in FM;rewrite <-Gu in Fp.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ FM Fp Look' M') as (Gv & Cv & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as
(vs & pc'' & ls'' & sh'' & e & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[|discriminate Look''];injection Look'' as <- <- <-.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ M' (mapped_preserved _ _ _ _ M Map):mapped v)).
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Above & Room & -> & Mem & Globals).
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0;rewrite Gv in F0;rewrite Sp in S0;rewrite Fp in F0;injection S0 as <-;injection F0 as <-.
specialize (Room Order);change (w2n(scratch_base (n2w 280) sp)+280<=w2n sp) in Room.

set(child:=scratch_base(n2w 280)sp)in *.
assert(Fr:frame_record child).
{ split;[lia|split;[lia|unfold child,scratch_base;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align]]. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:has_word entry(strlit "e")child /\has_word entry(strlit "msg")msg /\has_word entry(strlit "stack_mark")sp /\has_word entry(strlit "mem_mark")fp)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity).
destruct Keys as(De & Sr & Sm & Fm).
assert(Gf:FLOOKUP(globals entry)(strlit "frame_mem_ptr")=Some(ValWord fp))by(change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Globals,FLOOKUP_UPDATE;change(FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gv;exact Fp).
assert(Gs:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord child))by(change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child));rewrite Globals,FLOOKUP_UPDATE;reflexivity).
exists child;split;[eapply(returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]|split;[exact Fr|split;[exact Room|]]].
exact(initialized_frame_buffer entry last'' child msg sp fp fp child ret Mz De Sr Sm Fm Gf Gs Low Above ltac:(lia) Fr Rest).
Qed.
End Qz132d.

Module Qz132e.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d8 Qz2c2.
Import Qz2b6 Qz2c4 Qz2c3 Qz2b5.
Import Qz3d9 Qzf2.
Import Qz132d Qz127b Qz6b2 ProtectedGlobal Qz6f5 Qz63.
Import Parameters.
Theorem frame_open_empty_buffer {F}(s t:state 64 F) parent kind msg ret:
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\frame_record child /\gas_cell t child 32=panSem.Word(n2w 0) /\placed_frame_buffer t child.
Proof.
intros Map (h & fp & sp & (Hp & Fp & Sp) & _ & _ & Floor & Order & Roof & _) Ev Cont K Msg E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct(frame_new_buffer entry u msg fp sp val Map eq_refl Fp Sp Floor Order Roof New)as(child & -> & Fr & Gap & B & L & Cap & Placed).
destruct(frame_new_publishes_logs entry u msg (ValWord child) Map eq_refl New)as(ch & Eq & Arena & _);injection Eq as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
assert(Gf:FLOOKUP(globals z)(strlit "frame_mem_ptr")=FLOOKUP(globals v)(strlit "frame_mem_ptr")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 4) frame_open_tail _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child;split;[exact Result|split;[exact Global|split;[exact Fr|]]].
assert(Field:forall i,i<=40 ->memory z(child+n2w i)%w=memory u(child+n2w i)%w).
{ intros i Off;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia. }
split;[change(memory z(child+n2w 32)%w=panSem.Word(n2w 0));rewrite Field by lia;exact L|].
change(placed_frame_buffer z child);unfold placed_frame_buffer,load_table in *.
destruct Placed as(f & Low & Floor' & Len & Fit);exists f;split;[rewrite Gf;exact Low|].
rewrite !Field by lia;auto.
Qed.
Theorem frame_open_buffer {F}(s t:state 64 F) parent kind msg ret:
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\frame_record child /\placed_frame_buffer t child.
Proof.
intros M A E C K Msg Run;destruct(frame_open_empty_buffer s t parent kind msg ret M A E C K Msg Run)as(child & R & Ev & Fr & _ & Buf).
exists child;auto.
Qed.
End Qz132e.

Module Qz132f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qzf5 Qz132e Qz132c Qz6b2.
Fixpoint returning_suffix (p:prog 64):prog 64:=match p with
| Seq a (panLang.Return _ as b)=>Seq a b
| Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>returning_suffix q
| _=>p end.
Fixpoint returning_prefix (p:prog 64):bool:=match p with
| Seq _ (panLang.Return _)=>true
| Seq a q=>falls_through a && returning_prefix q
| Dec _ _ _ q|DecCall _ _ _ _ q=>returning_prefix q
| _=>true end.
End Qz132f.

Module Qz1330.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d8 Qz2c2.
Import Qz2b6 Qz2c4 Qz2c3 Qz2b5.
Import Qz3d9 Qzf2.
Import Qz132d Qz127b Qz6b2 ProtectedGlobal Qz6f5 Qz63.
Import Parameters.
Import Qz132f Qz1329.


Import Qz12d3 Qzd78 Qze63.


Lemma zero_capacity_ready {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
gas_cell s ev 216=Word(n2w 0) ->ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Zero len cap _ Cap NZ Le;rewrite Zero in Cap;injection Cap as <-;change(w2n len<=0)in Le;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia. Qed.
End Qz1330.

Module Qz1331.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz131f Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.
Import Qz1323 Qz1321 Qz414 Qz378 Qzc08.
Import Qz1326 Qz1327 Qz1328 Qz1317 Qz1c5.
Import Qz415 Qz1329 Qz132f Qz1330 Qz81 Qz40 Qza1 Qz713.
Definition valid_return_buffer {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:=
gas_cell s ev 216=Word(n2w 0) \/owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first.
Lemma valid_ready {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Z|O];[now apply zero_capacity_ready|intros len cap N C NZ Fit;exact O]. Qed.
Lemma empty_retdata_capacity_body {F}(s t:state 64 F) ev rv:
active_child s ev ->has_word s(strlit "n")(n2w 0) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->gas_cell t ev 216=Word(n2w 0).
Proof.
intros Ev N E.
lazymatch type of E with evaluate(?p,s)=_=>let code:=eval cbn[function_body guestFn_set_retdata body]in p in change(evaluate(code,s)=(Some(panSem.Return rv),t))in E end.
destruct(guarded_returns s t _ clear_return_data _ rv eq_refl E)as(w & Test & Path);rewrite(zero_guard_local _ _ _ _ N Test)in Path.
change(evaluate(clear_return_data,s)=(Some(panSem.Return rv),t))in Path;rewrite clear_return_shape in Path.
destruct(return_after_store _ _ _ _ _ _ Path)as(u & U & R);destruct(return_after_store _ _ _ _ _ _ R)as(v & V & Last).
destruct(return_after_store _ _ _ _ _ _ Last)as(z & Z & End);apply return_zero_state in End;subst t.
destruct(store_keeps_bindings _ _ _ _ U)as(_ & Gu);destruct(store_keeps_bindings _ _ _ _ V)as(_ & Gv).
assert(Ev':active_child v ev)by(unfold active_child;rewrite Gv,Gu;exact Ev).
destruct(stored_word v z _ (panLang.Const(n2w 0)) _ (n2w 0)(gas_address_eval _ _ ev 216 Ev')eq_refl Z)as(_ & Cell & _);exact Cell.
Qed.
Lemma zero_result_capacity {F}(s t:state 64 F)ev:
code s=guest_table ->active_child s ev ->eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->
evaluate(message_set_retdata,s)=(None,t) ->gas_cell t ev 216=Word(n2w 0).
Proof.
intros C Ev N E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(child_gas_load 120))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(empty_retdata_capacity_body en z ev rv Ev eq_refl Run)end.
Qed.
Theorem returning_valid_buffer {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ix V E;destruct(returning_retdata_index s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ V) E)as(It & Own).
split;[exact It|destruct(classic(eval s(child_gas_load 128)=Some(ValWord(n2w 0))))as[Zero|NZ];[left;exact(zero_result_capacity _ _ ev(proj1 M)(proj1(proj1 Ix))Zero E)|right;exact(Own NZ)]].
Qed.
End Qz1331.

Module Qz1332.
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
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze6e Qze6d Qze67 Qz4c4.
Import Qzf23 Qzf24 Qzf21 Qze6f Qzde Qz68.
Import Qz1331 Qz1327 Qz1323 Qz1321 Qz12bc Qz1304 Qz670 Qze6b Qz1328 Qz1317.
Lemma valid_return_buffer_frame {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
(forall i,List.In i [144;216] ->gas_cell t ev i=gas_cell s ev i) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Z|(hp & old & fresh & warm & dst & cap & Layout & Dst & Cap & Size & Sep)] Keys Dom Byte Words Slots.
- left;rewrite Slots by(cbn;auto);exact Z.
- right;exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Slots 144 ltac:(cbn;auto)),(Slots 216 ltac:(cbn;auto));tauto].
pose proof(proj1 Layout)as(H & Al & Lim & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption.
+ unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H.
+ lia.
+ apply Keys;cbn;auto.
+ apply Keys;cbn;auto.
+ intros a Live;apply Words;pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout) a Live);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Theorem push_valid_return_buffer {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width Valid Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cells:forall addr,(w2n addr+8<=scratchStart \/ w2n ev<=w2n addr) ->away_stack_fields ev addr ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Side Away;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[destruct Side;[left|right];lia|apply Away;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct Side as[L|H].
-- exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr L).
-- exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) addr ltac:(lia) Away).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s). }
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_table_keys k In) s t _ (proj1 M) Run).
- intros addr Small;apply Cells;[auto|intros i I;apply scratch_frame_slot_disjoint;try exact Fr;destruct I as[<-|[<-|[<-|[]]]];lia].
- intros i I;apply Cells;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
+ right;destruct I as[<-|[<-|[]]];rewrite frame_slot_offset by lia;lia.
+ intros j J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.

Import Qz494 Qz48c Qz2b4 Qz1317 Qz131b Qz716 Qz7 Qz1305 Qze93 Qz492.
Lemma discard_push_valid {F}(s t:state 64 F)args ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->startup_stack s ev rec ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Valid Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz81.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
assert(Ven:valid_return_buffer en ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(valid_return_buffer_frame s en ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);intros;reflexivity. }
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
pose proof(push_valid_return_buffer en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body Logic.I)as Vz.
eapply(valid_return_buffer_frame z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
pose proof(push_valid_return_buffer en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body eq_refl)as Vz.
eapply(valid_return_buffer_frame z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
Qed.
Theorem message_result_valid_buffer {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
split.
- apply(indexed_stack_phrase_flow (message_result_push p) u t ev rec 1 r _ _ _ _ _ _ _ _ _ _ _ _ (message_result_push_check _ Q) Mu Fr Iu Push).
destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity].
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_valid u t _ ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Mu Fr (proj1 Iu) Vu);eassumption.
Qed.
End Qz1332.

Module Qz1333.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz131b Qz1332 Qz1331 Qz48a Qz1316.
Definition retdata_slot_check (offsets:list N):=forallb(fun i=>(i<?280) && negb(i=?144) && negb(i=?216))offsets.
Lemma valid_slot_frame {F}(s t:state 64 F) p r ev names offsets bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
forallb(bound_slot_routine(member_name names)offsets)names=true ->forallb(preserves_key(strlit "ev")4)names=true ->
bound_frame_writes(member_name names)offsets p=true ->checked_writes p=true ->retdata_slot_check offsets=true ->
forallb(fun k=>call_global_check k (preserves_key k 6) p)table_global_keys=true ->
evaluate(p,s)=(r,t) ->valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Low & Roof & _) Ev Valid Calls EvChecks Writes Check Off Keys Run.
change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Keep:forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a Dist;pose proof(bound_slots_separate _ _ _ _ _ _ (proj1 M) Ev (slot_globals_checked _ _ EvChecks)(bound_slot_calls_checked _ _ Calls) Writes Dist)as Sep.
exact(run_memory_cell p s a (proj1 M) Sep (p,s)(reached_root _ _) Check r t Run). }
assert(Allowed:forall i,List.In i offsets ->i<280 /\i<>144 /\i<>216).
{ intros i I;pose proof(proj1(forallb_forall _ _)Off i I)as B;repeat rewrite andb_true_iff in B;destruct B as((A & B) & C);
apply N.ltb_lt in A;apply Bool.negb_true_iff,N.eqb_neq in B,C;auto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k I;exact(full_globals_sound k _ (preserves_key_sound k 6) p (proj1(forallb_forall _ _)Keys k I) s t r (proj1 M) Run).
- intros a L;apply Keep;intros i I Eq;specialize(Allowed i I);subst a;rewrite frame_slot_offset in L by lia;lia.
- intros i I;apply Keep;intros j J Eq;specialize(Allowed j J);apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.




Corollary accounting_valid_buffer {F}(s t:state 64 F)r ev bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(failed_accounting,s)=(r,t) ->valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev V Run;apply(valid_slot_frame s t failed_accounting r ev accounting_helpers accounting_slots _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev V);try exact Run;vm_compute;reflexivity.
Qed.
End Qz1333.

Module Qz1334.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz6e7 Qz85d Qz6eb Qz85e Qz520.
Import Qz6ed Qz85f Qz864 Qz863.
Import Qz867.
Import Qzd86 Qz868.
Import Qz866 Qzdac Qz869 Qz8f.
Import Qzdad Qz89c Qzd2 Qzd4 Qz6f5 Qz11.
Definition rollback_arguments(m:repair_memory) child table_slot saved_slot passes depth owned:=
let tab:=load_table m child table_slot in let saved:=load_table m child saved_slot in
framed_rollback_run passes depth m tab saved owned.
Theorem framed_truncate_call {F}(s t:state 64 F) child ti ni passes depth owned:
mapped s ->has_word s(strlit "child")child ->rollback_arguments(memory s)child ti ni passes depth owned=true ->
evaluate(trunc_call ti ni,s)=(None,t) ->
locals t=locals s /\(forall cell,owned cell=false ->memory t cell=memory s cell) /\
exists k,source_work statement_steps (trunc_call ti ni)s=Some k /\ k<=9+rollback_function_quote passes.
Proof.
intros Map Child Checked E;pose proof(proj1 Map) as C.
set(tab:=load_table(memory s)child ti);set(saved:=load_table(memory s)child ni).
assert(T:gas_cell s child ti=Word tab) by apply loaded_word.
assert(N:gas_cell s child ni=Word saved) by apply loaded_word.
unfold trunc_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A in E;try discriminate E.
cbn [extra.OPT_MMAP] in A.
destruct (eval s (child_gas_load ti)) as [table_value|] eqn:Tv in A;try discriminate A.
destruct (eval s (child_gas_load ni)) as [saved_value|] eqn:Nv in A;try discriminate A;injection A as <-.
assert (get:forall i w v,gas_cell s child i=panSem.Word w -> eval s (child_gas_load i)=Some v -> v=ValWord w).
{ intros i w v Cell Read;change (eval s (panLang.Load One (Qz1.increment (strlit "child") (n2w i)))=Some v) in Read;cbn [eval] in Read;rewrite (increment_eval s _ _ (n2w i) Child) in Read.
cbn [ValWord is_wf_shape mem_load mem_load_f] in Read;destruct (classical_dec _) in Read;try discriminate Read.
unfold gas_cell in Cell;rewrite Cell in Read;injection Read as <-;reflexivity. }
pose proof (get _ _ _ T Tv) as ->;pose proof (get _ _ _ N Nv) as ->.
assert (Fn:FLOOKUP guest_table (strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(function_body guestFn_htab_truncate,One))) by (vm_compute;reflexivity).
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in E;try discriminate E.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct (clock s=?0) eqn:Clock in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context [evaluate(_,?st)]=>set (entry:=st) in E end.
lazymatch type of E with context [evaluate(?p,entry)]=>destruct (evaluate(p,entry)) as [[r|] u] eqn:B in E end;try discriminate E.
destruct r;try discriminate E;destruct (negb _) in E;try discriminate E;injection E as <-.
destruct(source_work_total statement_steps (function_body guestFn_htab_truncate)entry) as(k & Work).
destruct(framed_rollback_function entry u tab saved passes depth owned v k Map eq_refl eq_refl Checked B Work) as(Paid & Frame).
split;[reflexivity|split;[exact Frame|exists(9+k);split;[|lia]]].
rewrite source_work_unfold;unfold trunc_call;cbn [work_layer];unfold call_work;cbn [extra.OPT_MMAP];rewrite Tv,Nv;cbn [option.OPTION_BIND Basics.compose];rewrite L,Clock;fold entry;rewrite B.
change(prefix_grade 9(sum_grades(source_work statement_steps(function_body guestFn_htab_truncate)entry)(Some 0))=Some(9+k)).
rewrite Work;change(Some(9+(k+0))=Some(9+k));rewrite N.add_0_r;reflexivity.
Qed.
End Qz1334.

Module Qz1335.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz6e7 Qz85d Qz6eb Qz85e Qz520.
Import Qz6ed Qz85f Qz864 Qz863.
Import Qz867.
Import Qzd86 Qz868.
Import Qz866 Qzdac Qz869 Qz8f.
Import Qzdad Qz89c Qzd2 Qzd4 Qz6f5 Qz11.
Import Qz1334.
Definition child_rollback_quote a b:=22+rollback_function_quote a+rollback_function_quote b.
Lemma compose_normal_work {F}(s u:state 64 F)p q a b:evaluate(p,s)=(None,u) ->
source_work statement_steps p s=Some a ->source_work statement_steps q u=Some b ->
source_work statement_steps(Seq p q)s=Some(1+(a+b)).
Proof. intros Run A B;rewrite source_work_unfold;cbn [work_layer];rewrite Run,<-!source_work_unfold,A,B;reflexivity. Qed.
Theorem framed_child_rollback {F}(s t:state 64 F)child a da b db account storage ret:
mapped s ->has_word s(strlit "child")child ->rollback_arguments(memory s)child 168 264 a da account=true ->
(forall m:repair_memory,(forall cell,account cell=false ->m cell=memory s cell) ->
rollback_arguments m child 176 272 b db storage=true) ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
(exists k,source_work statement_steps(function_body guestFn_rollback_child_access)s=Some k /\ k<=child_rollback_quote a b) /\
forall cell,account cell=false ->storage cell=false ->memory t cell=memory s cell.
Proof.
intros Map Ch A B E;set(tail:=Seq(trunc_call 176 272)(panLang.Return(panLang.Const(n2w 0)))).
destruct(seq_return_after(trunc_call 168 264)tail s t ret (frame_statement_exit (trunc_call 168 264) eq_refl) E) as(u & Acc & Next).
destruct(framed_truncate_call s u child 168 264 a da account Map Ch A Acc) as(Loc & Frame & k1 & W1 & P1).
assert(Ch':has_word u(strlit "child")child) by(unfold has_word;rewrite Loc;exact Ch).
destruct(seq_return_after(trunc_call 176 272)(panLang.Return(panLang.Const(n2w 0))) u t ret (frame_statement_exit (trunc_call 176 272) eq_refl) Next) as(v & Stor & End).
destruct(framed_truncate_call u v child 176 272 b db storage (mapped_preserved _ _ _ _ Acc Map) Ch' (B _ Frame) Stor) as(_ & Frame' & k2 & W2 & P2).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
split.
- exists(1+(k1+(1+(k2+2))));split.
+ change(source_work statement_steps(Seq(trunc_call 168 264)tail)s=Some(1+(k1+(1+(k2+2)))));apply(compose_normal_work s u _ _ _ _ Acc W1).
apply(compose_normal_work u v _ _ _ _ Stor W2);rewrite source_work_unfold;reflexivity.
+ unfold child_rollback_quote;lia.
- intros cell Ac St;change(memory v cell=memory s cell);rewrite Frame' by exact St;exact(Frame cell Ac).
Qed.
Lemma untouched_storage_snapshot m child account:
let tab:=load_table m child 176 in let saved:=load_table m child 272 in
account(child+n2w 176)%w=false ->account(child+n2w 272)%w=false ->account(tab+n2w 24)%w=false ->
w2n(load_table m tab 24)<=w2n saved ->
forall m':repair_memory,(forall cell,account cell=false ->m' cell=m cell) ->
rollback_arguments m' child 176 272 O O (fun _=>false)=true.
Proof.
intros tab saved AT AS AC Range other Frame;unfold rollback_arguments;cbn [framed_rollback_run].
assert(T:load_table other child 176=tab) by(unfold tab,load_table;rewrite Frame by exact AT;reflexivity).
assert(Sv:load_table other child 272=saved) by(unfold saved,load_table;rewrite Frame by exact AS;reflexivity).
assert(C:load_table other tab 24=load_table m tab 24) by(unfold load_table;rewrite Frame by exact AC;reflexivity).
rewrite T,Sv,C;apply N.leb_le in Range;rewrite Range;reflexivity.
Qed.
End Qz1335.

Module Qz1336.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz6e7 Qz85d Qz6eb Qz85e Qz520.
Import Qz6ed Qz85f Qz864 Qz863.
Import Qz867.
Import Qzd86 Qz868.
Import Qz866 Qzdac Qz869 Qz8f.
Import Qzdad Qz89c Qzd2 Qzd4 Qz6f5 Qz11.
Import Qz1334.
Import Qz1335 Qz2b5 Qz17c Qz48c.
Definition snapshot_covers (m:repair_memory) child ti ni :=
w2n(load_table m (load_table m child ti) 24)<=w2n(load_table m child ni).
Lemma unchanged_rollback_arguments m child ti ni :
snapshot_covers m child ti ni -> rollback_arguments m child ti ni O O (fun _=>false)=true.
Proof.
unfold snapshot_covers,rollback_arguments;cbn[framed_rollback_run].
intro H;apply N.leb_le in H;now rewrite H.
Qed.
Lemma rollback_call_globals {F}(s t:state 64 F) r key:
code s=guest_table ->evaluate(rollback_child_call,s)=(r,t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
apply(full_globals_sound key _ (preserves_key_sound key 12) rollback_child_call).
vm_compute;reflexivity.
Qed.
Theorem unchanged_child_rollback {F}(s t:state 64 F) child ret:
mapped s ->has_word s(strlit "child")child ->
snapshot_covers(memory s)child 168 264 ->snapshot_covers(memory s)child 176 272 ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
(exists k,source_work statement_steps(function_body guestFn_rollback_child_access)s=Some k /\ k<=52) /\
(forall cell,memory t cell=memory s cell).
Proof.
intros M Ch Ac St E.
destruct(framed_child_rollback s t child O O O O (fun _=>false)(fun _=>false) ret M Ch
(unchanged_rollback_arguments _ _ _ _ Ac)
(untouched_storage_snapshot _ _ (fun _=>false) eq_refl eq_refl eq_refl St) E)as(Work & Frame).
split;[exact Work|intro cell;exact(Frame cell eq_refl eq_refl)].
Qed.

Import Qz18d.
Theorem unchanged_child_rollback_call {F}(s t:state 64 F) child k:
mapped s ->has_word s(strlit "child")child ->
snapshot_covers(memory s)child 168 264 ->snapshot_covers(memory s)child 176 272 ->
evaluate(rollback_child_call,s)=(None,t) ->source_work statement_steps rollback_child_call s=Some k ->
k<=54 /\ (forall cell,memory t cell=memory s cell) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ch Ac St E W.
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & body & ls & sh & rv & z & j & A & L & Run & J & -> & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(unchanged_child_rollback entry z child rv M eq_refl Ac St Run)as((g & G & Bound) & Frame)end.
lazymatch type of G with ?expr=Some g=>change(expr=Some j)in J end;rewrite J in G;injection G as <-.
split;[change(2+j<=54);lia|split;[exact Frame|intro key;exact(rollback_call_globals _ _ _ key(proj1 M)E)]].
Qed.

Import Qz1305 Qz1303 Qz8b1 Qzd1 Qz50.
Theorem unchanged_rollback_index {F}(s t:state 64 F) child ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->
snapshot_covers(memory s)child 168 264 ->snapshot_covers(memory s)child 176 272 ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(rollback_child_call,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch Ac St ((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) E.
destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct(unchanged_child_rollback_call s t child k M Ch Ac St E W)as(_ & Cells & Keys).
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;unfold gas_cell in *;rewrite !Cells,!Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);auto.
Qed.
End Qz1336.

Module Qz1337.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz131a Qz719 Qz378 Qz18d Qz486.
Theorem empty_success_call_index {F}(s t:state 64 F) child ev rec logs tab bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record ev ->w2n child+280<=w2n ev ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(empty_collection child 88 logs 8)(memory s) ->holds(empty_collection child 136 tab 24)(memory s) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch (FloorEv & Limit & _) Gap LogFit TabFit Logs Table
((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(empty_child_success_state en z ev child logs tab rv (proj1 M) Ev eq_refl ltac:(lia) Gap LogFit TabFit Logs Table Call)as(G & Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,outside_refund ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;
destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;now rewrite Keys.
+ intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;
try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.
End Qz1337.

Module Qz1338.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4.
Import Qz1337 Qz1336 Qz131b Qz1317 Qz48a Qz378 Qz719 Qz1314 Qz1316.
Definition unchanged_access_tables {F}(s:state 64 F) child:=
snapshot_covers(memory s)child 168 264 /\ snapshot_covers(memory s)child 176 272.
Definition empty_merge_collections {F}(s:state 64 F) (child parent:word 64):=
w2n child+280<=w2n parent /\ exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(empty_collection child 88 logs 8)(memory s) /\holds(empty_collection child 136 tab 24)(memory s).
End Qz1338.

Module Qz1339.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz131a Qz719 Qz378 Qz18d Qz486.
Import Qz1333 Qz1331 Qz1332 Qz1336 Qz1338.
Lemma unchanged_rollback_valid {F}(s t:state 64 F) ev child bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->unchanged_access_tables s child ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(rollback_child_call,s)=(None,t) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch (Ac & St) V Run;destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct(unchanged_child_rollback_call s t child k M Ch Ac St Run W)as(_ & Cells & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);auto;intros;apply Cells.
Qed.
Lemma empty_success_valid {F}(s t:state 64 F) ev child bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "child")child ->empty_merge_collections s child ev ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(incorporate_success_call,s)=(None,t) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (FloorEv & Limit & _) Ev Ch (Gap & logs & tab & LogFit & TabFit & Logs & Table) V Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(empty_child_success_state en z ev child logs tab rv (proj1 M) Ev eq_refl ltac:(lia) Gap LogFit TabFit Logs Table Call)as(G & Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,outside_refund ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);try assumption.
- intros;now rewrite Keys.
- intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
- intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz1339.

Module Qz133a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.
Import Qz1323 Qz1321 Qz414 Qz378 Qzc08.
Import Qz1327 Qz1328 Qz1317 Qz1c5.
Import Qz415 Qz132f Qz1330 Qz81 Qz40 Qza1 Qz713.
Import Qz1331 Qz12c1 Qz127b Qz1326 Qz131f Qz1329 Qz131d.
Lemma returning_retdata_memory_fields {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr (Stack & Ix) Valid Run;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,buffer_offset i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i [->|[->| ->]];apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,buffer_offset i ->forall j,List.In j [144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i [->|[->| ->]] j [<-|[<-|[<-|[]]]] E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
lazymatch goal with |- ?goal=>assert(Enough:(FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") /\(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i)) ->goal)end.
{ intros(Key & Fields);exact(conj Fields(buffer_fields_transfer s t ev Key Fields)). }
apply Enough;destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(Gl & Keep);split;[now rewrite Gl|intros i I;apply Keep;exact(Away i I)].
- destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct Ix as(((hp & old & fresh & warm & Ptr & Al & Hi & _) & _) & _).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(Keys & Span & _ & _ & _ & Keep).
split;[rewrite Keys,FLOOKUP_UPDATE;reflexivity|].
intros i I;apply Keep;[right;rewrite(Off i I);change(w2n heap_limit)with scratchStart in Span;lia|exact(Away i I)].
+ destruct(valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp & old & fresh & warm & dst & cap' & Layout & Dst & Cap' & Bound & _).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len Cap (retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Within Fit ltac:(pose proof(w2n_lt hp);lia) Run W)as(_ & Keys & _ & Keep).
split;[apply Keys|intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]].
Qed.
End Qz133a.

Module Qz133b.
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
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze6e Qze6d Qze67 Qz4c4.
Import Qzf23 Qzf24 Qzf21 Qze6f Qzde Qz68.
Import Qz55 Qz149 Qz3d2 Qze68 Qz127b Qze73 Qz6f5 Qze72.
Import Qz494 Qz48c Qz2b4 Qz1317 Qz131b Qz716 Qz7 Qz1305 Qze93 Qz492.
Import Qze6b Qz12c1 Qz133a Qz1332 Qz1331.
Lemma push_memory_fields {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,buffer_offset i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold buffer_offset in I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,buffer_offset i ->away_stack_fields ev(ev+n2w i)%w).
{ intros i I j [<-|[<-|[<-|[]]]] E;unfold buffer_offset in I;apply offset_equal in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Key:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 6) (function_body guestFn_stack_push) _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
enough(Fields:forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i)by exact(conj Fields(buffer_fields_transfer s t ev Key Fields)).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold gas_cell;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) _ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_memory_fields {F}(s t:state 64 F)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz81.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_memory_fields en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_memory_fields en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Theorem message_result_memory_fields {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_retdata_memory_fields s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(SetFields & SetBuffer).
enough(Pushed:(forall i,buffer_offset i ->gas_cell t ev i=gas_cell u ev i) /\(placed_frame_buffer u ev ->placed_frame_buffer t ev)).
{ destruct Pushed as(Fields & Pl);split;[intros i Off;rewrite(Fields i Off);apply SetFields;exact Off|auto]. }
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_memory_fields u t _ ev rec r Mu Fr (proj1 Iu));eassumption.
Qed.
End Qz133b.

Module Qz133c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf46 Qz1b4 Qz8b1 Qzf Qzf52 Qzf28 Qze6a Qzf26 Qzf51 Qzf21.
Section ActiveDriver.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Definition active_warm_driver(s:state 64 F):Prop:=exists ev rec a b,
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma active_warm_frame(s t:state 64 F):state_frame t=state_frame s ->active_warm_driver s ->active_warm_driver t.
Proof.
intros Eq(ev & rec & a & b & Fr & Lo & Gap & L);exists ev,rec,a,b;
exact(conj Fr(conj Lo(conj Gap(linked_frame_transfer s t ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)))).
Qed.
Lemma active_warm_rows(s:state 64 F)child:active_child s child ->active_warm_driver s ->nested_child_rows s child.
Proof.
intros Active(ev & rec & a & b & Fr & Lo & Gap & Stack & Tables & (hp & Rows) & Links).
pose proof(proj1 Stack)as E;unfold active_child in E,Active;rewrite Active in E;injection E as <-.
exists hp,a,b;split;[destruct Fr as(_ & Max & _);change(w2n child+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia|exact Rows].
Qed.
Definition warm_dispatch_case (s:state 64 F)(op:word 8):Prop:=linked_opcode_case s op \/opcode_effect_check stack_effect 3(w2w op)=true.


End ActiveDriver.
End Qz133c.

Module Qz133d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3d Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qzf46 Qz12d4 Qz12d2 Qze70 Qz8c.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qzf26 Qz895 Qzf3b Qzf39 Qzf21.
Section Combined.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first).
Definition warm_buffer_live (x:state 64 F):=W x /\active_buffered_frame x.
Lemma warm_buffer_frame (x y:state 64 F):state_frame y=state_frame x ->warm_buffer_live x ->warm_buffer_live y.
Proof.
intros E (A & B);exact(conj(active_warm_frame bs pl rows n bo arr tx log builder msg fence first x y E A)
(active_buffer_transfer x y E B)).
Qed.


End Combined.
End Qz133d.

Module Qz133e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf44 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qzf46 Qz12d4 Qz12d2 Qze70 Qz8c.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qzf26 Qz895 Qzf3b Qzf39 Qzf21.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation WB := (@warm_buffer_live F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 F=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).
Definition joint_live (x:state 64 F):=Ix x /\WB x.
Lemma joint_frame (x y:state 64 F):state_frame y=state_frame x ->joint_live x ->joint_live y.
Proof.
intros E (I & B);split;[exact(indexed_handles_frame x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|
exact(warm_buffer_frame bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.


End Joint.
End Qz133e.

Module Qz133f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz3 Qz1 Qz18 Qz81 Qz2ac Qzdab Qz7 Qz14a Qzdb0 Qzdaa Qzdb1 Qzdb2 Qzd87 Qz6f5 Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzd4 Qz159 Qz8c Qz11 Qzd2 Qz18d Qz167 Qzf0 Qzde Qzc Qz10 Qz1c Qz89c Qz869 Qz161 Qz508 Qz162.
Import Qzeba Qzebc Qzeed Qzef3 Qzef2 Qze9a Qzc08 Qze99 Qze96 Qz15e Qz152 Qz54.
Import Qzef4 Qze9b Qze97 Qz670 Qzc06 Qz4a Qz189 Qzd5b Qzdb3.
Definition paired_access_quote (m:word_heap)child:=
52+8268*access_count_delta m child 168 264+19788*access_count_delta m child 176 272.
Theorem priced_paired_rollback_writes {F}(s t:state 64 F)child hp account storage ret k:
mapped s ->has_word s(strlit "child")child ->w2n hp<=w2n child ->w2n child+280<=dimword 64 ->
table_address account=load_table(memory s)child 168 ->table_address storage=load_table(memory s)child 176 ->
table_bytes account=20 ->table_bytes storage=52 ->truncate_row s hp account ->truncate_row s hp storage ->
apart_from(instance_segments storage)account ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps(function_body guestFn_rollback_child_access)s=Some k ->
k<=paired_access_quote(memory s)child /\truncate_row t hp account /\truncate_row t hp storage /\writes_within(fun addr=>instance_cell account addr \/instance_cell storage addr)(memory s)(memory t).
Proof.
intros M Ch Floor Room Ac St A20 S52 AR SR Away Run W.
destruct(returned_seq_grade (trunc_call 168 264) _ s t ret k (frame_statement_exit (trunc_call 168 264) eq_refl) Run W)
as(mid & j & h & A & J & Rest & H & ->).
destruct(returned_seq_grade (trunc_call 176 272) _ mid t ret h (frame_statement_exit (trunc_call 176 272) eq_refl) Rest H)
as(last & l & i & B & L & End & I & ->).
destruct(priced_truncate_call s mid child 168 264 hp account 8234 j M Ch Ac AR ltac:(rewrite A20;reflexivity) ltac:(rewrite A20;vm_compute;reflexivity) A J)as(Loc & AM & Write & AC).
pose proof(proj1(evaluate_invariants _ _ _ _ A))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))as Byte.
pose proof(truncate_row_apart s mid hp account storage SR Away Dom Byte Write)as SM.
assert(Child:has_word mid(strlit "child")child)by(unfold has_word;rewrite Loc;exact Ch).
assert(High:forall a,w2n hp<=w2n a ->memory mid a=memory s a).
{ intros a Above;apply Write;intros(b & len & Seg & Lo & Hi);destruct AR as((Base & Width & Wide & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);lia. }
assert(Slots:forall f,f=176 \/f=272 ->load_table(memory mid)child f=load_table(memory s)child f).
{ intros f Fld;unfold load_table;rewrite High;[reflexivity|rewrite frame_slot_offset by(destruct Fld as[->| ->];lia);lia]. }
assert(StM:table_address storage=load_table(memory mid)child 176)by(rewrite Slots by auto;exact St).
destruct(priced_truncate_call mid last child 176 272 hp storage 19754 l (mapped_preserved _ _ _ _ A M) Child StM SM ltac:(rewrite S52;reflexivity) ltac:(rewrite S52;vm_compute;reflexivity) B L)as(_ & SL & Write2 & SC).
assert(Count:load_table(memory mid)(table_address storage)24=load_table(memory s)(table_address storage)24).
{ unfold load_table;f_equal;apply Write;apply(apart_cell account(table_address storage)88).
- intros c n d len [-> ->] Seg;apply(Away _ _ _ _ (or_introl(conj eq_refl eq_refl))Seg).
- destruct SR as((_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & free & Layout & _) & _).
destruct Layout as((Lo & NR & OR) & _);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes(table_arrays_at storage)));lia);lia. }
assert(Delta:access_count_delta(memory mid)child 176 272=access_count_delta(memory s)child 176 272).
{ unfold access_count_delta;rewrite <-StM,<-St,Count,Slots by auto;reflexivity. }
pose proof(truncate_row_apart mid last hp storage account AM (apart_instances _ _ Away)(proj1(evaluate_invariants _ _ _ _ B))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B))))Write2)as AL.
rewrite source_work_unfold in I;injection I as <-.
split.
- change(1+(j+(1+(l+2)))<=paired_access_quote(memory s)child);unfold paired_access_quote;rewrite Delta in SC;lia.
- rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate].
split;[apply(truncate_row_data last _ hp account);[reflexivity|reflexivity|reflexivity|exact AL]|split;[apply(truncate_row_data last _ hp storage);[reflexivity|reflexivity|reflexivity|exact SL]|intros addr Outside;change(memory last addr=memory s addr);rewrite Write2 by tauto;apply Write;tauto]].
Qed.
End Qz133f.

Module Qz1340.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz3 Qz1 Qz18 Qz81 Qz2ac Qzdab Qz7 Qz14a Qzdb0 Qzdaa Qzdb1 Qzdb2 Qzd87 Qz6f5 Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzd4 Qz159 Qz8c Qz11 Qzd2 Qz18d Qz167 Qzf0 Qzde Qzc Qz10 Qz1c Qz89c Qz869 Qz161 Qz508 Qz162.
Import Qzeba Qzebc Qzeed Qzef3 Qzef2 Qze9a Qzc08 Qze99 Qze96 Qz15e Qz152 Qz54.
Import Qzef4 Qze9b Qze97 Qz670 Qzc06 Qz4a Qz189 Qzd5b Qzdb3.
Import Qz133f Qz48c Qz1336 Qze93 Qz8b1 Qze6f.
Import finite_map.
Lemma changed_rollback_call {F}(s t:state 64 F)child hp account storage k:
mapped s ->has_word s(strlit "child")child ->w2n hp<=w2n child ->w2n child+280<=dimword 64 ->
table_address account=load_table(memory s)child 168 ->table_address storage=load_table(memory s)child 176 ->
table_bytes account=20 ->table_bytes storage=52 ->truncate_row s hp account ->truncate_row s hp storage ->
apart_from(instance_segments storage)account ->evaluate(rollback_child_call,s)=(None,t) ->source_work statement_steps rollback_child_call s=Some k ->
k<=2+paired_access_quote(memory s)child /\truncate_row t hp account /\truncate_row t hp storage /\
writes_within(fun a=>instance_cell account a \/instance_cell storage a)(memory s)(memory t).
Proof.
intros M Ch Floor Room Ac St A20 S52 AR SR Away E W.
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & body & ls & sh & rv & z & j & A & L & Run & J & -> & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(priced_paired_rollback_writes en z child hp account storage rv j M eq_refl Floor Room Ac St A20 S52 (truncate_row_data s en hp account eq_refl eq_refl eq_refl AR) (truncate_row_data s en hp storage eq_refl eq_refl eq_refl SR) Away Run J)as(Price & AT & ST & Write)end.
change(j<=paired_access_quote(memory s)child)in Price.
split;[change(2+j<=2+paired_access_quote(memory s)child);lia|].
split;[apply(truncate_row_data z _ hp _);[reflexivity|reflexivity|reflexivity|exact AT]|split;[apply(truncate_row_data z _ hp _);[reflexivity|reflexivity|reflexivity|exact ST]|exact Write]].
Qed.
Lemma truncate_cells_below {F}(s:state 64 F)hp row:
truncate_row s hp row ->forall a,instance_cell row a ->w2n a+8<=w2n hp.
Proof.
intros((Base & Width & Wide & Rep) & _) a (b & len & Seg & Lo & Hi).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Bound);lia.
Qed.
End Qz1340.

Module Qz1341.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qze9a Qze97 Qze99 Qze98 Qze96 Qz378.
Import Qze9b Qzef3 Qzeed Qzebc Qz133f Qz48c Qzc Qz10.
Lemma distinct_row_address rows r q:
List.NoDup(map table_address rows) ->List.In r rows ->List.In q rows ->r<>q ->table_address r<>table_address q.
Proof.
induction rows as[|x xs IH];intros Unique R Q Ne Eq;[contradiction|].
inversion Unique as[|? ? Fresh Tail];subst.
destruct R as[<-|R],Q as[Q|Q].
- congruence.
- apply Fresh;rewrite Eq;now apply in_map.
- subst q;apply Fresh;rewrite <-Eq;now apply in_map.
- exact(IH Tail R Q Ne Eq).
Qed.
Theorem rollback_group_frame {F}(s t:state 64 F) hp owns rows account storage:
reusable_instance_group s hp owns rows ->List.NoDup(map table_address rows) ->
List.In account rows ->List.In storage rows ->
memaddrs t=memaddrs s ->be t=be s ->
writes_within(fun a=>instance_cell account a \/instance_cell storage a)(memory s)(memory t) ->
truncate_row t hp account ->truncate_row t hp storage ->
reusable_instance_group t hp owns rows /\forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros(Ready & Pairs) Unique A S Dom Byte Write AT ST.
assert(Outside:forall r q,List.In r rows ->List.In q rows ->r<>q ->
forall b n addr,instance_segments q b n ->contained_word b n addr ->~instance_cell r addr).
{ intros r q R Q Diff b n addr Seg Cell;apply(apart_cell r b n addr);[|exact Cell].
intros c k d l [-> ->] D;exact(Pairs r q R Q (distinct_row_address rows r q Unique R Q Diff)b n d l Seg D). }
split.
- split;[|exact Pairs];intros q Q;destruct(Ready q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
destruct(classical_dec(q=account))as[->|NA];[exact(proj1 AT)|].
destruct(classical_dec(q=storage))as[->|NS];[exact(proj1 ST)|].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes q)_ Rep (N.le_refl _) Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Write;intros[W|W];[exact(Outside account q A Q ltac:(congruence) b n a Seg Cell W)|exact(Outside storage q S Q ltac:(congruence) b n a Seg Cell W)].
- intros b n a Owned Cell;apply Write;intros[W|W].
+ revert W;apply(apart_cell account b n a);[intros c k d l [-> ->] D;exact(proj2(Ready account A)b n d l Owned D)|exact Cell].
+ revert W;apply(apart_cell storage b n a);[intros c k d l [-> ->] D;exact(proj2(Ready storage S)b n d l Owned D)|exact Cell].
Qed.
End Qz1341.

Module Qz1342.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Lemma distinct_parts (cold warm:list table_instance) r q:
List.NoDup(map table_address(cold++warm)) ->List.In r cold ->List.In q warm ->table_address r<>table_address q.
Proof.
induction cold as[|x xs IH];intros ND R Q Eq;[contradiction|].
inversion ND as[|? ? Fresh Tail];subst.
destruct R as[<-|R];[apply Fresh;rewrite Eq;apply in_map;apply in_or_app;auto|exact(IH Tail R Q Eq)].
Qed.
Definition owned_rollback_layout {F}(s:state 64 F)(bs tx msg fence first hp:word 64) old fresh warm (owns:word 64->N->Prop):=
heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
reusable_instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Theorem rollback_owned_layout {F}(s t:state 64 F)bs tx msg fence first hp old fresh account storage owns:
owned_rollback_layout s bs tx msg fence first hp old fresh [account;storage] owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
writes_within(fun a=>instance_cell account a \/instance_cell storage a)(memory s)(memory t) ->
truncate_row t hp account ->truncate_row t hp storage ->
owned_rollback_layout t bs tx msg fence first hp old fresh [account;storage] owns /\
(forall a,lookup_layout_cell bs tx msg (old++fresh)a ->memory t a=memory s a).
Proof.
intros (H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) BsR TxR MsgR Keys Dom Byte Writes AT ST.

assert(A:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;now left).
assert(S:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;right;now left).
destruct(rollback_group_frame s t hp owns _ account storage Group Unique A S Dom Byte Writes AT ST)as(Kept & W).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact H).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }

split.
- split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(Keys (strlit "bs"));exact Bs|split;[rewrite(Keys (strlit "ts"));exact Ts|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
* split.
-- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
-- exact(conj Kept(conj Unique Bounds)).
- intros a [B|[T|[Msg|(q & b & len & Q & Seg & Cell)]]].
+ exact(proj2 Bframe a B).
+ exact(proj2 Tframe a T).
+ exact(proj2 Mframe a Msg).
+ assert(I:List.In q((old++fresh)++[account;storage]))by(apply in_or_app;auto).
assert(Sep:forall r,List.In r [account;storage] ->~instance_cell r a).
{ intros r R;apply(apart_cell r b len a);[|exact Cell].
intros c k d l [-> ->] D;apply(proj2 Group r q);try assumption.
- apply in_or_app;auto.
- intros Eq;exact(distinct_parts _ _ q r Unique Q R (eq_sym Eq)).
}
apply Writes;intros[In|In];[exact(Sep account (or_introl eq_refl)In)|exact(Sep storage (or_intror(or_introl eq_refl))In)].
Qed.

Theorem rollback_lookup_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh [account;storage] ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
writes_within(fun a=>instance_cell account a \/instance_cell storage a)(memory s)(memory t) ->
truncate_row t hp account ->truncate_row t hp storage ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp old fresh [account;storage] /\
(forall a,lookup_layout_cell bs tx msg (old++fresh)a ->memory t a=memory s a).
Proof.
intros Layout;refine(rollback_owned_layout s t bs tx msg fence first hp old fresh account storage
(message_table_regions bs pl rows n bo arr tx log builder fence first) Layout _ _ _).
- left;left;left;auto.
- left;right;auto.
- right;auto.
Qed.
End Qz1342.

Module Qz1343.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Lemma rollback_warm_members {F}(s:state 64 F)hp floor child msg old fresh warm account storage owns:
List.Forall2(represents_block_row s msg)message_access_rows warm ->reusable_instance_group s hp owns((old++fresh)++warm) ->
child_access_rows s floor child account storage ->child_message_links s child msg ->
warm=[account;storage] /\truncate_row s hp account /\truncate_row s hp storage.
Proof.
intros Warm Group (Ac & St & _ & _ & AR & SR & _) (A & S).
unfold message_access_rows in Warm;inversion Warm as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & _);change(gas_cell s msg 152=Word(table_address a))in WordA.
destruct BindB as((_ & WordB) & _);change(gas_cell s msg 160=Word(table_address b))in WordB.
assert(AddrA:table_address account=table_address a)by(rewrite Ac,A;change(theWord(gas_cell s msg 152)=table_address a);now rewrite WordA).
assert(AddrB:table_address storage=table_address b)by(rewrite St,S;change(theWord(gas_cell s msg 160)=table_address b);now rewrite WordB).
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(reusable_address_unique s floor hp account a (proj1 AR) RA AddrA).
destruct(reusable_address_unique s floor hp storage b (proj1 SR) RB AddrB).
exact(conj eq_refl(conj(conj RA(proj2 AR))(conj RB(proj2 SR)))).
Qed.
Theorem changed_rollback_indexed_layout {F}(s t:state 64 F)child floor account storage k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s floor child account storage ->child_message_links s child msg ->
indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
evaluate(rollback_child_call,s)=(None,t) ->source_work statement_steps rollback_child_call s=Some k ->
k<=2+paired_access_quote(memory s)child /\indexed_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M Ch (Low & Roof & _) Access Links (Layout & ((_ & Cache & Idx) & Order)) E W.
pose proof Layout as(H & Al & Hi & _ & _ & _ & Msg & Top & _ & _ & _ & _ & Warm & Gr & _).
destruct(rollback_warm_members s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> & AR & SR).
destruct Access as(A & B & A20 & S52 & _ & _ & Away & _).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(changed_rollback_call s t child hp account storage k M Ch ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) A B A20 S52 AR SR Away E W)as(Price & AT & ST & Write).
pose proof(fun key=>rollback_call_globals s t None key(proj1 M) E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
destruct(rollback_lookup_layout s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New & Keep).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact H).
destruct(cold_layout_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh [account;storage] Layout H Ptr (N.le_refl _) Cache Idx Dom Byte Keep)as(Ct & It).
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Keep;[reflexivity|right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
split;[exact Price|split].
- split;[exact New|split;[split;[exists hp,old,fresh,[account;storage];exact New|exact(conj Ct It)]|unfold ordered_message_handles in *;now rewrite !Slots by lia]].
- intros addr High;apply Write;intros[In|In];[apply(truncate_cells_below s hp account AR)in In|apply(truncate_cells_below s hp storage SR)in In];lia.
Qed.

Import Qz1331 Qz1327.
Theorem changed_rollback_valid_index {F}(s t:state 64 F)child floor account storage parent previous bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record parent ->
child_access_rows s floor child account storage ->child_message_links s child msg ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s parent bs pl rows n bo arr tx log builder msg fence first ->
evaluate(rollback_child_call,s)=(None,t) ->
indexed_stack_state t parent previous bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer t parent bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch Fc Fp Access Links (Stack & Handles) Valid E.
destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
assert(Carry:forall hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
indexed_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
startup_stack t parent previous /\forall i,i<=232 ->gas_cell t parent i=gas_cell s parent i).
{ intros hp old fresh warm L;destruct(changed_rollback_indexed_layout s t child floor account storage k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Ch Fc Access Links L E W)as(_ & New & Keep).
pose proof(proj1 L)as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
destruct Fp as(Low & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:forall i,i<=232 ->gas_cell t parent i=gas_cell s parent i).
{ intros i Small;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact New|split;[|exact Fields]].
destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
pose proof(fun key=>rollback_call_globals s t None key(proj1 M)E)as Keys.
split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite (Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
destruct Valid as[Zero|(hp & old & fresh & warm & dst & cap & L & Dst & Cap & Fit & Away)].
- destruct(lookup_layout_exists _ _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Carry _ _ _ _ L)as(New & St & Cells);split;[exact(conj St(proj2 New))|left;now rewrite(Cells 216 ltac:(lia))].
- destruct(Carry _ _ _ _ L)as(New & St & Cells);split;[exact(conj St(proj2 New))|right].
exists hp,old,fresh,warm,dst,cap;rewrite (Cells 144 ltac:(lia)),(Cells 216 ltac:(lia));exact(conj New(conj Dst(conj Cap(conj Fit Away)))).
Qed.
End Qz1343.

Module Qz1344.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Lemma scratch_child_access_rows {F}(s:state 64 F)hp msg child other:
linked_access_group s hp msg other ->frame_record child ->w2n hp<=w2n heap_limit ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
exists a b,child_access_rows s hp child a b.
Proof.
intros G Fr Limit A B;destruct(linked_access_snapshot s hp msg child other G A B)as(a & b & Pa & Pb & Wa & Wb & Ra & Rb & Apart).
destruct Fr as(Low & _);change(w2n heap_limit<=w2n child)in Low.
exists a,b;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(older_instance_apart_child s hp a child(proj1 Ra)ltac:(lia))(older_instance_apart_child s hp b child(proj1 Rb)ltac:(lia)))))))))).
Qed.
End Qz1344.

Module Qz1345.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
(* Only the two warm handles are needed.  The runtime group determines
   the actual instances even if the linked witnesses use a different bound. *)
Definition warm_link_at {F}(s:state 64 F)msg off:=
exists hp r,gas_cell s msg off=Word(table_address r) /\truncate_row s hp r.
Lemma warm_link_instance {F}(s:state 64 F)msg off hp r:
warm_link_at s msg off ->gas_cell s msg off=Word(table_address r) ->
reusable_instance_ready s hp r ->linked_or_empty s r.
Proof.
intros(top & a & WordA & Ready & Linked) WordR R.
rewrite WordR in WordA;injection WordA as E.
rewrite(reusable_address_unique s hp top r a R Ready E);exact Linked.
Qed.
Lemma warm_links_root_memory {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
frame_record ev ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Tables Fr Links A B.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & Unique & _).
assert(Access:linked_access_group s hp msg (old++fresh)).
{ unfold message_access_rows in W.
inversion W as[|a0 a l0 m0 R0 W1];subst;inversion W1 as[|a1 b l1 m1 R1 W2];subst;inversion W2;subst.
exists a,b;split;[exact W|split].
- apply(warm_link_instance s msg 152 hp a A (proj2(proj1 R0))).
apply(proj1(proj1 Group a ltac:(apply in_or_app;right;cbn;auto))).
- split.
+ apply(warm_link_instance s msg 160 hp b B (proj2(proj1 R1))).
apply(proj1(proj1 Group b ltac:(apply in_or_app;right;cbn;auto))).
+ eexists;exact(conj Group Unique). }
destruct(scratch_child_access_rows s hp msg ev _ Access Fr Limit (proj1 Links)(proj2 Links))as(a & b & Pair).
exists a,b;exact(conj Tables(conj (ex_intro _ hp Pair) Links)).
Qed.
End Qz1345.

Module Qz1346.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qz1343 Qz1345 Qz133e Qz12d2 Qz12c1 Qz127b Qzd7b.
(* At rollback the parent is active again. The child supplies the rows
   to truncate. The parent's links need only agree with the message. *)
Theorem rollback_parent_joint {F}(s t:state 64 F)child floor account storage parent previous k bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s floor child account storage ->child_message_links s child msg ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->buffered_stack s parent previous ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(rollback_child_call,s)=(None,t) ->source_work statement_steps rollback_child_call s=Some k ->
k<=2+paired_access_quote(memory s)child /\joint_live bs pl rows n bo arr tx log builder msg fence first t /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
(forall v,frame_record v ->child_message_links s v msg ->child_message_links t v msg).
Proof.
intros M Ch (Low & Roof & _) Access Links Fp Prev Gap Parent (Stack & Buffer) Ix E W.
destruct(lookup_layout_exists s bs pl rows n bo arr tx log builder msg fence first Ix)
as(hp & old & fresh & warm & Layout & ((_ & Cache & Idx) & Order)).
pose proof Layout as(H & Al & Hi & _ & _ & _ & Msg & Top & _ & _ & _ & _ & Warm & Gr & _).
destruct(rollback_warm_members s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> & AR & SR).
destruct Access as(A & B & A20 & S52 & _ & _ & Away & _).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(changed_rollback_call s t child hp account storage k M Ch ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) A B A20 S52 AR SR Away E W)as(Price & AT & ST & Write).
pose proof(fun key=>rollback_call_globals s t None key(proj1 M) E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
destruct(rollback_lookup_layout s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New & Keep).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact H).
destruct(cold_layout_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh [account;storage] Layout H Ptr (N.le_refl _) Cache Idx Dom Byte Keep)as(Ct & It).
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Keep;[reflexivity|right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(High:forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
{ intros addr Above;apply Write;intros[In|In];[apply(truncate_cells_below s hp account AR)in In|apply(truncate_cells_below s hp storage SR)in In];lia. }
assert(Fields:forall i,i<=272 ->gas_cell t parent i=gas_cell s parent i).
{ intros i Small;unfold gas_cell;apply High;destruct Fp as(Base & Fit & _).
change(w2n parent+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(St:startup_stack t parent previous).
{ destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite (Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
assert(Bt:placed_frame_buffer t parent).
{ apply(buffer_fields_transfer s t parent (Keys _));[intros i I;apply Fields;unfold buffer_offset in I;lia|exact Buffer]. }
assert(Pt:child_message_links t parent msg).
{ destruct Parent as(PA & PK);unfold child_message_links;rewrite !Slots by lia.
split;unfold load_table in *;unfold gas_cell in Fields;rewrite Fields by lia;assumption. }
assert(T:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,[account;storage];exact New).
destruct Links as(AA & AK).
assert(LA:warm_link_at t msg 152).
{ exists hp,account;split;[rewrite load_cell_word,Slots by lia;now rewrite A,AA|exact AT]. }
assert(LK:warm_link_at t msg 160).
{ exists hp,storage;split;[rewrite load_cell_word,Slots by lia;now rewrite B,AK|exact ST]. }
destruct(warm_links_root_memory t parent bs pl rows n bo arr tx log builder msg fence first T Fp Pt LA LK)as(a & b & G).
split;[exact Price|split].
2:{ split;[exact High|].
intros v (Base & Fit & _) (Va & Vk).
change(w2n v+280<=2965299200)in Fit.
unfold child_message_links;rewrite !Slots by lia.
split;unfold load_table in *;rewrite High by
(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);assumption. }
split;[split;[exact(conj T(conj Ct It))|unfold ordered_message_handles in *;now rewrite !Slots by lia]|split].
- exists parent,previous,a,b;exact(conj Fp(conj Prev(conj Gap(conj St G)))).
- exists parent,previous;exact(conj Fp(conj Gap(conj St Bt))).
Qed.
Import Qzf52.
(* The parent has already been selected. Only the child's two links
   must survive that switch, not a second copy of the table invariant. *)
End Qz1346.

Module Qz1347.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qz1343 Qz1345 Qz133e Qz12d2 Qz12c1 Qz127b Qzd7b.
Import Qz1346 Qz1331 Qzebc.
(* Use the memory view supplied at finish_dispatch. The live frame at
   the iteration head is the child, while the call runs on the parent. *)
Theorem switched_access_rollback {F}(s u z:state 64 F) child parent previous k bs pl rows n bo arr tx log builder msg fence first:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(rollback_child_call,u)=(None,z) ->source_work statement_steps rollback_child_call u=Some k ->
k<=2+paired_access_quote(memory u)child /\joint_live bs pl rows n bo arr tx log builder msg fence first z /\
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall a,scratchStart<=w2n a ->memory z a=memory s a) /\
(forall v,frame_record v ->child_message_links s v msg ->child_message_links z v msg).
Proof.
intros (_ & (ev & rec & a & b & Fc & _ & _ & (Ev & _) & _ & (floor & Rows) & Links) & _)
Ch Fp Low Gap Parent M Name Active Buf Valid View Call W.
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Mem:memory u=memory s)by exact(f_equal (fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:child_access_rows u floor child a b).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u floor a Mem Dom Byte Ra)(conj(truncate_row_data s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(child_message_links_frame s u child msg Mem Links)as Lu.
destruct(rollback_parent_joint u z child floor a b parent previous k bs pl rows n bo arr tx log builder msg fence first
M Name Fc Ru Lu Fp Low Gap (child_message_links_frame s u parent msg Mem Parent)
(conj (proj1 Active) Buf) (proj2 Active) Call W)as(Price & Joint & High & Frames).
destruct(changed_rollback_valid_index u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post & Vz).
split;[exact Price|split;[exact Joint|split;[exact Post|split;[exact Vz|split]]]].
- intros addr Hi;rewrite High by exact Hi;now rewrite Mem.
- intros v Fr L;exact(Frames v Fr (child_message_links_frame s u v msg Mem L)).
Qed.
End Qz1347.

Module Qz1348.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz127b Qz133b.
Definition parent_memory_preserved {F}(s t:state 64 F)ev:=
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Lemma parent_memory_trans {F}(s u t:state 64 F)ev:parent_memory_preserved s u ev ->parent_memory_preserved u t ev ->parent_memory_preserved s t ev.
Proof. intros(A & P)(B & Q);split;[intros i I;now rewrite(B i I),(A i I)|auto]. Qed.
Lemma accounting_parent_memory {F}(s t:state 64 F)ev r:
mapped s ->active_child s ev ->evaluate(failed_accounting,s)=(r,t) ->parent_memory_preserved s t ev.
Proof.
intros M Ev E;assert(Fields:forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply(failed_accounting_frame s t ev r (proj1 M) Ev E);intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;
destruct I as[->|[->| ->]],J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
split;[exact Fields|apply(buffer_fields_transfer s t ev);[apply(failed_accounting_key s t r _ (proj1 M) E)|exact Fields]].
Qed.
Theorem message_arm_parent_memory {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_arm \/p=returned_message_arm) ->mapped s ->frame_record ev ->
(forall f u,(f=rollback_child_call \/f=incorporate_success_call) ->evaluate(f,s)=(None,u) ->
indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer u ev bs pl rows n bo arr tx log builder msg fence first /\parent_memory_preserved s u ev) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->parent_memory_preserved s t ev.
Proof.
intros Which M Fr Prefix Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(Prefix _ _ (or_introl eq_refl) Roll)as(Ia & Va & Pa);pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
apply(parent_memory_trans s a t ev Pa);apply(parent_memory_trans a c t ev(accounting_parent_memory a c ev None Ma (proj1(proj1 Ia)) Account)).
exact(message_result_memory_fields c t failed_message_result ev rec r _ _ _ _ _ _ _ _ _ _ _ _ (or_introl eq_refl)(mapped_preserved _ _ _ _ Account Ma) Fr Ic Vc End Flow).
- destruct(cleanup_step_then incorporate_success_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Merge & End).
destruct(Prefix _ _ (or_intror eq_refl) Merge)as(Ia & Va & Pa);apply(parent_memory_trans s a t ev Pa).
exact(message_result_memory_fields a t cleanup_result ev rec r _ _ _ _ _ _ _ _ _ _ _ _ (or_intror eq_refl)(mapped_preserved _ _ _ _ Merge M) Fr Ia Va End Flow).
Qed.
End Qz1348.

Module Qz1349.
Import Base Classical.
Import words.
Import panSem.
Import Qz378 Qz6f5.
Open Scope N_scope.
Definition suspended_output_cells(parent rec:word 64):footprint:=fun a=>
(exists i,List.In i [32;216] /\a=(parent+n2w i)%w) \/ (exists i,List.In i [48;72;80] /\a=(rec+n2w i)%w).
Definition suspended_output(parent rec:word 64):heap_assertion.
Proof.
refine {|cells:=suspended_output_cells parent rec;
holds:=fun m=>m(parent+n2w 216)%w=Word(n2w 0) /\w2n(load_table m rec 48)<=w2n parent /\
(load_table m rec 80=n2w 0 \/w2n(load_table m rec 72)+w2n(load_table m rec 80)<=w2n(load_table m parent 32))|}.
intros m n Same H.
assert(P:forall i,List.In i [32;216] ->n(parent+n2w i)%w=m(parent+n2w i)%w)by(intros i I;apply Same;left;exists i;auto).
assert(R:forall i,List.In i [48;72;80] ->n(rec+n2w i)%w=m(rec+n2w i)%w)by(intros i I;apply Same;right;exists i;auto).
unfold load_table in *;rewrite !P,!R by(cbn;auto);exact H.
Defined.
End Qz1349.

Module Qz134a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz127b Qz133b.
Import Qz133e Qz1347 Qz1348 Qzf21 Qze67 Qzf0c Qz133f.
Import Qzf26.
Import Qzd7b Qz3d2 Qz149 Qz6f5 Qz48a.
Import Qz55 Qz12d2 Qz5d5.


Import Qz1349 Qz378 Qzf27 Qz12d4 Qzf3d.
Import Qz895.
Import Qzf52 Qzef6 Qzebc Qz131a Qz719 Qz18d Qz486.
Lemma switched_parent_links {F}(s u:state 64 F) parent previous bs pl rows n bo arr tx log builder msg fence first:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
frame_record parent ->child_message_links s parent msg ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
exists a b,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros (_ & (ev & rec & a & b & _ & _ & _ & _ & G) & _) Fr Links Active View.
destruct(linked_memory_shared_child s _ _ _ _ _ _ _ _ _ _ _ _ ev parent a b G Fr Links)
as(_ & (floor & A & B & Wa & Wb & Ra & Rb & Sep) & _).
assert(Mem:memory u=memory s)by exact(f_equal (fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
exists a,b;split;[exact(proj1(proj1(proj2 Active)))|split;[|exact(child_message_links_frame s u parent msg Mem Links)]].
exists floor;unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u floor a Mem Dom Byte Ra)(conj(truncate_row_data s u floor b Mem Dom Byte Rb)Sep)))))).
Qed.
End Qz134a.

Module Qz134b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4.

Import Qz149 Qz3b9 Qz3c3 Qz50.
Import Qz483 Qz485 Qz81 Qze3.
Import Qzde Qz4a Qza1 Qz378 Qz719 Qz486.
Import Qz1318 Qz1319.
Import Qz18d Qz2ac Qz489 Qz3d2 Qz711 Qz707 ProtectedGlobal Qz17c Qz3e4 Qz8b1 Qz1336 Qz48c Qz2b2 Qz2c2.





Import Qz2b5.
Lemma success_layout_key {F}(s t:state 64 F)r key:
List.In key(map strlit ["bs";"ts";"ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->
code s=guest_table ->evaluate(incorporate_success_call,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intro In;apply(full_globals_sound key _ (preserves_key_sound key 12) incorporate_success_call).
repeat destruct In as[<-|In];try contradiction;vm_compute;reflexivity.
Qed.
End Qz134b.

Module Qz134c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz76 Qz334 Qz3ab Qz335.
Import Qz4f Qz64c Qz2b2 Qz159 Qz18 Qzc Qz10 Qz18d Qz8c Qz81.
Import alignment.
Import finite_map.
Open Scope N_scope.
Definition success_heap_helpers:=map strlit ["incorporate_child_on_error";"memcpy";"lst_push";"log_append";"htab_item";"htab_find_leaf";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";"htab_union_into";"incorporate_child_on_success"].
Definition success_heap_table:=fold_left add_arena_routine success_heap_helpers allocator_only.
Example success_heap_checked:arena_check success_heap_table incorporate_success_call=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz75.
Lemma checked_success_heap_growth {F} p (s t:state 64 F)hp r:
arena_check success_heap_table p=true ->
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->evaluate(p,s)=(r,t) ->successful r ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit.
Proof.
intros Checked M Ptr Al Limit E Good.
assert(Frontier:@credit_effect(allocated_through(w2n hp))F p).
{ refine(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ _ _ Checked).
exact(fold_property add_arena_routine (@credit_env(allocated_through(w2n hp))F)
(@extend_credit_env (allocated_through(w2n hp))(unrelated_heap_floor(w2n hp))F) success_heap_helpers allocator_only (allocator_heap_floor(w2n hp))). }
assert(Alignment:@credit_effect aligned_heap_global F p).
{ refine(credit_check_sound _ unrelated_heap_alignment _ _ _ Checked).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) success_heap_helpers allocator_only allocator_aligned_heap). }
destruct(Frontier s t r M (ex_intro _ hp(conj Ptr(conj (N.le_refl _) Limit))) E Good)as(stop & End & Span).
destruct(Alignment s t r M (ex_intro _ hp(conj Ptr Al)) E Good)as(w & W & Alw);rewrite End in W;injection W as <-.
exists stop;auto.
Qed.

Lemma success_heap_growth {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->evaluate(incorporate_success_call,s)=(None,t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit.
Proof. intros M H A L E;exact(checked_success_heap_growth _ s t hp None success_heap_checked M H A L E Logic.I). Qed.
End Qz134c.

Module Qz134d.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Definition success_parent_fields:list N:=[8;16;24;32;40;144;216;232].
Definition success_layout_cells bs tx msg items parent a:=
lookup_layout_cell bs tx msg items a \/exists i,List.In i success_parent_fields /\a=(parent+n2w i)%w.
Lemma success_layout_away {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->frame_record parent ->
forall a,success_layout_cells bs tx msg ((old++fresh)++warm) parent a ->outside_refund parent a /\a<>(parent+n2w 96)%w.
Proof.
intros Layout(Floor & Roof & _) a [I|(i & In & ->)];change(w2n parent+280<=2965299200)in Roof.
- pose proof(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a I)as Low.
pose proof Layout as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
split;[apply below_refund;[change(dimword 64)with 18446744073709551616;lia|lia]|].
intro E;subst a;rewrite frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold success_parent_fields in In;split.
+ intros j J E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;repeat destruct J as[<-|J];try contradiction;discriminate E.
+ intro E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;discriminate E.
Qed.
End Qz134d.

Module Qz134e.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz1043 Qz710 Qz4f.
Definition log_vector_cells (l data:word 64) cap:footprint:=fun a=>
(exists i,List.In i [0;8;16] /\a=(l+n2w i)%w) \/
(w2n data<=w2n a /\w2n a<w2n data+8*cap).
End Qz134e.

Module Qz134f.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f.
Import Qz1044 Qz67 Qz40 Qz1043 Qz378.
Theorem appended_log_header {F}(s t:state 64 F)ev entry l data hp count cap rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n l ->
0<cap ->count<=cap ->w2n data+8*cap<=w2n l ->w2n l+24<=dimword 64 ->16*cap<dimword 64 ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->gas_cell s ev 88=panSem.Word l ->
vector_words s l data count cap ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
vector_words t l base (count+1) capacity /\count+1<=capacity /\w2n base+8*capacity<=w2n l /\
gas_cell t base (count*8)=panSem.Word entry /\(spare=false ->w2n hp+16*cap<=w2n heap_limit).
Proof.
intros M H Limit Floor Pos Fit Old Room Size E Lg List Words Run;cbn zeta.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return slot),z))in Call.
destruct(pushed_log_header s z l data hp count cap slot M H Limit Size Fit Words Call)as(-> & Header & Span).
set(base:=if count<?cap then data else hp)in *;set(capacity:=if count<?cap then cap else 2*cap)in *.
set(ptr:=(base+n2w count*n2w 8)%w)in *.
assert(Bounds:count+1<=capacity /\w2n base+8*capacity<=w2n l).
{ unfold base,capacity;destruct(count<?cap)eqn:Small;[apply N.ltb_lt in Small;lia|specialize(Span eq_refl);lia]. }
assert(Addr:w2n ptr=w2n base+count*8)by(unfold ptr;rewrite word_mul_n2w,frame_slot_offset by lia;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
lazymatch type of Put with evaluate(_,?st0)=_=>assert(S:has_word st0(strlit "slot")ptr)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:has_word st0(strlit "log")entry)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg) end.
destruct(stored_word _ u (Var Local(strlit "slot")) (Var Local(strlit "log")) _ _ S L Put)as(_ & Stored & Frame).
split;[|split;[exact(proj1 Bounds)|split;[exact(proj2 Bounds)|]]].
- destruct Header as(B & N & Cap);unfold vector_words,gas_cell;change(memory u (l+n2w 0)%w=panSem.Word base /\memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)) /\memory u(l+n2w 16)%w=panSem.Word(n2w capacity)).
rewrite !Frame;[auto| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- split;[unfold gas_cell;change(memory u (base+n2w(count*8))%w=panSem.Word entry);rewrite <-word_mul_n2w;exact Stored|exact Span].
Qed.
End Qz134f.

Module Qz1350.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz4f.
Import Qz134e Qz134f Qz1044 Qz1043 Qz710.
Definition owned_merge_log {F}(s:state 64 F)parent (P:footprint):=
exists l data count cap,gas_cell s parent 88=panSem.Word l /\vector_words s l data count cap /\
scratchStart<=w2n l /\w2n l+24<=w2n parent /\0<cap /\count<=cap /\w2n data+8*cap<=w2n l /\
disjoint_cells P (log_vector_cells l data cap).
Theorem append_owned_log {F}(s t:state 64 F)parent entry cursor rv (P:footprint):
mapped s ->frame_record parent ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
owned_merge_log s parent P ->has_word s(strlit "e")parent ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
owned_merge_log t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP (l & data & count & cap & Pub & Words & Floor & Head & Pos & Fit & Top & Sep) E Log Run.
pose proof Fr as(Parent & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(appended_log_header s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia) Size E Log Pub Words Run)as(Header & Count & End & Stored & Grew).
destruct Words as(Base & N & Cap).
assert(Slot:returning_log_slot s l P).
{ apply(log_slot_from_layout s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read [A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros -> Span a Read [Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(log_append_after_slot s t parent entry l rv P (proj1 M) E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold gas_cell;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read [Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
End Qz1350.

Module Qz1351.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz76 Qz334 Qz3ab Qz335.
Import Qz4f Qz64c Qz2b2 Qz159 Qz18 Qzc Qz10 Qz18d Qz8c Qz81.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import Qz31e Qz3ad Qz3ae Qz7c1 Qz44a Qz318 Qz2f2 Qz2db Qz81 Qze1 Qz17b Qz3ab.
Definition collection_body_mark (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")
|Dec k _ _ (Dec j _ _ _)=> (bool_decide(k=strlit "klen") && bool_decide(j=strlit "stride")) || (bool_decide(k=strlit "cap") && bool_decide(j=strlit "i"))
|_=>false end.
Example collection_observers:
collection_body_mark(function_body guestFn_log_append)=true /\collection_body_mark(function_body guestFn_htab_set)=true /\collection_body_mark(function_body guestFn_htab_union_into)=true /\
forallb(excluded_entry collection_body_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_success_cursor {F}(s u:state 64 F) p hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached incorporate_success_call s p u ->collection_body_mark p=true ->
exists cursor,heap_ptr_at u cursor /\w2n hp<=w2n cursor<=w2n heap_limit.
Proof.
intros M Ptr Limit At Mark.
refine(runtime_heap_floor incorporate_success_call s (w2n hp) (proj1 M) _ collection_body_mark (proj2(proj2(proj2 collection_observers))) eq_refl eq_refl (ex_intro _ hp(conj Ptr(conj (N.le_refl _) Limit))) p u At Mark).
intros q z args Site Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) incorporate_success_call s q z (proj1 M) eq_refl Site)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
Qed.
End Qz1351.

Module Qz1352.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz4f.
Import Qz134e Qz134f Qz1044 Qz1043 Qz710.
Import Qz1350 Qz1351 Qz1d0 Qz479 Qz5f3 Qz477 Qz478 Qz55 Qz473 Qz48f Qz491 Qz48e Qz707 Qz17c Qz3e4 ProtectedGlobal Qze3.
Lemma owned_log_memory {F}(s t:state 64 F)parent P:memory t=memory s ->owned_merge_log s parent P ->owned_merge_log t parent P.
Proof. intro Same;unfold owned_merge_log,vector_words,gas_cell;now rewrite Same. Qed.
Theorem returned_log_traversal {F}(start s t:state 64 F)parent hp (P:footprint):
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached incorporate_success_call start log_while s ->owned_merge_log s parent P ->
evaluate(log_while,s)=(None,t) ->owned_merge_log t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>owned_merge_log u parent P /\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->I x ->I y).
{ intros x y Data (Owned & Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(owned_log_memory x y parent P Mem Owned)|now rewrite Mem]. }
refine(preserves_ordinary_while incorporate_success_call start I log_loop_guard log_loop_body Same eq_refl _ s None t At (conj Initial (fun _ _=>eq_refl)) Run Logic.I).
unfold log_loop_body,log_parts_after_repayment;cbn[fst snd];apply preserves_seq.
- apply preserves_plain_call;[exact Same|reflexivity|].
intros x body ls rt r z Site (Owned & Keep) Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check Site)) Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _ [_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x (Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x (strlit "log_append")(strlit "e")(strlit "log")(function_body guestFn_log_append) _ body ls rt ltac:(discriminate) Fn (proj1 Mx) Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached incorporate_success_call start (function_body guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(reached_success_cursor start _ _ hp M Hp Limit AtBody (proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:has_word en(strlit "e")parent)by(unfold en,has_word;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(append_owned_log en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia) Pub Owned Earg Lg Body)as(Post & Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(evm_safe_callee_sound 18 (strlit "log_append")(proj2(proj2(proj2 repayment_syntax))) v _ _ _ Def (set_locals ls(dec_clock x)) z exn (proj1 Mx) Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@read_only_observation F _ memory_globals (fun _=>false) _ _ _ x z r (path_code _ _ (proj1 M) _ _ Site) Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qz1352.

Module Qz1353.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz1043 Qz710 Qz4f.
Import Qz134e Qz6b1 Qz2bf Qze6f.
Import Qz1044 Qz1350.
Definition parent_log_cells bs tx msg items parent:footprint:=fun a=>
success_layout_cells bs tx msg items parent a \/a=(parent+n2w 88)%w.
Lemma parent_log_band {F}(start:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:
runtime_lookup_layout start bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->frame_record parent ->
forall a,parent_log_cells bs tx msg ((old++fresh)++warm) parent a ->w2n a+8<=w2n hp \/w2n parent<=w2n a.
Proof.
intros Layout (_ & Roof & _) a [[Low|(i & In & ->)]| ->];[left;exact(lookup_layout_below start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Low)| |];
right;change(w2n parent+280<=2965299200)in Roof.
- assert(i<=232)by(unfold success_parent_fields in In;repeat destruct In as[<-|In];try contradiction;lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Lemma repayment_keeps_owned_log {F}(s t:state 64 F)parent P:frame_record parent ->
(forall a,outside_refund parent a ->memory t a=memory s a) ->
owned_merge_log s parent P ->owned_merge_log t parent P.
Proof.
intros (_ & Roof & _) Keep (l & data & count & cap & Pub & (B & N & C) & Floor & Head & Rest).
change(w2n parent+280<=2965299200)in Roof;assert(Big:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Fields:forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i).
{ intros i In;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
exists l,data,count,cap;split.
- unfold gas_cell;rewrite Keep;[exact Pub|intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate].
- split;[unfold vector_words;rewrite !Fields by(cbn;auto);auto|tauto].
Qed.
End Qz1353.

Module Qz1354.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qzd4 Qzd2 Qz1d0 Qz8f Qzd3 Qz7 Qza1 Qz51 Qz50 Qz18 Qz12f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Qz657 Qz26 Qz42 Qz1c Qz5f3.
Definition union_test:exp 64:=Cmp Less (Var Local(strlit "i"))(Var Local(strlit "cap")).
Theorem singleton_union_iteration {F}(s t:state 64 F) src dst rv:
has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->gas_cell s src 24=panSem.Word(n2w 1) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
exists x y:state 64 F,memory x=memory s /\code x=code s /\memaddrs x=memaddrs s /\has_word x(strlit "dst")dst /\
evaluate(item_binding,x)=(None,y) /\memory t=memory y.
Proof.
intros Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While union_test item_binding)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:has_word entry(strlit "i")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:has_word entry(strlit "cap")(n2w 1))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval entry union_test=Some(ValWord(n2w 1)))by(unfold union_test;cbn[eval];rewrite J,C;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord bool_decide]in Run.
destruct(clock entry=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(item_binding,dec_clock entry))as[[r|]y]eqn:Row.
- pose proof(byte_flow_sound item_binding eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
- pose proof(nested_stride_sound(strlit "i")item_binding 1 eq_refl(dec_clock entry)(n2w 0) J)as Next;rewrite Row in Next.
assert(Cy:has_word y(strlit "cap")(n2w 1))by(unfold has_word;rewrite(framed_sound(strlit "cap")item_binding eq_refl _ _ _ Row Logic.I);exact C).
assert(Gy:eval y union_test=Some(ValWord(n2w 0)))by(unfold union_test;cbn[eval];rewrite Next,Cy;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Gy in Run;cbn iota in Run.
apply return_zero_state in Run;subst last.
exists (dec_clock entry),y;repeat split;try reflexivity;try exact Row.
unfold entry,has_word;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst.
Qed.
End Qz1354.

Module Qz1355.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qzd4 Qzd2 Qz1d0 Qz8f Qzd3 Qz7 Qza1 Qz51 Qz50 Qz18 Qz12f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Qz657 Qz26 Qz42 Qz1c Qz5f3.
Import Qz1354 Qz40 Qz649 Qz629 Qz655 Qz35b.
Import Parameters.
Definition item_set_effect {F}(s t:state 64 F)dst:Prop:=
memory t=memory s \/ exists (en fin:state 64 F) key value rv,
mapped en /\memory en=memory s /\has_word en(strlit "t")dst /\has_word en(strlit "key")key /\
has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\memory t=memory fin.
Lemma item_set_effect_memory {F}(s t x y:state 64 F)dst:
memory s=memory x ->memory t=memory y ->item_set_effect x y dst ->item_set_effect s t dst.
Proof. intros A B;unfold item_set_effect;now rewrite A,B. Qed.
Lemma item_write_effect {F}(s t:state 64 F)dst:
mapped s ->has_word s(strlit "dst")dst ->evaluate(union_write_site,s)=(None,t) ->item_set_effect s t dst.
Proof.
intros M Dst Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(setter_lookup_words _ _ _ Look)as(tab & key & val & -> & T & K & V).
cbn[union_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "dst"))=Some(ValWord dst))in Dst;rewrite Dst in Args.
destruct(eval s(RField 1(Var Local(strlit "s"))));[|discriminate Args].
destruct(eval s(RField 2(Var Local(strlit "s"))));[injection Args as <-|discriminate Args].
right;exists (set_locals ls(dec_clock s)),z,key,val,rv;split;[exact M|split;[reflexivity|split;[exact T|split;[exact K|split;[exact V|split;[exact Exec|reflexivity]]]]]].
Qed.
Theorem union_item_effect {F}(x y:state 64 F)dst:
mapped x ->has_word x(strlit "dst")dst ->evaluate(item_binding,x)=(None,y) ->item_set_effect x y dst.
Proof.
intros M D Body.
rewrite binding_shape in Body;destruct(normal_bind _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & item & z & u & Args & Look & Exec & Tail & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look (function_body guestFn_htab_item).
assert(Mz:memory z=memory x).
{ extensionality a;exact(read_table_keeps_cell (function_body guestFn_htab_item) (set_locals ls(dec_clock x)) z _ a (proj1 M) eq_refl (f_equal fst table_reader_effects) Exec). }
set(en:=set_var(strlit "s")item(set_locals(locals x)z))in Tail.
rewrite item_shape in Tail;destruct(seq_done _ _ _ _ Tail)as(mid & Guard & Advance).
pose proof(proj1(assignments_keep_memory item_advance eq_refl _ _ Advance))as Same.
apply(item_set_effect_memory x _ en mid dst);[exact(eq_sym Mz)|exact Same|].
rewrite guard_shape,evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval en item_guard)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Zero;cbn[negb]in Guard.
- rewrite evaluate_eqn in Guard;injection Guard as <-;left;reflexivity.
- apply(item_write_effect en mid dst);[exact(mapped_preserved _ _ _ _ Exec M)| |exact Guard].
unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D.
Qed.
Theorem singleton_union_effect {F}(s t:state 64 F)src dst rv:
mapped s ->has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->gas_cell s src 24=panSem.Word(n2w 1) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->item_set_effect s t dst.
Proof.
intros M Src Dst One Run.
destruct(singleton_union_iteration s t src dst rv Src Dst One Run)as(x & y & Mx & Cx & Ax & D & Body & End).
apply(item_set_effect_memory s t x y dst (eq_sym Mx) End);apply(union_item_effect x y dst);[split;[exact(eq_trans Cx(proj1 M))|exact(eq_trans Ax(proj2 M))]|exact D|exact Body].
Qed.
End Qz1355.

Module Qz1356.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz514.
Import Qz50f Qz5b1 Qz5b0.
Import Qz52d Qz153 Qzef Qz6b8 Qz6b7 Qz3b5.
Import Qz6b9 Qz6b6 Qz569 Qz670 Qz378 Qz67.
Import Parameters.
Import Qz6bc Qz6bb Qz6ba Qz542 Qz3d2 Qzde.
Import alignment.
Import Qz6c4 Qz6bf.
Theorem fresh_deletion_populated {F}(s t:state 64 F)parent tab key value ret:
mapped s ->frame_record parent ->fresh_scratch_deletion s tab parent ->has_word s(strlit "t")tab ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists keys nodes ord,scratch_table_order tab keys nodes ord parent 24 4 /\
apart_singleton t tab (n2w 1) 20 24 keys nodes ord (n2w 0) 4.
Proof.
intros M Fr (keys & nodes & ord & Layout & Cells) T K V Run.
exists keys,nodes,ord;split;[exact Layout|].
assert(Ftab:frame_record tab).
{ pose proof(returned_set_table_aligned s t tab ret M T Run)as Al;destruct Fr as(_ & Roof & _);destruct Layout as(Lo & A & B & C & End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(deletion_header_words keys nodes ord) ->leaf_table_slot s tab i w).
{ intros i w Small Div In;exact(conj(scalar_frame_access s tab i M Ftab ltac:(lia) Div)(Cells i w In)). }
apply(empty_setter_apart_singleton s t tab (n2w 1) 20 24 keys nodes ord (n2w 0) 4 (panSem.Word value) ret M T V);try exact Run.
{ apply Cells;cbn;auto 12. }
{ intros off w [Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
destruct(reverse_array_separation _ _ _ _ _ _ _ Layout)as(Ranges & Apart);pose proof Layout as(_ & _ & _ & Kroom & _).
unfold apart_insertion_layout;repeat first[exact Ranges|exact Apart|solve[apply Slots;try reflexivity;cbn;auto 12]|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End Qz1356.

Module Qz1357.
Import Qz151.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz514.
Import Qz50f Qz5b1 Qz5b0.
Import Qz52d Qz153 Qzef Qz6b8 Qz6b7 Qz3b5.
Import Qz6b9 Qz6b6 Qz569 Qz670 Qz378 Qz67.
Import Parameters.
Import Qz6bc Qz6bb Qz6ba Qz542 Qz3d2 Qzde.
Import alignment.
Import Qz6c4 Qz6bf.
Import Qz1355.
Definition singleton_deletion_layout {F}(s:state 64 F)tab parent:=
exists keys nodes ord,scratch_table_order tab keys nodes ord parent 24 4 /\
apart_singleton s tab (n2w 1) 20 24 keys nodes ord (n2w 0) 4.
Lemma singleton_deletion_layout_memory {F}(s t:state 64 F)tab parent:
memaddrs t=memaddrs s ->memory t=memory s ->singleton_deletion_layout s tab parent ->singleton_deletion_layout t tab parent.
Proof.
intros Dom Mem;unfold singleton_deletion_layout,apart_singleton,apart_insertion_layout,node_header,valid_field,node_link,leaf_table_slot,gas_cell;now rewrite Dom,Mem.
Qed.
Import Qz1356.
Theorem fresh_union_item_post {F}(s t:state 64 F) tab parent (P:footprint):
mapped t ->frame_record parent ->fresh_scratch_deletion s tab parent ->item_set_effect s t tab ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
(fresh_scratch_deletion t tab parent \/singleton_deletion_layout t tab parent) /\
forall a,P a ->memory t a=memory s a.
Proof.
intros Mt Fr Fresh [Mem|(en & fin & key & value & rv & Map & Mem & T & K & V & Run & Out)] Region.
- split;[left;unfold fresh_scratch_deletion,gas_cell;now rewrite Mem|now rewrite Mem].
- assert(Fen:fresh_scratch_deletion en tab parent)by(unfold fresh_scratch_deletion,gas_cell;rewrite Mem;exact Fresh).
pose proof(mapped_preserved _ _ _ _ Run Map)as Mf.
split;[right;eapply(singleton_deletion_layout_memory fin t);[exact(eq_trans(proj2 Mt)(eq_sym(proj2 Mf)))|exact Out|exact(fresh_deletion_populated en fin parent tab key value rv Map Fr Fen T K V Run)]|].
destruct(fresh_deletion_union_set en fin parent tab key value rv P Map Fr Fen T K V Run Region)as(W & Sep & Write).
intros a A;rewrite Out,<-Mem;exact(Write a (Sep a A)).
Qed.
End Qz1357.

Module Qz1358.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qzd4 Qzd2 Qz1d0 Qz8f Qzd3 Qz7 Qza1 Qz51 Qz50 Qz18 Qz12f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Qz657 Qz26 Qz42 Qz1c Qz5f3.
Import Qz1354 Qz1355 Qz2 Qz6.
Inductive union_rounds {F}(dst:word 64):nat->state 64 F->state 64 F->Prop:=
| rounds_done (s t:state 64 F):memory t=memory s ->union_rounds dst O s t
| rounds_more n (s u t:state 64 F):mapped u ->item_set_effect s u dst ->union_rounds dst n u t ->union_rounds dst (S n) s t.
Lemma rounds_memory {F} dst n (s t x y:state 64 F):union_rounds dst n s t ->
memory x=memory s ->memory y=memory t ->union_rounds dst n x y.
Proof.
intros Path;revert x y;induction Path as[s t Same|n s u t Mu Step Tail IH];intros x y A B.
- constructor;rewrite B,Same,A;reflexivity.
- econstructor;[exact Mu|apply(item_set_effect_memory x u s u dst A eq_refl Step)|apply(IH u y eq_refl B)].
Qed.
Lemma counted_union_while {F}(s t:state 64 F) dst i cap:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "i")i ->has_word s(strlit "cap")cap ->
evaluate(While union_test item_binding,s)=(None,t) ->
union_rounds dst (N.to_nat(signed_index cap-signed_index i)) s t.
Proof.
remember(signed_index cap-signed_index i)as fuel;revert s i Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i -> M D J C Run.
assert(G:eval st union_test=Some(ValWord(if Z.ltb(Zs i)(Zs cap) then n2w 1 else n2w 0))).
{ unfold union_test;cbn[eval];rewrite J,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;destruct(Z.ltb _ _);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;destruct(Z.ltb_spec(Zs i)(Zs cap))as[Less|Ge].
- cbn[ValWord bool_decide]in Run;destruct(clock st=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(item_binding,dec_clock st))as[[r|]u]eqn:Row.
+ pose proof(byte_flow_sound item_binding eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
+ assert(Lt:signed_index i<signed_index cap)by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia).
pose proof(signed_index_step i 1 (signed_index cap) Lt ltac:(rewrite N.add_0_r;unfold signed_index;apply N.mod_lt;discriminate))as Step.
assert(Count:N.to_nat(signed_index cap-signed_index i)=S(N.to_nat(signed_index cap-signed_index(i+n2w 1)%w)))by lia.
rewrite Count;econstructor;[exact(mapped_preserved _ _ _ _ Row M)|exact(union_item_effect (dec_clock st) u dst M D Row)|].
apply(IH(signed_index cap-signed_index(i+n2w 1)%w)ltac:(lia) u (i+n2w 1)%w eq_refl (mapped_preserved _ _ _ _ Row M));try exact Run.
* unfold has_word;rewrite(framed_sound(strlit "dst")item_binding eq_refl _ _ _ Row Logic.I);exact D.
* pose proof(nested_stride_sound(strlit "i")item_binding 1 eq_refl(dec_clock st)i J)as Next;now rewrite Row in Next.
* unfold has_word;rewrite(framed_sound(strlit "cap")item_binding eq_refl _ _ _ Row Logic.I);exact C.
- injection Run as <-;replace(N.to_nat(signed_index cap-signed_index i))with O by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia);constructor;reflexivity.
Qed.
Theorem returned_union_rounds {F}(s t:state 64 F)src dst cap rv:
mapped s ->has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->gas_cell s src 24=panSem.Word cap ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
union_rounds dst (N.to_nat(log_visits cap)) s t.
Proof.
intros M Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While union_test item_binding)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:has_word entry(strlit "i")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:has_word entry(strlit "cap")cap)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(seq_return_after _ _ _ _ _ ltac:(intros a b v RunW;exact(byte_flow_sound (While union_test item_binding) eq_refl a b _ RunW)) Run)as(mid & Loop & End).
apply return_zero_state in End;subst last.
assert(D:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst).
eapply(rounds_memory dst _ entry mid);[exact(counted_union_while entry mid dst (n2w 0)cap M D J C Loop)|reflexivity|reflexivity].
Qed.
End Qz1358.

Module Qz1359.
Import Qz151.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz514.
Import Qz50f Qz5b1 Qz5b0.
Import Qz52d Qz153 Qzef Qz6b8 Qz6b7 Qz3b5.
Import Qz6b9 Qz6b6 Qz569 Qz670 Qz378 Qz67.
Import Parameters.
Import Qz6bc Qz6bb Qz6ba Qz542 Qz3d2 Qzde.
Import alignment.
Import Qz6c4 Qz6bf.
Import Qz1355.
Import Qz6c7 Qz1357 Qz6c1 Qz1358.
Lemma populated_item_frame {F}(s t:state 64 F) tab parent (P:footprint):
mapped s ->frame_record parent ->singleton_deletion_layout s tab parent ->item_set_effect s t tab ->
(forall a,P a ->outside_deletion parent a) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr State [Mem|(en & fin & key & value & rv & Map & Mem & T & K & V & Run & Out)] Region a A;[now rewrite Mem|].
destruct(singleton_deletion_layout_memory s en tab parent (eq_trans(proj2 Map)(eq_sym(proj2 M))) Mem State)as(keys & nodes & ord & Layout & Cells).
rewrite Out,<-Mem;exact(scratch_second_set en fin tab keys nodes ord parent key (panSem.Word value) rv Layout Fr Cells Map T K V Run a (Region a A)).
Qed.
Theorem two_deletion_union {F}(s t:state 64 F)src dst parent rv(P:footprint):
mapped s ->frame_record parent ->fresh_scratch_deletion s dst parent ->
has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->gas_cell s src 24=panSem.Word(n2w 2) ->
(forall a,P a ->outside_deletion parent a) ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Fresh Src Dst Count Region Run.
pose proof(returned_union_rounds s t src dst (n2w 2) rv M Src Dst Count Run)as Path.
change(union_rounds dst 2%nat s t)in Path.
inversion Path as[|n st u last Mu I1 Tail];subst.
inversion Tail as[|n st z last Mz I2 End];subst.
inversion End as[st last Mem|];subst.
destruct(fresh_union_item_post s u dst parent P Mu Fr Fresh I1 Region)as([Empty|Singleton] & Keep).
- intros a A;rewrite Mem,(proj2(fresh_union_item_post u z dst parent P Mz Fr Empty I2 Region) a A);exact(Keep a A).
- intros a A;rewrite Mem,(populated_item_frame u z dst parent P Mu Fr Singleton I2 Region a A);exact(Keep a A).
Qed.
Definition small_deletion_union {F}(s:state 64 F)dst src parent:=
(gas_cell s src 24=panSem.Word(n2w 1) /\
(fresh_scratch_deletion s dst parent \/singleton_deletion_layout s dst parent)) \/
(gas_cell s src 24=panSem.Word(n2w 2) /\fresh_scratch_deletion s dst parent).
Theorem small_deletion_union_frame {F}(s t:state 64 F)src dst parent rv(P:footprint):
mapped s ->frame_record parent ->small_deletion_union s dst src parent ->
has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->
(forall a,P a ->outside_deletion parent a) ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr [(One & [Fresh|Singleton])|(Two & Fresh)] Src Dst Band Run.
- exact(proj2(fresh_union_item_post s t dst parent P (mapped_preserved _ _ _ _ Run M) Fr Fresh (singleton_union_effect s t src dst rv M Src Dst One Run) Band)).
- exact(populated_item_frame s t dst parent P M Fr Singleton (singleton_union_effect s t src dst rv M Src Dst One Run) Band).
- exact(two_deletion_union s t src dst parent rv P M Fr Fresh Src Dst Two Band Run).
Qed.
End Qz1359.

Module Qz135a.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz4f.
Import Qz134e Qz134f Qz1044 Qz1043 Qz710.
Import Qz1350 Qz1351 Qz1d0 Qz479 Qz5f3 Qz477 Qz478 Qz55 Qz473 Qz48f Qz491 Qz48e Qz707 Qz17c Qz3e4 ProtectedGlobal Qze3.
Import Qz8c Qzc Qz1352 Qz1353 Qzd2 Qz653 Qz70f Qz706 Qz488 Qz1c6 Qz8f Qz18d.
Import Parameters.
Import Qz1359 Qz6bc Qz1273 Qz6c0.
Local Definition union_site:=match log_loop_tail with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
Definition repayment_union_sites {F}(start:state 64 F)(P:footprint):=
forall en dst src,reached incorporate_success_call start (function_body guestFn_htab_union_into) en ->
has_word en(strlit "dst")dst ->has_word en(strlit "src")src ->
gas_cell en src 24=panSem.Word(n2w 0) \/framed_union_setters en dst P \/
(exists ceiling,frame_record ceiling /\small_deletion_union en dst src ceiling /\
forall a,P a ->w2n a+8<=scratchStart \/w2n ceiling<=w2n a) \/
(exists okeys onodes oord ocap size stride,deletion_ready en dst okeys onodes oord ocap size stride /\
forall a,P a ->w2n heap_limit<=w2n a /\table_apart a dst okeys onodes oord stride ocap).
Local Lemma discard_clock_live {F}(b z:state 64 F) f args:
evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Theorem owned_log_repayment {F}(start s t:state 64 F)parent hp rv (P:footprint):
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
(forall a,P a ->a<>(parent+n2w 96)%w) ->repayment_union_sites start P ->
reached incorporate_success_call start after_repayment s ->owned_merge_log s parent P ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At Run)as(v1 & u1 & _ & A1 & B1 & Mt).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A1 B1)as(v2 & u2 & _ & A2 & B2 & M1).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A2 B2)as(v3 & u3 & _ & A3 & B3 & M2).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A3 B3)as(v4 & u4 & _ & A4 & B4 & M3).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached incorporate_success_call start (Seq log_while log_loop_tail)entry)in A4.
destruct(seq_return_after log_while log_loop_tail _ _ _ ltac:(intros a b v E;exact(byte_flow_sound log_while eq_refl a b _ E)) B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(returned_log_traversal start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_ & Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(return_after_store _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check ATail)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(returning_sequence union_site (panLang.Return(Const(n2w 0))) _ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply return_zero_state in End;subst u4.
destruct(source_work_total statement_steps union_site b)as(j & W).
destruct(discard_returned_grade _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:Qz81.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[] end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(function_body guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b (strlit "htab_union_into")(strlit "dst")(strlit "src") _ _ _ _ _ ltac:(discriminate) Fn (path_code _ _ (proj1 M) _ _ AU) Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached incorporate_success_call start (function_body guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling & Record & Small & Region)|(okeys & onodes & oord & ocap & size & stride & Ready & Inside)]]].
- rewrite(empty_union_memory en fin src val S Empty Body);auto.
- exact(union_setters_frame en fin dst val P (path_mapped _ _ _ _ M AUbody) D Sets Body).
- exact(small_deletion_union_frame en fin src dst ceiling val P (path_mapped _ _ _ _ M AUbody) Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High & Ap).
destruct(deletion_union en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody) D Ready Body)as(_ & _ & Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
End Qz135a.

Module Qz135b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4.

Import Qz149 Qz3b9 Qz3c3 Qz50.
Import Qz483 Qz485 Qz81 Qze3.
Import Qzde Qz4a Qza1 Qz378 Qz719 Qz486.
Import Qz1318 Qz1319.
Import Qz18d Qz2ac Qz489 Qz3d2 Qz711 Qz707 ProtectedGlobal Qz17c Qz3e4 Qz8b1 Qz1336 Qz48c Qz2b2 Qz2c2.
Import Qz159 Qz4f Qz135a Qz1352 Qz1353 Qz1350.
Theorem success_body_owned_log_frame {F}(s en z:state 64 F)parent child hp rv(P:footprint):
mapped s ->reached incorporate_success_call s(function_body guestFn_incorporate_child_on_success)en ->
frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->active_child en parent ->has_word en(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w) ->
owned_merge_log en parent P ->repayment_union_sites s P ->
evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(success_merge_cut en z parent child rv (proj1 Me) Evc Ch Sep)as(u & last & Cut & Back & Cu & Credit & At & Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(scalar_frame_access en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(repayment_keeps_owned_log en u parent P Fr Prefix Own)as Owned.
pose proof(owned_log_repayment s u last parent hp rv P M Fr Ev Hp Hi Band Pub (fun a I=>proj2(Away a I)) Union (reached_trans _ _ _ _ _ _ Visit At) Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.

Theorem success_call_owned_log_frame {F}(s t:state 64 F) parent child hp (P:footprint):
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w) ->
owned_merge_log s parent P ->repayment_union_sites s P ->
evaluate(incorporate_success_call,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(success_call_entered incorporate_success_call s s t child None (proj1 M) Ch (reached_root _ _) Run (or_introl eq_refl))as Visit.
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(en:=success_entry s child)in *;change(evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(success_body_owned_log_frame s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.
End Qz135b.

Module Qz135c.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz135b Qz1353 Qz1350 Qz135a.
Definition owned_success_layouts {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=
forall hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=parent_log_cells bs tx msg ((old++fresh)++warm) parent in owned_merge_log s parent P /\repayment_union_sites s P.
Theorem owned_success_indexed_layout {F} (s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
startup_stack s parent previous ->
indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(owned_merge_log s parent (parent_log_cells bs tx msg ((old++fresh)++warm) parent) /\repayment_union_sites s (parent_log_cells bs tx msg ((old++fresh)++warm) parent)) ->
evaluate(incorporate_success_call,s)=(None,t) ->
exists stop,w2n hp<=w2n stop /\indexed_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm /\
startup_stack t parent previous /\(forall i,List.In i success_parent_fields ->gas_cell t parent i=gas_cell s parent i) /\
(placed_frame_buffer s parent ->placed_frame_buffer t parent).
Proof.
intros M Fr Gap Ch Stack L (Own & Union) E;pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _).
destruct(success_heap_growth s t hp M Ptr Al Limit E)as(stop & P & A & Span).
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,parent_log_cells bs tx msg ((old++fresh)++warm) parent a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [Read| ->];[exact(Apart a Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(success_call_owned_log_frame s t parent child hp _ M Fr Gap (proj1 Stack) Ch Ptr Limit (parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl) Away Own Union E)as All.
assert(Keep:forall a,success_layout_cells bs tx msg ((old++fresh)++warm) parent a ->memory t a=memory s a)by(intros a Read;apply All;now left).
assert(Fields:forall i,List.In i success_parent_fields ->gas_cell t parent i=gas_cell s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>success_layout_key s t None key I (proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exists stop;split;[exact(proj1 Span)|split].
- apply(indexed_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|intros a I;apply Keep;now left].
- split;[|split;[exact Fields|]].
+ destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
split;[unfold active_child;rewrite(Keys (strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys (strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys (strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,top;rewrite (Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys (strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys (strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
+ unfold placed_frame_buffer;
intros(fp & Fkey & Lo & Size & High);exists fp;rewrite(Keys (strlit "frame_mem_ptr")ltac:(cbn;auto 10));split;[exact Fkey|].
change(scratchStart<=w2n(theWord(gas_cell t parent 24)) /\w2n(theWord(gas_cell t parent 32))<=w2n(theWord(gas_cell t parent 40)) /\w2n(theWord(gas_cell t parent 24))+w2n(theWord(gas_cell t parent 40))<=w2n fp).
rewrite (Fields 24 ltac:(cbn;auto)),(Fields 32 ltac:(cbn;auto)),(Fields 40 ltac:(cbn;auto 8));auto.
Qed.
End Qz135c.

Module Qz135d.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz135b Qz1353 Qz1350 Qz135a.
Import Qz135c Qz134e Qz1343 Qzebc Qzeed.
Definition parent_link_cells (ev:word 64):footprint:=fun a=>
exists i,List.In i [88;168;176] /\a=(ev+n2w i)%w.
Lemma parent_link_above ev a:frame_record ev ->parent_link_cells ev a ->w2n ev<=w2n a.
Proof.
intros(_ & Fit & _)(i & I & ->);change(w2n ev+280<=2965299200)in Fit.
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.
Lemma parent_link_log {F}(s:state 64 F) ev P:
frame_record ev ->owned_merge_log s ev P ->owned_merge_log s ev (parent_link_cells ev).
Proof.
intros Fr(l & data & count & cap & L & V & Low & High & Pos & Fit & Room & _).
exists l,data,count,cap;split;[exact L|split;[exact V|split;[exact Low|split;[exact High|split;[exact Pos|split;[exact Fit|split;[exact Room|]]]]]]].
intros a Cell Hit;pose proof(parent_link_above ev a Fr Cell)as Bound.
destruct Hit as[(i & I & Eq)|Range];[rewrite Eq in Bound|lia].
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma success_link_slots {F}(s t:state 64 F) ev child hp P:
mapped s ->frame_record ev ->w2n child+280<=w2n ev ->active_child s ev ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->owned_merge_log s ev P ->
repayment_union_sites s (parent_link_cells ev) ->evaluate(incorporate_success_call,s)=(None,t) ->
forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Gap Ev Ch Ptr Limit Own Sites Run.
assert(Band:forall a,parent_link_cells ev a ->w2n a+8<=w2n hp \/w2n ev<=w2n a).
{ intros a H;right;exact(parent_link_above ev a Fr H). }
assert(Away:forall a,parent_link_cells ev a ->outside_refund ev a /\a<>(ev+n2w 96)%w).
{ intros a (i & I & ->);split;[intros j J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;
destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
intros i I;apply(success_call_owned_log_frame s t ev child hp _ M Fr Gap Ev Ch Ptr Limit Band
ltac:(exists 88;cbn;auto) Away (parent_link_log s ev P Fr Own) Sites Run).
exists i;split;[cbn;intuition congruence|reflexivity].
Qed.
Lemma owned_success_links {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first parent a b ->
owned_success_layouts s parent bs pl rows n bo arr tx log builder msg fence first ->
repayment_union_sites s (parent_link_cells parent) ->
evaluate(incorporate_success_call,s)=(None,t) ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros M Fr Gap Ch (Stack & Ix) (_ & (floor & R) & Links) Sites Extra E.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout s t child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Fr Gap Ch Stack L (Sites _ _ _ _ L) E)as(stop & _ & (_ & It) & _).
split;[exact(proj1(proj1 It))|].
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _).
pose proof(success_link_slots s t parent child hp _ M Fr Gap (proj1 Stack) Ch Ptr Limit Own Extra E)as Slots.
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,parent_log_cells bs tx msg ((old++fresh)++warm) parent a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros x [Read| ->];[exact(Apart x Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(success_call_owned_log_frame s t parent child hp _ M Fr Gap (proj1 Stack) Ch Ptr Limit (parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl) Away Own Union E)as All.
assert(Keep:forall x,lookup_layout_cell bs tx msg ((old++fresh)++warm) x ->memory t x=memory s x)by(intros x Read;apply All;left;now left).
destruct Layout as(_ & _ & _ & _ & _ & _ & Top & First & _ & _ & _ & _ & Warm & Group & _).
destruct(rollback_warm_members s hp floor parent msg old fresh warm a b _ Warm Group R Links)as(-> & _).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(P:forall r,List.In r [a;b] ->truncate_row s floor r ->truncate_row t floor r).
{ intros r Member Row;apply(truncate_row_segments s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)parent i=load_table(memory s)parent i)by(intros i J;unfold load_table;f_equal;exact(Slots i J)).
assert(H:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i J;unfold load_table;f_equal;apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa & Pb & Wa & Wb & Ra & Rb & Sep).
split;[exists floor;unfold child_access_rows;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto) Ra)(conj(P b ltac:(cbn;auto) Rb)Sep))))))|].
unfold child_message_links in *;rewrite !C,!H by auto;exact Links.
Qed.
End Qz135d.

Module Qz135e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz127b Qz133b.
Import Qz133e Qz1347 Qz1348 Qzf21 Qze67 Qzf0c Qz133f.
Import Qzf26.
Import Qzd7b Qz3d2 Qz149 Qz6f5 Qz48a.
Import Qz55 Qz12d2 Qz5d5.


Import Qz1349 Qz378 Qzf27 Qz12d4 Qzf3d.
Import Qz895.
Import Qzf52 Qzef6 Qzebc Qz131a Qz719 Qz18d Qz486.
Import Qz134a.
Import Qz135d Qz135c Qz135a Qz1323.
Import Qz1353 Qz1350 Qz1277 Qz134d Qz1321 Qz1359 Qz6ba Qz70f Qz1273 Qz6c0 Qz653.



Definition deletion_set_preserves {F}(en:state 64 F) dst (P:footprint):=
forall u key val,reached (function_body guestFn_htab_union_into) en (function_body guestFn_htab_set) u ->has_word u(strlit "t")dst ->
has_word u(strlit "key")key ->has_word u(strlit "value")val ->
forall z rv,evaluate(function_body guestFn_htab_set,u)=(Some(panSem.Return rv),z) ->
forall a,P a ->memory z a=memory u a.

Lemma setters_from_preservation {F}(en:state 64 F) dst (P Q:footprint):
(forall a,P a ->Q a) ->deletion_set_preserves en dst Q ->framed_union_setters en dst P.
Proof.
intros Incl Keep u key val Visit T K V;right;intros z rv Run.
exists(fun a=>memory z a<>memory u a);split.
- intros a A Diff;exact(Diff(Keep u key val Visit T K V z rv Run a (Incl a A))).
- intros a H;destruct(classic(memory z a=memory u a));tauto.
Qed.
Definition parent_deletion_sites {F}(s:state 64 F) bs tx msg items parent:=
forall en dst src,reached incorporate_success_call s (function_body guestFn_htab_union_into) en ->
has_word en(strlit "dst")dst ->has_word en(strlit "src")src ->
gas_cell en src 24=panSem.Word(n2w 0) \/small_deletion_union en dst src parent \/
(deletion_set_preserves en dst (fun a=>lookup_layout_cell bs tx msg items a \/ w2n parent<=w2n a)) \/
(framed_union_setters en dst (parent_log_cells bs tx msg items parent) /\
exists keys nodes ord cap size stride,deletion_ready en dst keys nodes ord cap size stride /\
scratch_table_order dst keys nodes ord parent stride cap).
End Qz135e.

Module Qz135f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.

Import Qzf2.
Import Qz562 Qz561 Qz51e Qz150.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz6cd Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz6c0 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz18 Qz6c8 Qz151 Qz14e.
Import Parameters SourceSemantics.
Import Qz169 Qz155 Qz639 Qz17e Qz16b Qz1c Qz6cc.

Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.

Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.

Import Qz1273 Qz135e.
Definition deletion_arrays_clear {F}(s:state 64 F) tab stride a:=
forall keys nodes ord cap,gas_cell s tab 32=panSem.Word keys ->
gas_cell s tab 40=panSem.Word nodes ->gas_cell s tab 48=panSem.Word ord ->
gas_cell s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->
seg_apart a keys ((cap+1)*stride) /\seg_apart a nodes ((cap+1)*32) /\seg_apart a ord ((cap+1)*8).

Theorem deletion_step_low_cases {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n a+8<=scratchStart ->deletion_arrays_clear s tab stride a ->
memory t a=memory s a \/gas_cell s tab 64=gas_cell s tab 80.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run Low Clear.
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:table_room tab keys nodes ord stride cap)by(unfold table_room;lia).
assert(Ap:table_apart a tab keys nodes ord stride cap).
{ split;[left;change(scratchStart<=w2n tab)in Hi;lia|].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
exact(Clear keys nodes ord cap (proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _ (or_intror(or_intror(or_introl eq_refl))))) Cb). }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- left;assert(Empty:root_known_empty s tab)by exact(proj2 Rs).
pose proof(empty_setter_apart s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia) ltac:(lia) Lay Run) as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold seg_apart in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(internal_cells_apart a nodes next cap ltac:(lia) R3 Sn Int).
+ exact(order_slot_apart a ord pos cap ltac:(lia) R4 So Ord).
+ cbn in In;subst a;apply(header_word_apart _ tab i ltac:(lia) R1 St);reflexivity.
- destruct(populated_set_cases_linked s t tab keys nodes ord pos next root b a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head ltac:(change(dimword 64)with 18446744073709551616;lia) Bsz Width O Rr
ltac:(intros i L;cbv beta in L;lia) ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia) Rs M T K V Run)as[Keep|Full].
+ now left.
+ right;assert(N:w2n next=cap)by lia.
rewrite (proj2(Head 64 next ltac:(auto))),(proj2(Head 80 (n2w cap) ltac:(auto))).
now rewrite <-N,n2w_w2n.
Qed.

Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation set_body := (function_body guestFn_htab_set).

Lemma deletion_ready_at_setter {F}(en u:state 64 F) tab keys nodes ord cap size stride:
mapped en ->has_word en(strlit "dst")tab ->
deletion_ready en tab keys nodes ord cap size stride ->
reached union_body en set_body u ->deletion_ready u tab keys nodes ord cap size stride.
Proof.
intros M Dst Ready Hit.
destruct(union_setter_arguments en u tab(proj1 M) Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(deletion_ready (state_frame u) tab keys nodes ord cap size stride);rewrite Eq.
refine(union_iteration_reached en (fun st=>deletion_ready st tab keys nodes ord cap size stride)
(proj1 M) _ union_write_site c Ready Site eq_refl).
intros entry finish rv At Set_ R.
destruct(union_setter_arguments en entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _).
exact(proj1(deletion_step entry finish tab keys nodes ord key cap size stride (Word val) rv R
(path_mapped _ _ _ _ M At) T K V Set_)).
Qed.

Import Qz378.
Definition low_setter_obligations {F}(en:state 64 F) tab stride (P:footprint):=
forall u key val,reached union_body en set_body u ->
has_word u(strlit "t")tab ->has_word u(strlit "key")key ->has_word u(strlit "value")val ->
forall a,P a ->deletion_arrays_clear u tab stride a /\
(gas_cell u tab 64=gas_cell u tab 80 ->
forall z rv,evaluate(set_body,u)=(Some(panSem.Return rv),z) ->memory z a=memory u a).

Theorem deletion_setters_banded {F}(en:state 64 F) tab keys nodes ord cap size stride parent (P:footprint):
mapped en ->has_word en(strlit "dst")tab ->
deletion_ready en tab keys nodes ord cap size stride ->
scratch_table_order tab keys nodes ord parent stride cap ->
(forall a,P a ->w2n a+8<=scratchStart) ->
low_setter_obligations en tab stride P ->
deletion_set_preserves en tab (fun a=>P a \/w2n parent<=w2n a).
Proof.
intros M Dst Ready Order Low Sites u key val At T K V z rv Run a [A|Above];
pose proof(path_mapped _ _ _ _ M At)as Mu;
pose proof(deletion_ready_at_setter en u tab keys nodes ord cap size stride M Dst Ready At)as R.
- destruct(Sites u key val At T K V a A)as(Clear & Crossing).
destruct(deletion_step_low_cases u z tab keys nodes ord key a cap size stride (Word val) rv R Mu T K V Run (Low a A) Clear)as[Keep|Full].
+ exact Keep.
+ exact(Crossing Full z rv Run).
- destruct Order as(Lo & ON & NK & KT & TP).
apply(deletion_step_keep u z tab keys nodes ord key a cap size stride (Word val) rv R Mu T K V Run).
+ change(scratchStart<=w2n a);lia.
+ unfold table_apart,seg_apart;lia.
Qed.
End Qz135f.

Module Qz1360.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz6c9 Qz6c2 Qz6c1 Qz183 Qz186 Qz6be Qz6c3 Qz6b7 Qz53d Qz182 Qz151 Qz54 Qz58c Qz584 Qz18c Qz17f Qz524 Qz14b Qz166 Qz153 Qz6c7 Qz6c8.
Import Qz502 Qz594 Qz52d Qz17e Qz6cc Qz184 Qz155 Qz639 Qz16b Qz150 Qz68 Qz4a.

Import Qz63a Qz16c Qz6c0 Qz156 Qz9d Qz50 Qz7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz6cd Qz1272.
Definition low_growth_spec {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n heap ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma low_growth_stage {F} key off width q cap stride d:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->growth_header_offset off ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@low_growth_spec F cap stride q ->@low_growth_spec F cap stride(grow_stage key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(grow_stage_frame key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)
as(next & u & v & w & fin & Ew & _ & Space & Mu & _ & _ & _ & _ & _ & Keep & _ & Copy & _ & _ & End & Result & _).
rewrite <-Result,(Rest w fin tab next ret Rt Ew End a ltac:(lia) Apart),(Keep a (Apart off Ho)),(Copy a (or_introl High)),Mu;reflexivity.
Qed.
Lemma low_growth_finish {F} cap stride:@low_growth_spec F cap stride grow_finish.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(grow_finish_keep s t tab heap cap stride ret Entry E a);apply Apart;unfold growth_header_offset;lia.
Qed.
Theorem grow_keeps_old_words {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n heap ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert (Post:@low_growth_spec F cap stride grow_arrays).
{ unfold grow_arrays;apply (low_growth_stage _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply (low_growth_stage _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply (low_growth_stage _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply low_growth_finish. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart) end.
unfold growth_entry_any,growth_locals,has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
Lemma grow_call_header_low {F}(s t:state 64 F) tab heap cap stride next:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
has_word t(strlit "t")tab /\node_header t tab(n2w 0)next(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n cell+8<=w2n heap ->(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body)) as Dom.
destruct(grow_header_above en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap & Keep).
destruct(grow_nodes_slot en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns & Ns & Lo & Up).
split;[unfold has_word;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(grow_keeps_old_words en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w /\gas_cell mid tab off=panSem.Word w);rewrite Dom.
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+ rewrite(Keep 72 ltac:(lia));exact(Head 72 _ (or_introl eq_refl)).
+ rewrite(Keep 64 ltac:(lia));exact(Head 64 _ (or_intror(or_introl eq_refl))).
+ exact(conj Dc Cap).
+ rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
Theorem new_node_grow_low {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n cell+8<=w2n heap ->(forall off,(growth_header_offset off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord next) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qzf0.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).
destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_header_low two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)
as(Tu & Hu & (ns & (Du & Su) & Lo & Up) & Frame).
destruct(finish_unused_header u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(finish_node_footprint u finish tab next ret Tu(Hu 64 _ (or_intror(or_introl eq_refl))) End) as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+ change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+ change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
End Qz1360.

Module Qz1361.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz6c9 Qz6c2 Qz6c1 Qz183 Qz186 Qz6be Qz6c3 Qz6b7 Qz53d Qz182 Qz151 Qz54 Qz58c Qz584 Qz18c Qz17f Qz524 Qz14b Qz166 Qz153 Qz6c7 Qz6c8.
Import Qz502 Qz594 Qz52d Qz17e Qz6cc Qz184 Qz155 Qz639 Qz16b Qz150 Qz68 Qz4a.

Import Qz63a Qz16c Qz6c0 Qz156 Qz9d Qz50 Qz7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz6cd Qz1360.
Theorem new_internal_grow_low {F}(s t:state 64 F) tab heap cap stride next bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n cell+8<=w2n heap ->seg_apart cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
destruct(new_node_grow_low entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)
as(-> & _ & (ns & Ns & Lo & Up) & Keep).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Nsp:leaf_table_slot pre tab 40 ns) by exact Ns.
destruct(initialize_internal_effect pre fin tab ns next bit ret Tp (bind_same _ _ _) Bp Nsp Tail) as(Id & _ & Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Out:forall cell,w2n heap_limit<=w2n cell ->~internal_cells ns next cell).
{ intros cell High;apply(internal_cells_apart cell ns next(2*cap) Bound Rn);right;lia. }
assert(Hi40:w2n heap_limit<=w2n(tab+n2w 40)%w)by(rewrite frame_slot_offset by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact(conj Lo Up)].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,initialized_word_elsewhere by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell Low Apart;change(memory fin cell=memory s cell).
rewrite Writes,initialized_word_elsewhere by (apply(internal_cells_apart cell ns next(2*cap) Bound Rn);left;lia).
change(memory z cell=memory s cell);apply Keep;[exact Low|].
intros off O;apply header_word_apart;[unfold growth_header_offset in O;lia|exact Rt|exact Apart].
Qed.
Theorem growing_split_low {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
node_header s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
w2n a+8<=w2n heap ->seg_apart a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run Low Apart.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(new_internal_grow_low entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)
as(-> & (ns & Ns & Lo & Up) & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns))by exact(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Room:table_room tab ns ns ns 32(2*cap))by(unfold table_room;repeat split;lia).
assert(Ap:table_apart a tab ns ns ns 32(2*cap))by(unfold table_apart,seg_apart;repeat split;[exact Apart|left;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(relink_apart pre fin tab ns ns ns ni nl n p a 32(2*cap) ret Room Ap BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try (apply bind_other;[discriminate|assumption]).
- exact(Keep a Low Apart).
Qed.
Theorem crossing_pair_low {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64) size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run Low.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & Gz & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Room as(Rt & Rk & Rn & Ro);destruct Ap as(St & Sk & Sn & So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(growing_split_low pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact Low;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;
try (rewrite Ni;lia);try lia;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+ exact Next.
+ exact(proj1 Ns).
+ unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(new_leaf_apart entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.

Lemma insert_path_crossing_low_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->
linked_nodes s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run Low.
destruct(insertion_setup_linked s t insertion_allocations nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Layu:apart_insertion_layout u tab keys nodes ord pos size stride cap)
by(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:node_header u tab(n2w 0)next cap stride)
by(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:heap_ptr_at u heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(crossing_pair_low u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li) Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail Low).
- unfold has_word;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold has_word;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem comparison_low_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n a+8<=w2n heap ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large Low O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(comparison_cases_linked s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia) Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)
as[Kept|(No & f & g & d & fin & Dsm & New & Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:state_frame pre=state_frame s)by reflexivity.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':apart_insertion_layout pre tab keys nodes ord pos size stride cap)by(change(apart_insertion_layout(state_frame pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':node_header pre tab(n2w 0)next cap stride)by(change(node_header(state_frame pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':linked_nodes pre nodes(n2w size*n2w 8)%w live tag)by(change(linked_nodes(state_frame pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:heap_ptr_at pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(insert_path_crossing_low_linked pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) Mp Tp _ _ New Low).
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem populated_set_low_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n a+8<=w2n heap ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large Low O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Live Call) as (leaf & -> & Valid & _).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Same:memory st0 a=memory s a)by(change(memory(state_frame st0)a=memory(state_frame s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:heap_ptr_at st0 heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
refine(comparison_low_linked st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large Low ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Live B
ltac:(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Mst _ _ Adr _ Width Lf(B leaf Valid) _ End).
- unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qz1361.

Module Qz1362.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.

Import Qzf2.
Import Qz562 Qz561 Qz51e Qz150.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz6cd Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz6c0 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz18 Qz6c8 Qz151 Qz14e.
Import Parameters SourceSemantics.
Import Qz169 Qz155 Qz639 Qz17e Qz16b Qz1c Qz6cc.

Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.

Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.

Import Qz1273 Qz135e.
Import Qz135f Qz1361.
Theorem deletion_step_low {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_through (w2n a+8)(globals s) ->deletion_arrays_clear s tab stride a ->
memory t a=memory s a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run (hp & Hpg & Low & Up) Clear.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:table_room tab keys nodes ord stride cap)by(unfold table_room;lia).
assert(Ap:table_apart a tab keys nodes ord stride cap).
{ split;[left;lia|].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
exact(Clear keys nodes ord cap (proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _ (or_intror(or_intror(or_introl eq_refl))))) Cb). }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- assert(Empty:root_known_empty s tab)by exact(proj2 Rs).
pose proof(empty_setter_apart s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia) ltac:(lia) Lay Run) as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold seg_apart in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(internal_cells_apart a nodes next cap ltac:(lia) R3 Sn Int).
+ exact(order_slot_apart a ord pos cap ltac:(lia) R4 So Ord).
+ cbn in In;subst a;apply(header_word_apart _ tab i ltac:(lia) R1 St);reflexivity.
- apply(populated_set_low_linked s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head Nc ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Bsz Width Hpg Up Hi Fit Large Low O Rr
ltac:(intros i L;cbv beta in L;lia) ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia) Rs M T K V Run).
Qed.


Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation set_body := (function_body guestFn_htab_set).
Lemma union_setter_floor {F}(en u:state 64 F) tab low:
mapped en ->has_word en(strlit "dst")tab ->allocated_through low(globals en) ->
reached union_body en set_body u ->allocated_through low(globals u).
Proof.
intros M Dst Floor Hit.
destruct(union_setter_arguments en u tab(proj1 M) Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(allocated_through low(globals(state_frame u)));rewrite Eq.
refine(union_iteration_reached en (fun st=>allocated_through low(globals st))
(proj1 M) _ union_write_site c Floor Site eq_refl).
intros entry finish rv At Set_ R.
exact(table_run_floor entry finish set_body _ low ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M At) R Set_ (or_intror(ex_intro _ rv eq_refl))).
Qed.

Import Qz378.
Lemma low_setter_from_arrays {F}(en:state 64 F) tab keys nodes ord cap size stride (P:footprint):
mapped en ->has_word en(strlit "dst")tab ->
deletion_ready en tab keys nodes ord cap size stride ->
(forall a,P a ->allocated_through (w2n a+8)(globals en)) ->
(forall u,reached union_body en set_body u ->forall a,P a ->deletion_arrays_clear u tab stride a) ->
low_setter_obligations en tab stride P.
Proof.
intros M Dst Ready Floor Arrays u key val Hit T K V a A.
pose proof(Arrays u Hit a A)as Clear;split;[exact Clear|intros _ z rv Run].
exact(deletion_step_low u z tab keys nodes ord key a cap size stride (Word val) rv
(deletion_ready_at_setter en u tab keys nodes ord cap size stride M Dst Ready Hit)
(path_mapped _ _ _ _ M Hit) T K V Run (union_setter_floor en u tab _ M Dst (Floor a A) Hit) Clear).
Qed.
End Qz1362.

Module Qz1363.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.

Import Qzf2.
Import Qz562 Qz561 Qz51e Qz150.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz6cd Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz6c0 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz18 Qz6c8 Qz151 Qz14e.
Import Parameters SourceSemantics.
Import Qz169 Qz155 Qz639 Qz17e Qz16b Qz1c Qz6cc.

Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.

Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.

Import Qz1273 Qz135e.
Import Qz135f Qz1362.
Lemma linked_arrays_clear {F}(s:state 64 F) tab keys nodes ord pos next root size stride cap live tag a:
linked_post s tab keys nodes ord pos next root size stride cap live tag ->
cap<dimword 64 ->
seg_apart a keys ((cap+1)*stride) /\seg_apart a nodes ((cap+1)*32) /\seg_apart a ord ((cap+1)*8) ->
deletion_arrays_clear s tab stride a.
Proof.
intros(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _) Small Apart k n o c K N O C Limit.
rewrite (proj2 Ks) in K;rewrite (proj2 Ns) in N;rewrite (proj2 Os) in O.
rewrite (proj2(Head 80 (n2w cap) ltac:(auto))) in C.
injection K as <-;injection N as <-;injection O as <-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
now subst c.
Qed.
Theorem deletion_step_arrays {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_through (w2n a+8)(globals s) ->deletion_arrays_clear s tab stride a ->
deletion_arrays_clear t tab stride a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run (base & Base & Low & _) Clear.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Apart:seg_apart a keys ((cap+1)*stride) /\seg_apart a nodes ((cap+1)*32) /\seg_apart a ord ((cap+1)*8)).
{ destruct Post as(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _).
exact(Clear keys nodes ord cap (proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _ (or_intror(or_intror(or_introl eq_refl))))) Cb). }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
exact(linked_arrays_clear t tab keys nodes ord pos' next' root' size stride cap _ _ a Post' Small Apart).
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ exact(linked_arrays_clear t tab keys nodes ord pos next root size stride cap _ _ a Same Small Apart).
+ destruct Arr as(_ & _ & _ & B1 & B2 & _).
rewrite Hpg in Base;injection Base as <-.
apply(linked_arrays_clear t tab hp ns os _ _ root' size stride (2*cap) _ _ a Post' Small2).
unfold seg_apart;repeat split;left;lia.
Qed.

Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation set_body := (function_body guestFn_htab_set).
Theorem union_setter_arrays {F}(en u:state 64 F) tab keys nodes ord cap size stride a:
mapped en ->has_word en(strlit "dst")tab ->
deletion_ready en tab keys nodes ord cap size stride ->
allocated_through (w2n a+8)(globals en) ->deletion_arrays_clear en tab stride a ->
reached union_body en set_body u ->deletion_arrays_clear u tab stride a.
Proof.
intros M Dst Ready Floor Init Hit.
destruct(union_setter_arguments en u tab(proj1 M) Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(deletion_arrays_clear (state_frame u) tab stride a);rewrite Eq.
refine(union_iteration_reached en (fun st=>deletion_arrays_clear st tab stride a)
(proj1 M) _ union_write_site c Init Site eq_refl).
intros entry finish rv At Set_ R.
destruct(union_setter_arguments en entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _).
exact(deletion_step_arrays entry finish tab keys nodes ord key a cap size stride (Word val) rv
(deletion_ready_at_setter en entry tab keys nodes ord cap size stride M Dst Ready At)
(path_mapped _ _ _ _ M At) T K V Set_ (union_setter_floor en entry tab _ M Dst Floor At) R).
Qed.

Lemma initial_deletion_arrays {F}(en:state 64 F) tab keys nodes ord cap size stride parent a:
deletion_ready en tab keys nodes ord cap size stride ->
scratch_table_order tab keys nodes ord parent stride cap ->
w2n a+8<=scratchStart ->
(forall ns,gas_cell en tab 40=panSem.Word ns ->w2n ns<scratchStart ->
deletion_arrays_clear en tab stride a) ->
deletion_arrays_clear en tab stride a.
Proof.
intros(k & n & o & pos & next & root & tag & c & Post & _ & _ & _ & _ & _ & _ & Cb & _ & _ & _ & _ & _ & _ & Place)
(Lo & ON & NK & KT & TP) Low Heap.
destruct Place as[(-> & -> & -> & -> & _)|(_ & _ & NO & (hp & _ & End & Hi))].
- apply(linked_arrays_clear en tab keys nodes ord pos next root size stride cap _ _ a Post
ltac:(change(dimword 64)with 18446744073709551616;lia)).
unfold seg_apart;repeat split;left;lia.
- destruct Post as(_ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
apply(Heap n (proj2 Ns));change(w2n hp<=scratchStart)in Hi;lia.
Qed.
End Qz1363.

Module Qz1364.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz127b Qz133b.
Import Qz133e Qz1347 Qz1348 Qzf21 Qze67 Qzf0c Qz133f.
Import Qzf26.
Import Qzd7b Qz3d2 Qz149 Qz6f5 Qz48a.
Import Qz55 Qz12d2 Qz5d5.


Import Qz1349 Qz378 Qzf27 Qz12d4 Qzf3d.
Import Qz895.
Import Qzf52 Qzef6 Qzebc Qz131a Qz719 Qz18d Qz486.
Import Qz134a.
Import Qz135d Qz135c Qz135a Qz1323.
Import Qz1353 Qz1350 Qz1277 Qz134d Qz1321 Qz1359 Qz6ba Qz70f Qz1273 Qz6c0 Qz653.
Import Qz135e.

(* The parent's log vector owned apart from the success layout cells, at every state with the given memory.
   Weaker than scratch_log_vector: the data may be heap-backed after a grow. *)
Definition parent_log_owned {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=
forall (x:state 64 F),memory x=memory s ->forall hp old fresh warm,
indexed_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
owned_merge_log x parent (parent_log_cells bs tx msg ((old++fresh)++warm) parent).




Lemma parent_log_owned_same {F}(s u:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:
memory u=memory s ->parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Mu Own x Mx;exact(Own x(eq_trans Mx Mu)). Qed.
End Qz1364.

Module Qz1365.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz127b Qz133b.
Import Qz133e Qz1347 Qz1348 Qzf21 Qze67 Qzf0c Qz133f.
Import Qzf26.
Import Qzd7b Qz3d2 Qz149 Qz6f5 Qz48a.
Import Qz55 Qz12d2 Qz5d5.


Import Qz1349 Qz378 Qzf27 Qz12d4 Qzf3d.
Import Qz895.
Import Qzf52 Qzef6 Qzebc Qz131a Qz719 Qz18d Qz486.
Import Qz134a.
Import Qz135d Qz135c Qz135a Qz1323.
Import Qz1353 Qz1350 Qz1277 Qz134d Qz1321 Qz1359 Qz6ba Qz70f Qz1273 Qz6c0 Qz653.
Import Qz135e.
Import Qz135f.
Import Qz1362 Qz3ab.
Import Qz1363.
Import Qz1351.
Import Qz1364.
Lemma union_entry_floor {F}(s en:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
mapped s ->indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reached incorporate_success_call s (function_body guestFn_htab_union_into) en ->
allocated_through (w2n hp)(globals en).
Proof.
intros M ((Ptr & _ & Limit & _) & _) Visit.
exact(reached_success_cursor s en _ hp M Ptr Limit Visit (proj1(proj2(proj2 collection_observers)))).
Qed.
End Qz1365.

Module Qz1366.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz32a Qz14a Qzd2 Qz1e Qz1 Qzef Qz54 Qz6f5.
Open Scope N_scope.

Import Qz8c Qz2b2 Qz3e4 Qz17c Qz8b1.
Local Abbreviation root := incorporate_success_call.
Local Abbreviation union := (function_body guestFn_htab_union_into).
Definition deletion_call := Call (Some(None,None)) (strlit "htab_union_into")
[gas_load (strlit "ev") 136; child_gas_load 136].
Definition named_union (f:funname) := bool_decide (f=strlit "htab_union_into").
Definition union_header (p:prog 64) := match p with
| Dec a One (panLang.Load One (Op Add [Var Local b;_])) (Dec i One _ _) =>
bool_decide (a=strlit "cap" /\ b=strlit "src" /\ i=strlit "i")
| _=>false end.
Definition union_call (p:prog 64) := match p with
| Call _ f _ | DecCall _ _ f _ _ => named_union f
| _ => false end.
Definition deletion_site (p:prog 64) := match p with
| Call _ f (panLang.Load One (Op Add [Var Global k;_])::_) =>
named_union f && bool_decide (k=strlit "ev")
| _=>false end.
Definition outside_merge f:=leaves_active f && negb(bool_decide(f=strlit "merge_tx_into_block" \/ f=strlit "incorporate_tx_into_block" \/ f=strlit "process_withdrawals")).
Example deletion_checks :
forallb (declaration_origin union_header named_union) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent union_header (fun _=>false)) (fun _=>true)) (functions guestAst)=true /\
forallb (excluded_entry (fun p=>union_call p && negb(deletion_site p)) outside_merge) (functions guestAst)=true /\
guest_sites deletion_site root=[deletion_call] /\
keeps_key(strlit "ev")leaves_active root=true /\
FLOOKUP guest_table (strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.
Theorem deletion_destination {F}(start en:state 64 F) parent dst :
code start=guest_table -> active_child start parent ->
reached root start union en -> has_word en (strlit "dst") dst ->
exists caller, reached root start deletion_call caller /\ memory en=memory caller /\
memaddrs caller (parent+n2w 136)%w /\ dst=load_table(memory caller)parent 136.
Proof.
intros Code Ev R D. destruct deletion_checks as(Decl & Parents & Closed & Sites & Check & Fn).
destruct(reached_incoming union_header (fun _=>false) named_union Decl Parents
root start en union Code eq_refl eq_refl R eq_refl)
as(site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:union_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(excluded_reach _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(reached_selected _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ Code Check At)) Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller (gas_load(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller (child_gas_load 136))as[src|]eqn:S;[|discriminate].
injection Args as <-.
unfold gas_load in T;cbn[eval]in T;rewrite(gas_address_eval caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word (memory caller)(parent+n2w 136)%w)in T;injection T as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ At),Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists caller;split;[exact At|split;[reflexivity|split;[exact Dom|]]].
unfold has_word in D;cbn[locals set_locals]in D.
change (Some(ValWord(load_table(memory caller)parent 136))=Some(ValWord dst))in D.
now injection D.
Qed.
End Qz1366.

Module Qz1367.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz32a Qz14a Qzd2 Qz1e Qz1 Qzef Qz54 Qz6f5.
Open Scope N_scope.

Import Qz8c Qz2b2 Qz3e4 Qz17c Qz8b1.
Import Qz1366 Qz1d0.
Local Abbreviation root:=incorporate_success_call.
Definition log_count_store:=Store (gas_addr(strlit "ev")96)
(Op Add [gas_load(strlit "ev")96;child_gas_load 96]).
Definition deletion_end:=Seq deletion_call (panLang.Return(Const(n2w 0))).
Definition deletion_part(p:prog 64):=match p with
|Seq (Store _ _) (Seq c _) |Seq c (panLang.Return _) =>deletion_site c
|_=>deletion_site p end.
Example deletion_tail_checks:
forallb (declaration_origin deletion_part (fun _=>false)) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent deletion_part (immediate_mark deletion_part)) (fun _=>true))
(functions guestAst)=true /\
guest_sites (immediate_mark deletion_part) root=[Seq log_while log_loop_tail;log_loop_tail;deletion_end].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.
Lemma deletion_parent {F}(start s:state 64 F)p:
code start=guest_table ->reached root start p s ->deletion_part p=true ->
exists q u,reached root start q u /\child_run q u p s /\
(q=Seq log_while log_loop_tail \/q=log_loop_tail \/q=deletion_end).
Proof.
intros Code R Part. destruct deletion_tail_checks as(Decl & Parents & Sites).
destruct(reached_incoming deletion_part (immediate_mark deletion_part) (fun _=>false)
Decl Parents root start s p Code eq_refl eq_refl R Part)
as(q & u & At & Edge & [Mark|(f & args & ls & rt & Bad & _)]).
2:discriminate Bad.
pose proof(reached_selected _ _ _ _ _ Code At Mark)as Found.
rewrite Sites in Found;exists q,u;split;[exact At|split;[exact Edge|]].
destruct Found as[<-|[<-|[<-|[]]]];auto.
Qed.

Theorem deletion_loop_origin {F}(start caller:state 64 F):
code start=guest_table ->reached root start deletion_call caller ->
exists s mid,reached root start (Seq log_while log_loop_tail)s /\
evaluate(log_while,s)=(None,mid) /\evaluate(log_count_store,mid)=(None,caller).
Proof.
intros C R.
assert(E:reached root start deletion_end caller).
{ destruct(deletion_parent start caller _ C R eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;assumption. }
assert(T:exists mid,reached root start log_loop_tail mid /\evaluate(log_count_store,mid)=(None,caller)).
{ destruct(deletion_parent start caller _ C E eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;exists u;split;assumption. }
destruct T as(mid & Tail & Store).
destruct(deletion_parent start mid _ C Tail eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;exists u,mid;split;[exact A|split;assumption].
Qed.
End Qz1367.

Module Qz1368.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz4f.
Import Qz134e Qz134f Qz1044 Qz1043 Qz710.
Import Qz1350 Qz1351 Qz1d0 Qz479 Qz5f3 Qz477 Qz478 Qz55 Qz473 Qz48f Qz491 Qz48e Qz707 Qz17c Qz3e4 ProtectedGlobal Qze3.
Import Qz1352.
(* The scratch deletion table can lie below the parent. Growth allocates
   only below scratchStart, so the parent address is unnecessary here. *)
Theorem append_scratch_protected {F}(s t:state 64 F)parent entry cursor rv (P:footprint):
mapped s ->frame_record parent ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->
owned_merge_log s parent P ->has_word s(strlit "e")parent ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
owned_merge_log t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP (l & data & count & cap & Pub & Words & Floor & Head & Pos & Fit & Top & Sep) E Log Run.
pose proof Fr as(Parent & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(appended_log_header s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia) Size E Log Pub Words Run)as(Header & Count & End & Stored & Grew).
destruct Words as(Base & N & Cap).
assert(Slot:returning_log_slot s l P).
{ apply(log_slot_from_layout s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read [A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros -> Span a Read [Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(log_append_after_slot s t parent entry l rv P (proj1 M) E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold gas_cell;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read [Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.

Theorem returned_scratch_traversal {F}(start s t:state 64 F)parent hp (P:footprint):
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->
reached incorporate_success_call start log_while s ->owned_merge_log s parent P ->
evaluate(log_while,s)=(None,t) ->owned_merge_log t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>owned_merge_log u parent P /\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->I x ->I y).
{ intros x y Data (Owned & Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(owned_log_memory x y parent P Mem Owned)|now rewrite Mem]. }
refine(preserves_ordinary_while incorporate_success_call start I log_loop_guard log_loop_body Same eq_refl _ s None t At (conj Initial (fun _ _=>eq_refl)) Run Logic.I).
unfold log_loop_body,log_parts_after_repayment;cbn[fst snd];apply preserves_seq.
- apply preserves_plain_call;[exact Same|reflexivity|].
intros x body ls rt r z Site (Owned & Keep) Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check Site)) Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _ [_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x (Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x (strlit "log_append")(strlit "e")(strlit "log")(function_body guestFn_log_append) _ body ls rt ltac:(discriminate) Fn (proj1 Mx) Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached incorporate_success_call start (function_body guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(reached_success_cursor start _ _ hp M Hp Limit AtBody (proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:has_word en(strlit "e")parent)by(unfold en,has_word;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(append_scratch_protected en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia) Pub Owned Earg Lg Body)as(Post & Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(evm_safe_callee_sound 18 (strlit "log_append")(proj2(proj2(proj2 repayment_syntax))) v _ _ _ Def (set_locals ls(dec_clock x)) z exn (proj1 Mx) Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@read_only_observation F _ memory_globals (fun _=>false) _ _ _ x z r (path_code _ _ (proj1 M) _ _ Site) Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qz1368.

Module Qz1369.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Import Qzddd Qz1305 Qz8b1.
Import Qz1321 Qz378 Qz670.
Import Qz6a8 Qz6aa Qze9a Qz1322 Qz1340 Qz1341 Qze9b Qzef6 Qzf0c Qz1336 Qz48c Qz133f.
Import Qz10 Qzc Qze93 Qzde Qz1342 Qz1323 Qzed2.
Import Qzd3 Qz1331 Qz1327 Qz134b Qz134c Qz486 Qz131a Qz711 Qz2b2 Qz127b.
Import Qz134d Qz4f.
Import Qz134e Qz134f Qz1044 Qz1043 Qz710.
Import Qz1350 Qz1351 Qz1d0 Qz479 Qz5f3 Qz477 Qz478 Qz55 Qz473 Qz48f Qz491 Qz48e Qz707 Qz17c Qz3e4 ProtectedGlobal Qze3.
Import Qz1352.
Import Qz1368 Qz1277 Qz1279 Qz1273 Qz6ba Qz3ab.
Lemma deletion_log_band {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:
heap_ptr_at s hp ->deletion_ready s tab ok onodes oo oc size stride ->
scratch_table_order tab ok onodes oo parent stride oc ->
forall a,bounded_deletion_cell s tab a ->
w2n a+8<=w2n hp \/ (scratchStart<=w2n a /\ w2n a<w2n tab+88).
Proof.
intros Hp (keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(Low & OEnd & NEnd & KEnd & Tab) a [Header|(ns & c & Small & V & C & Range)].
- right;change(w2n heap_limit)with scratchStart in Hi;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:gas_cell s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-;subst c.
destruct Place as[(_ & -> & _ & -> & L & _)|(_ & _ & End & h & H & Bound & _)].
+ right;change(w2n heap_limit)with scratchStart in L;lia.
+ left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Definition deletion_log_cells {F}(s:state 64 F)(tab parent:word 64):footprint:=fun a=>
a=(parent+n2w 88)%w \/a=(parent+n2w 136)%w \/bounded_deletion_cell s tab a.
End Qz1369.

Module Qz136a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz127b Qz133b.
Import Qz133e Qz1347 Qz1348 Qzf21 Qze67 Qzf0c Qz133f.
Import Qzf26.
Import Qzd7b Qz3d2 Qz149 Qz6f5 Qz48a.
Import Qz55 Qz12d2 Qz5d5.


Import Qz1349 Qz378 Qzf27 Qz12d4 Qzf3d.
Import Qz895.
Import Qzf52 Qzef6 Qzebc Qz131a Qz719 Qz18d Qz486.
Import Qz134a.
Import Qz135d Qz135c Qz135a Qz1323.
Import Qz1353 Qz1350 Qz1277 Qz134d Qz1321 Qz1359 Qz6ba Qz70f Qz1273 Qz6c0 Qz653.
Import Qz135e.
Import Qz135f.
Import Qz1362 Qz3ab.
Import Qz1363.
Import Qz1351.
Import Qz1365 Qz1279 Qz1c7.
Import Qz1366.
Import Qz1364.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=
let dst:=load_table(memory s)parent 136 in
forall caller,reached incorporate_success_call s deletion_call caller ->
memaddrs caller (parent+n2w 136)%w ->
memory caller (parent+n2w 136)%w=memory s (parent+n2w 136)%w /\
exists keys nodes ord cap size stride,deletion_ready s dst keys nodes ord cap size stride /\
scratch_table_order dst keys nodes ord parent stride cap /\
(forall a,bounded_deletion_cell s dst a ->memory caller a=memory s a) /\
(forall ns,gas_cell s dst 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,lookup_layout_cell bs tx msg items a ->deletion_arrays_clear s dst stride a).
End Qz136a.

Module Qz136b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f Qz81 Qz8f.
Import Qz325.
Import Qz54.
Import Qz487 Qz1310 Qze93 Qze6f Qz1303 Qz12fe Qz8b1 Qz2c2 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz2e2 Qz1b3 Qz1b9 Qze3 Qze1.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314 Qz4a.
Import Qz713 Qz492 Qz494 Qz48c Qz2ac Qz1316 Qz2dd.
Import Qz2c8 Qz496 Qz2b5 Qz17b Qz17c Qz2b2 Qzd4 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz127b Qz133b.
Import Qz133e Qz1347 Qz1348 Qzf21 Qze67 Qzf0c Qz133f.
Import Qzf26.
Import Qzd7b Qz3d2 Qz149 Qz6f5 Qz48a.
Import Qz55 Qz12d2 Qz5d5.


Import Qz1349 Qz378 Qzf27 Qz12d4 Qzf3d.
Import Qz895.
Import Qzf52 Qzef6 Qzebc Qz131a Qz719 Qz18d Qz486.
Import Qz134a.
Import Qz135d Qz135c Qz135a Qz1323.
Import Qz1353 Qz1350 Qz134d Qz1321 Qz1359 Qz6ba Qz70f Qz1273 Qz6c0 Qz653.
Import Qz135e.
Import Qz135f.
Import Qz1362 Qz3ab.
Import Qz1363.
Import Qz1351.
Import Qz1365 Qz1279 Qz1c7.
Import Qz1366.
Import Qz1367 Qz1369 Qz136a Qz1277 Qz1d0 Qz159 Qz4f.
Import Qz1368 Qz1352.

(* Loop sites in ownership form: the parent's log vector is owned apart from the deletion cells (its data
   may live in the heap after a grow), instead of the scratch-only order data >= dst+88. *)
Definition owned_loop_sites {F}(s:state 64 F)bs tx msg items parent:=
let dst:=load_table(memory s)parent 136 in
owned_merge_log s parent (deletion_log_cells s dst parent) /\
(forall entry,reached incorporate_success_call s (Seq log_while log_loop_tail) entry ->
forall a,outside_refund parent a ->memory entry a=memory s a) /\
exists keys nodes ord cap size stride,deletion_ready s dst keys nodes ord cap size stride /\
scratch_table_order dst keys nodes ord parent stride cap /\
(forall ns,gas_cell s dst 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,lookup_layout_cell bs tx msg items a ->deletion_arrays_clear s dst stride a).

Lemma owned_sites_from_loop {F}(start:state 64 F)parent hp bs tx msg items:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
owned_loop_sites start bs tx msg items parent ->
parent_deletion_sites start bs tx msg items parent.
Proof.
intros M Fr Ev Hp Lim (Own & Pre & keys & nodes & ord & cap & size & stride & R & Order & Arrays);unfold parent_deletion_sites;intros caller Call Dom.
set(dst:=load_table(memory start)parent 136) in *.
set(P:=deletion_log_cells start dst parent).
destruct(deletion_loop_origin start caller (proj1 M) Call)as(entry & mid & At & Loop & Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
pose proof(deletion_log_band start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n heap_limit)with scratchStart in Lim.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Low:forall a,bounded_deletion_cell start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:owned_merge_log entry parent P)by exact(repayment_keeps_owned_log start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(returned_scratch_traversal start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n heap_limit);exact Lim) Bp
ltac:(left;reflexivity) AL Owned Loop)as(_ & Keep).
assert(Out:forall a,P a ->outside_refund parent a).
{ intros a A i I E;cbn in I;
assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_ & _ & _ & _ & Check & _).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check AT)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|split;[|exact Arrays]]].
intros a A;apply All;now right;right.
Qed.
End Qz136b.

Module Qz136c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qz50 Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63 Qz3ab Qz1270.
Import Qz1275 Qz1278 Qz1279 Qz1273 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz1352 Qz718 Qz6b1 Qz1369 Qz1350 Qz134e Qz378 Qz1044 Qz159.
Open Scope N_scope.
Local Opaque evaluate.

(* A suspended frame's refund packet in ownership form: its deletion table (handle at +136, ready, scratch
   order of the original arrays) and its log vector owned apart from the deletion cells. *)
Definition owned_packet {F}(s:state 64 F)(p:word 64):=exists tab keys nodes ord cap size stride,
gas_cell s p 136=panSem.Word tab /\deletion_ready s tab keys nodes ord cap size stride /\
scratch_table_order tab keys nodes ord p stride cap /\owned_merge_log s p (deletion_log_cells s tab p).




(* Consumer side: at the dispatch state u (same memory and memaddrs as s, heap floor no lower) the packet
   gives the ownership and readiness parts of owned_loop_sites. *)
Theorem owned_packet_parts {F}(s u:state 64 F) parent:
owned_packet s parent ->memory u=memory s ->memaddrs u=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals u)) ->
let dst:=load_table(memory u)parent 136 in
owned_merge_log u parent (deletion_log_cells u dst parent) /\
exists keys nodes ord cap size stride,deletion_ready u dst keys nodes ord cap size stride /\
scratch_table_order dst keys nodes ord parent stride cap.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own) Mem Dom Mono dst.
assert(Dst:dst=tab)by(unfold dst,load_table;rewrite Mem;change(theWord(gas_cell s parent 136)=tab);rewrite P136;reflexivity).
rewrite Dst;split.
- assert(Cells:deletion_log_cells u tab parent=deletion_log_cells s tab parent)
by(unfold deletion_log_cells,bounded_deletion_cell,gas_cell;rewrite Mem;reflexivity).
rewrite Cells;exact(owned_log_memory s u parent _ Mem Own).
- exists keys,nodes,ord,cap,size,stride;split;[|exact Order].
apply(bounded_deletion_frame s u tab keys nodes ord cap size stride R Dom Mono).
intros a _;rewrite Mem;reflexivity.
Qed.

(* The cells an ownership-form packet reads: the deletion cells (handles +88/+136, table header, live nodes)
   and the log vector header. *)
Definition owned_packet_cell {F}(s:state 64 F)(p a:word 64):=
(exists tab,gas_cell s p 136=panSem.Word tab /\deletion_log_cells s tab p a) \/
(exists l,gas_cell s p 88=panSem.Word l /\exists i,List.In i [0;8;16] /\a=(l+n2w i)%w).

Lemma deletion_cells_transfer {F}(s t:state 64 F) tab p:
w2n tab+88<=dimword 64 ->(forall a,bounded_deletion_cell s tab a ->memory t a=memory s a) ->
forall a,deletion_log_cells t tab p a <->deletion_log_cells s tab p a.
Proof.
intros Room Keep.
assert(H40:gas_cell t tab 40=gas_cell s tab 40)by(unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by lia;lia).
assert(H80:gas_cell t tab 80=gas_cell s tab 80)by(unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by lia;lia).
intros a;unfold deletion_log_cells,bounded_deletion_cell;rewrite H40,H80;tauto.
Qed.

Theorem owned_packet_frame {F}(s t:state 64 F) p:
owned_packet s p ->memaddrs t=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell s p a ->memory t a=memory s a) ->owned_packet t p.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & (l & data & count & c & P88 & (V0 & V8 & V16) & Rest)) Dom Mono Keep.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,deletion_log_cells s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,bounded_deletion_cell s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i)by(intros i I;unfold gas_cell;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(bounded_deletion_frame s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|]].
exists l,data,count,c;split;[unfold gas_cell;rewrite Del by(left;reflexivity);exact P88|].
split;[unfold vector_words;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl & Lp & Pos & Fit & Span & Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(deletion_cells_transfer s t tab p Room Bd x));exact Px|exact Wx].
Qed.
End Qz136c.

Module Qz136d.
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
Import Qz3 Qz5 Qz1 Qz4d Qz67 Qz2b6 Qz9e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2be Qz6b5 Qzd4 Qz8c.
Import Parameters.
Import Qz6ba Qz50 Qz51 Qz68 Qz154.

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
Import Qz5 Qz1 Qz4d Qz4e Qz67 Qz9e Qz50.
Import alignment.

Import Qz2b6 Qz6bb Qz6bc Qz4e.

Import Qz6bd.
Theorem scratch_deletion_constructor_cursor {F}(s t:state 64 F)fp sp ret:
code s=guest_table ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 4) ->
evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof. exact(scratch_deletion_constructor_full s t fp sp ret). Qed.
End Qz136d.

Module Qz136e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import Qz1275 Qz136d.

(* published_deletion_aligned plus the scratch cursor at the table's original ord array. *)
Definition published_cursor_aligned {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab /\w2n tab+88<=w2n child /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\scratch_below t fp ord) /\
(empty_word t ->gas_cell t child 136=panSem.Word tab).

Lemma bound_cursor_aligned {F}:constructor_post (@published_cursor_aligned F) table_binding.
Proof.
intros s t child msg ret M (fp & sp & Fp & Sp & Ord) E Msg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & rv & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in Call end.
destruct(scratch_table_initial_count entry z fp sp (n2w 20)(n2w 4)rv (proj1 M) eq_refl eq_refl Fp Sp (proj1 Ord) Call)as(tab & -> & Count).
destruct(scratch_table_region entry z fp sp (n2w 20)(n2w 4)(ValWord tab) (proj1 M) eq_refl eq_refl Fp Sp (proj1 Ord) Call)
as(base & low & [= <-] & Lo & Hi & Ext & G & _).
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st) in Put end.
assert(Ew:has_word pre(strlit "e")child /\has_word pre(strlit "del")tab /\has_word pre(strlit "msg")msg)
by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew & Dw & Mw).
destruct(stored_word pre u _ (Var Local(strlit "del")) _ _ (increment_eval pre _ child (n2w 136) Ew) Dw Put)as(_ & Pub & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & Gu).
assert(Eu:has_word u(strlit "e")child)by(unfold has_word;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite frame_slot_offset by lia;lia).
destruct(saved_deletion_count u last fp tab child (tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last & Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(scratch_deletion_constructor_cursor entry z fp sp (ValWord tab) (proj1 M) Floor (proj1 Ord) Fp Sp eq_refl eq_refl Call)as(tab' & keys & nodes & ord & [= <-] & At & An & Layout & Fields & Cur & Fo).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split;[unfold scratch_table_order in *;intuition lia|split].
+ intros i w In;pose proof In as Bound;assert(i<=80)by(unfold deletion_header_words in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as <- <-;lia).
change(memory last (tab+n2w i)%w=panSem.Word w).
destruct(saved_deletion_count u last fp tab child (tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite frame_slot_offset by lia;lia) Tail)as(_ & Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
+ pose proof Layout as(L1 & L2 & L3 & L4 & L5);pose proof Ord as(O1 & O2);cbn in L2,L3,L4.
assert(Au2:scratch_below u fp ord).
{ exists ord;rewrite Gu;change(globals pre)with(globals z);split;[rewrite G,!FLOOKUP_UPDATE;auto|split;[exact Cur|lia]]. }
destruct(saved_deletion_count u last fp ord child tab ret Mu Au2 Eu Room ltac:(lia) Tail)as(Last2 & _).
exact Last2.
- intros(w & End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 1) after_table_store _ u last _ (proj1 Mu) Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x & X & Y & H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last (child+n2w 136)%w=panSem.Word tab).
rewrite(saved_deletion_handle u last fp child (child+n2w 136)%w ret Mu Ar (ex_intro _ w End) Eu).
+ exact Pub.
+ intros k [<-|[]];exists msg;unfold has_word;rewrite L;exact Mw.
+ split;[rewrite frame_slot_offset by lia;lia|reflexivity].
+ exact Tail.
Qed.

Theorem frame_new_cursor_aligned {F}(s t:state 64 F) msg ret:
mapped s ->has_word s(strlit "msg")msg ->evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order(w2n child)(globals t) /\handler_frame_cells child /\published_cursor_aligned t child.
Proof.
apply(frame_new_observation published_cursor_aligned).
apply(constructor_prefix_post _ 4 after_bitmap eq_refl eq_refl).
exact bound_cursor_aligned.
Qed.

(* frame_open: the new frame's continuation record lies below the original ord array of its deletion table. *)
Theorem frame_open_cursor {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec tab fp,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\
FLOOKUP(globals t)frame_key=Some(ValWord fp) /\w2n tab+88<=w2n child /\(empty_word t ->gas_cell t child 136=panSem.Word tab) /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\w2n rec+104<=w2n ord).
Proof.
intros Map Ev Cont K Msg E.
destruct(frame_open_record_order s t ret (proj1 Map) E) as(_ & saved & CurSaved & EndOrder).
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_cursor_aligned entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & tab & fp & (sp & Fp & Sp & Ord) & Head & Fresh & Pub).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Fl:exists fl,(exists sp',FLOOKUP(globals u)frame_key=Some(ValWord fp) /\FLOOKUP(globals u)scratch_key=Some(ValWord sp') /\w2n fp<=w2n sp'<=w2n fl) /\
w2n fl<=w2n tab /\(scratchStart<=w2n fp ->exists keys nodes ord,fl=ord /\aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell u tab i=panSem.Word w))).
{ destruct(N.le_gt_cases scratchStart (w2n fp))as[Floor|No].
- destruct(Fresh Floor)as(keys & nodes & ord & At & An & Geom & Fields & (sp2 & Fp2 & Sp2 & Ord2)).
exists ord;split;[exists sp2;exact(conj Fp2(conj Sp2 Ord2))|split;[unfold scratch_table_order in Geom;cbn in Geom;lia|]].
intros _;exists keys,nodes,ord;auto.
- exists tab;split;[exists sp;exact(conj Fp(conj Sp Ord))|split;[lia|intros H;lia]]. }
destruct Fl as(fl & (sp' & Fpu & Spu & Ordu) & FlTab & FlFresh).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n fl) /\ (forall a,w2n fl<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_above_cursor v z fl child parent kind msg ret Cv (ex_intro _ fp (ex_intro _ sp' (conj Fpu(conj Spu Ordu)))) (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Gap) & Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved)) in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as <-.
pose proof(proj1 Cells)as Room.
assert(Gfp:FLOOKUP(globals z)frame_key=FLOOKUP(globals v)frame_key).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 4) frame_open_tail _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child,ptr,tab,fp;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
split;[exact(eq_trans Gfp Fp)|split;[exact Head|split]].
- intros(w & End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 4) frame_open_tail _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
change(memory z (child+n2w 136)%w=panSem.Word tab);rewrite Keep;[apply Pub;exists w;exact End|rewrite frame_slot_offset by lia;lia].
- intros Floor;destruct(FlFresh Floor)as(keys & nodes & ord & -> & At & An & Geom & Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|split;[exact Geom|split;[|exact Gap]]]].
intros i w In;pose proof In as Bound;assert(i<=80)by(unfold deletion_header_words in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as <- <-;lia).
change(memory z (tab+n2w i)%w=panSem.Word w);rewrite Keep;[exact(Fields i w In)|rewrite frame_slot_offset by lia;lia].
Qed.
End Qz136e.

Module Qz136f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qz50 Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63 Qz3ab Qz1270.
Import Qz1275 Qz1278 Qz1279 Qz1273 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz1352 Qz718 Qz6b1 Qz1369 Qz1350 Qz134e Qz378 Qz1044 Qz159.

Import Qz136c Qz136e.
Open Scope N_scope.
Local Opaque evaluate.

(* A frame pair's refund packet: owned_packet with the frame's continuation record below the original
   ord array of its deletion table (a static bound; the arrays may later relocate). *)
Definition pair_packet {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,
gas_cell s p 136=panSem.Word tab /\deletion_ready s tab keys nodes ord cap size stride /\
scratch_table_order tab keys nodes ord p stride cap /\owned_merge_log s p (deletion_log_cells s tab p) /\
w2n r+104<=w2n ord /\(forall l,gas_cell s p 88=panSem.Word l ->w2n tab+88<=w2n l).

Lemma pair_owned {F}(s:state 64 F) p r:pair_packet s p r ->owned_packet s p.
Proof. intros(tab & keys & nodes & ord & cap & size & stride & A & B & C & D & _ & _);exists tab,keys,nodes,ord,cap,size,stride;auto. Qed.




(* Seed at the reached frame_open of the actual program. *)
Local Transparent guest_table.
Theorem installed_pair_packet input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call(set_clock k s0)(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->guest_arenas t ->empty_word t ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\handler_frame_cells child /\
(w2n child<=scratchEnd ->pair_packet t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=guest_table)by(change(code s0=guest_table);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(path_code _ _ Code _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(declaration_domain _ _ _ D)]).
assert(Prev:continuation_word s)by(apply(installed_frame_words input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D At ltac:(cbn;auto))as(parent & Ev).
destruct(frame_open_cursor s t parent kind msg ret M Ev Prev Kind Msg Run)
as(child & rec & tab & f & -> & _ & Cur & _ & Cells & Key & Ext & Pub & Fresh).
destruct(frame_open_log_table s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run Empty)as(c & Eq & _ & (l & data & tab' & L88 & L0 & L136 & Ord)).
injection Eq as <-.
rewrite(Pub Empty)in L136;injection L136 as <-.
destruct(frame_open_publishes_logs s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run)
as(c & rec' & Eq & _ & _ & _ & _ & (l' & data' & (fp' & Below) & D32 & L24 & G88 & G0 & G8 & G16)).
injection Eq as <-.
rewrite G88 in L88;injection L88 as <-;rewrite G0 in L0;injection L0 as <-.
pose proof Arena as(hp & fp & sp & (Hpg & Fp & Sp) & (Lo & HpHi & Low & _)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as <-.
destruct Below as(sp' & Fp' & Sp' & Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as <-.
assert(Heap:allocated_through sourceBase(globals t))by(exists hp;split;[exact Hpg|split;[exact Lo|rewrite limit_val,<-scratch_val;exact HpHi]]).
assert(Mt:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi.
destruct(Fresh Low)as(keys & nodes & ord & Al & An & Order & Fields & Rb).
pose proof(fresh_deletion_ready t tab keys nodes ord child Mt Order Fields Al An Hi Heap)as R.
pose proof(proj1 Cells)as Room.
pose proof(deletion_log_band t child hp tab keys nodes ord 4 20 24 Hpg R Order)as Band.
exists tab,keys,nodes,ord,4,20,24;split;[exact(Pub Empty)|split;[exact R|split;[exact Order|split;[|split;[exact Rb|]]]]].
2:{ intros l2 L2;rewrite G88 in L2;injection L2 as <-;lia. }
exists l',data',0,4;split;[exact G88|split;[exact(conj G0(conj G8 G16))|]].
split;[lia|split;[exact L24|split;[lia|split;[lia|split;[lia|]]]]].
pose proof Ord as Tab.
intros x Px Wx.
assert(Wl:w2n data'<=w2n x).
{ destruct Wx as[(i & I & ->)|(Wl & _)];[|exact Wl].
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia. }
destruct Px as[->|[->|B]].
- rewrite frame_slot_offset in Wl by lia;destruct Wx as[(i & I & E)|(_ & Wh)].
+ apply(f_equal (@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in E by lia;lia.
+ rewrite frame_slot_offset in Wh by lia;lia.
- rewrite frame_slot_offset in Wl by lia;destruct Wx as[(i & I & E)|(_ & Wh)].
+ apply(f_equal (@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in E by lia;lia.
+ rewrite frame_slot_offset in Wh by lia;lia.
- destruct(Band x B)as[H|H];lia.
Qed.

(* Every cell a pair packet reads is either a relocated heap cell below the heap pointer, or lies at or
   above the pair's continuation record (so above any younger frame). *)
Lemma deletion_cell_floor {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:
heap_ptr_at s hp ->deletion_ready s tab ok onodes oo oc size stride ->
scratch_table_order tab ok onodes oo parent stride oc ->
forall a,bounded_deletion_cell s tab a ->w2n a+8<=w2n hp \/w2n oo<=w2n a.
Proof.
intros Hp (keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(Low & OEnd & NEnd & KEnd & Tab) a [Header|(ns & c & Small & V & C & Range)].
- right;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:gas_cell s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-;subst c.
destruct Place as[(_ & -> & _ & -> & L & _)|(_ & _ & End & h & H & Bound & _)].
+ right;lia.
+ left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Theorem pair_cells_above {F}(s:state 64 F) p r hp:
pair_packet s p r ->heap_ptr_at s hp ->frame_record p ->
forall a,owned_packet_cell s p a ->w2n a+8<=w2n hp \/w2n r+104<=w2n a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh) Hp (Pf & Roof & _) a A.
change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Off:forall i,i<=136 ->w2n(p+n2w i)%w=w2n p+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_cell_floor s p hp tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;lia].
- pose proof(Lh l L)as Tl.
destruct Own as(l' & data & count & c & L' & _ & Sl & Lp & _).
rewrite L in L';injection L' as <-.
right;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz136f.

Module Qz1370.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qz50 Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63 Qz1270.
Import Qz1275 Qz1278 Qz1273 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz718 Qz6b1 Qz134e Qz378 Qz1044.



Import Qz136c Qz136f Qz1368 Qz1352 Qz4f Qz159 Qz1369 Qz1279 Qz1350.
Import Qz76 Qz334 Qz3ab Qz335 Qz64c.
Open Scope N_scope.
Local Opaque evaluate.

Definition log_heap_helpers:=map strlit ["memcpy";"lst_push"].
Definition log_heap_table:=fold_left add_arena_routine log_heap_helpers allocator_only.
Example log_heap_checked:arena_check log_heap_table (function_body guestFn_log_append)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem log_append_floor {F} low:@credit_effect(allocated_through low) F (function_body guestFn_log_append).
Proof.
refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ log_heap_checked).
exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) log_heap_helpers
allocator_only (allocator_heap_floor low)).
Qed.

Lemma owned_footprint_iff {F}(s:state 64 F) p (P Q:footprint):
(forall a,Q a ->P a) ->owned_merge_log s p P ->owned_merge_log s p Q.
Proof.
intros Sub(l & data & count & cap & A & B & C & D & E & G & H & Disj);exists l,data,count,cap.
repeat(split;[assumption|]);intros x Qx W;exact(Disj x(Sub x Qx)W).
Qed.

(* The active frame's own packet survives a LOG append into its log. *)
Theorem active_log_packet {F}(s t:state 64 F) ev rec entry cursor rv:
pair_packet s ev rec ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->pair_packet t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh) M Fr Hp Lim E Log Run.
set(P:=deletion_log_cells s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity) Own E Log Run)as(Own' & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t))
by(intros low A;exact(log_append_floor low s t _ M A Run I)).
assert(Bd:forall a,bounded_deletion_cell s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(bounded_deletion_frame s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|]]]].
- apply(owned_footprint_iff t ev P);[|exact Own'].
intros a A;exact(proj1(deletion_cells_transfer s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold gas_cell in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
End Qz1370.

Module Qz1371.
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
Import Qz1044 Qz1128 Qz1043 Qz710 Qz378 Qz159 Qz4f Qz18 Qz4a Qz51 Qz50 Qzd4 Qz3 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition vector_storage_frame {F}(s:state 64 F)l(P:footprint):=exists hp data n cap,
heap_ptr_at s hp /\vector_words s l data n cap /\0<cap /\n<=cap /\w2n l+24<=w2n data /\
w2n data+8*cap<=w2n hp<=w2n heap_limit /\forall a,P a ->
w2n a+8<=w2n hp /\(w2n a+8<=w2n l \/ w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).

Theorem pushed_vector_storage_frame {F}(s z t:state 64 F)l P key e rv value:
mapped s ->vector_storage_frame s l P ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
vector_storage_frame t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M (hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep) Run.
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
assert(Protected:returning_log_slot s l P).
{ apply(log_slot_from_layout s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 rv M Heap Limit ltac:(lia) Size ltac:(lia) eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(pushed_log_header s z l data hp n cap rv M Heap Limit Fit Size (conj B(conj Len K)) Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
injection Value as <-.
intros writer Val Write.
destruct(stored_word writer t (Var Local key)e _ value (bind_same _ _ _) Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n(if n<?cap then hp else heap_next hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' & Size' & Head' & End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt(if n<?cap then hp else heap_next hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists (if n<?cap then hp else heap_next hp(n2w(8*cap*2))),base,(n+1),capacity;split.
+ unfold heap_ptr_at;rewrite(proj2(store_keeps_bindings _ _ _ _ Write));exact Frontier.
+ split.
* destruct New as(B' & N' & K');unfold vector_words,gas_cell in *.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,frame_slot_offset in Clash by(pose proof(w2n_lt base);lia);lia.
* split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & HD & DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End Qz1371.

Module Qz1372.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qz50 Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz718 Qz6b1 Qz134e Qz378 Qz1044.



Import Qz136c Qz136f Qz1368 Qz1352 Qz4f Qz159 Qz1369 Qz1279 Qz1350.
Import Qz76 Qz334 Qz3ab Qz335 Qz64c.

Import Qz1370 Qz135f Qz1363 Qz1273 Qz6c0 Qz1270.
Open Scope N_scope.
Local Opaque evaluate.

(* The frame's log data stays clear of its deletion table: above the table header while in scratch, and
   (once grown into the heap) allocated and apart from the table's current arrays. *)
Definition data_clear {F}(s:state 64 F)(p tab:word 64) stride:=forall l data c,
gas_cell s p 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->gas_cell s l 16=panSem.Word(n2w c) ->c<dimword 64 ->
(scratchStart<=w2n data ->w2n tab+88<=w2n data) /\
(w2n data<scratchStart ->forall i,i<c ->allocated_through(w2n data+8*i+8)(globals s) /\deletion_arrays_clear s tab stride(n2w(w2n data+8*i))).

Lemma clear_not_node {F}(s:state 64 F) tab ok on oo oc size stride (a x ns:word 64) c:
deletion_ready s tab ok on oo oc size stride ->deletion_arrays_clear s tab stride a ->
w2n a<=w2n x<w2n a+8 ->
c<134217728 ->gas_cell s tab 40=panSem.Word ns ->gas_cell s tab 80=panSem.Word(n2w c) ->
w2n ns<=w2n x ->w2n x<w2n ns+(c+1)*32 ->False.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & _) Clear Ax Small N40 C80 Lo Hi.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & _ & _ & Os).
destruct(Clear keys ns ord c (proj2 Ks) N40 (proj2 Os) C80 Small)as(_ & Apart & _).
unfold seg_apart in Apart;lia.
Qed.

Lemma ready_heap {F}(s:state 64 F) tab ok on oo oc size stride:
deletion_ready s tab ok on oo oc size stride ->exists hp,heap_ptr_at s hp /\w2n hp<=w2n heap_limit.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (hp & H & _ & B) & _).
exists hp;split;[exact H|exact B].
Qed.

Theorem setter_keeps_packet {F}(s t:state 64 F) ev tab keys nodes ord cap size stride b value ret:
gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab keys nodes ord cap size stride ->
scratch_table_order tab keys nodes ord ev stride cap ->
owned_merge_log s ev (deletion_log_cells s tab ev) ->(forall l,gas_cell s ev 88=panSem.Word l ->w2n tab+88<=w2n l) ->
data_clear s ev tab stride ->mapped s ->frame_record ev ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t ev 136=panSem.Word tab /\deletion_ready t tab keys nodes ord cap size stride /\
owned_merge_log t ev (deletion_log_cells t tab ev) /\(forall l,gas_cell t ev 88=panSem.Word l ->w2n tab+88<=w2n l) /\
data_clear t ev tab stride.
Proof.
intros P136 R Order Own Lh Clear M Fr T K V Run.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(deletion_step s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(Rt & Dom).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(w2n_lt ev)as Evb.
change(w2n heap_limit)with scratchStart in *.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
{ intros a A;apply(deletion_step_keep s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
- change(w2n heap_limit)with scratchStart;lia.
- unfold table_apart,seg_apart;repeat split;right;lia. }
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(K88:gas_cell t ev 88=gas_cell s ev 88)by(unfold gas_cell;apply Keep;rewrite Off by lia;lia).
assert(K136:gas_cell t ev 136=gas_cell s ev 136)by(unfold gas_cell;apply Keep;rewrite Off by lia;lia).
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t))
by(intros low A;exact(setter_keeps_frontier low s t _ M A Run I)).
destruct Own as(l & data & count & c & L88 & (V0 & V8 & V16) & Sl & Lp & Pos & Fit & Span & Disj).
pose proof(Lh l L88)as Tl.
assert(KL:forall i,i<=16 ->gas_cell t l i=gas_cell s l i)by(intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia).
assert(ClearT:data_clear t ev tab stride).
{ intros l' d' c' A88 A0 A16 Cb;rewrite K88 in A88;rewrite L88 in A88;injection A88 as <-.
rewrite KL in A0,A16 by lia.
destruct(Clear l d' c' L88 A0 A16 Cb)as(Sc & Hp);split;[exact Sc|].
intros Low i Ri;destruct(Hp Low i Ri)as(Al & Cl);split;[exact(Mono _ Al)|].
apply(deletion_step_arrays s t tab keys nodes ord b _ cap size stride value ret R M T K V Run);[|exact Cl].
rewrite w2n_n2w,N.mod_small;[exact Al|destruct Al as(h & _ & Hb & Hl);change(w2n heap_limit)with 2952790016 in Hl;change(dimword 64)with 18446744073709551616;lia]. }
destruct(ready_heap t tab keys nodes ord cap size stride Rt)as(hp2 & Hp2 & HpHi).
change(w2n heap_limit)with scratchStart in HpHi.
split;[unfold gas_cell in *;rewrite K136;exact P136|split;[exact Rt|split;[|split;[|exact ClearT]]]].
- exists l,data,count,c;split;[rewrite K88;exact L88|split;[unfold vector_words;rewrite !KL by lia;exact(conj V0(conj V8 V16))|]].
repeat(split;[assumption|]).
intros x Px Wx.
destruct Px as[->|[->|B]];[exact(Disj _ (or_introl eq_refl) Wx)|exact(Disj _ (or_intror(or_introl eq_refl)) Wx)|].
assert(Lx:w2n tab+88<=w2n x \/(w2n data<scratchStart /\w2n data<=w2n x<w2n data+8*c)).
{ destruct Wx as[(i & I & ->)|(Wl & Wh)].
- left;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
- destruct(N.le_gt_cases scratchStart (w2n data))as[Sd|Hd].
+ left;pose proof(proj1(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia)) Sd);lia.
+ right;lia. }
destruct Lx as[Hi|(Hd & Lo & Hi)].
+ destruct(deletion_log_band t ev hp2 tab keys nodes ord cap size stride Hp2 Rt Order x B)as[H|H];lia.
+ set(i:=(w2n x-w2n data)/8).
assert(Ix:8*i<=w2n x-w2n data<8*i+8)by(unfold i;pose proof(N.div_mod(w2n x-w2n data)8 ltac:(lia));pose proof(N.mod_lt(w2n x-w2n data)8 ltac:(lia));lia).
assert(Ic:i<c)by(unfold i in *;lia).
destruct(proj2(ClearT l data c ltac:(rewrite K88;exact L88) ltac:(rewrite KL by lia;exact V0) ltac:(rewrite KL by lia;exact V16) ltac:(change(dimword 64)with 18446744073709551616;lia)) Hd i Ic)as((h & Hh & Hb) & Cl).
change(w2n heap_limit)with scratchStart in Hb.
assert(Aw:w2n(n2w(w2n data+8*i):word 64)=w2n data+8*i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct B as[Hdr|(ns & c2 & Small & N40 & C80 & Rlo & Rhi)].
* lia.
* apply(clear_not_node t tab keys nodes ord cap size stride _ x ns c2 Rt Cl ltac:(rewrite Aw;lia) Small N40 C80 Rlo Rhi).
- intros l' A;rewrite K88 in A;exact(Lh l' A).
Qed.
End Qz1372.

Module Qz1373.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz718 Qz6b1 Qz134e Qz378 Qz1044.



Import Qz136c Qz136f Qz1368 Qz1352 Qz1369 Qz1279 Qz1350.
Import Qz76 Qz334 Qz3ab Qz335 Qz64c.

Import Qz1370 Qz135f Qz1363 Qz1273 Qz6c0 Qz1270.

Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz68 Qzd1.
Import Qz710 Qz1371 Qz8f Qz18 Qz67 Qz40.
Import Qz1128 Qz159 Qz4f Qz4a Qz2b5 Qz1321 Qze97 Qzc08.
Import Qz1372 Qz134f Qz1d0.
Open Scope N_scope.
Local Opaque evaluate.

(* log_append moves the heap pointer past a grown buffer. *)
Theorem log_append_growth {F}(s t:state 64 F) ev l hp n cap rv:
mapped s ->has_word s(strlit "e")ev ->gas_cell s ev 88=panSem.Word l ->
gas_cell s l 8=panSem.Word(n2w n) ->gas_cell s l 16=panSem.Word(n2w cap) ->n<=cap ->16*cap<dimword 64 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
exists stop,heap_ptr_at t stop /\w2n hp+(if n<?cap then 0 else 16*cap)<=w2n stop<=w2n heap_limit.
Proof.
intros M E List Len K Fit Size H Limit Run.
pose proof(proj1 M:code s=guest_table)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 slot M H Limit
ltac:(change(dimword 64)with 18446744073709551616 in *;lia) Fit ltac:(change(dimword 64)with 18446744073709551616 in *;lia)
eq_refl eq_refl Len K Call)as(Frontier & Gain).
exists(if n<?cap then hp else heap_next hp(n2w(8*cap*2)));split.
- unfold heap_ptr_at in *;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(if n<?cap then hp else heap_next hp(n2w(8*cap*2))))).
rewrite(proj2(store_keeps_bindings _ _ _ _ Put));exact Frontier.
- destruct(n<?cap);lia.
Qed.

(* Any slot between the heap pointer and the scratch arena is clear of a ready table's current arrays. *)
Lemma fresh_slot_clear {F}(s:state 64 F) tab ok on oo oc size stride p hp a:
deletion_ready s tab ok on oo oc size stride ->scratch_table_order tab ok on oo p stride oc ->
heap_ptr_at s hp ->w2n hp<=w2n a ->w2n a+8<=scratchStart ->deletion_arrays_clear s tab stride a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(S1 & S2 & S3 & S4 & S5) Hp Lo Up k n o c Kc Nc' Oc Cc Small.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ks)in Kc;rewrite(proj2 Ns)in Nc';rewrite(proj2 Os)in Oc.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in Cc.
injection Kc as <-;injection Nc' as <-;injection Oc as <-;injection Cc as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
subst c;unfold seg_apart.
destruct Place as[(Ek & En & Eo & Ec & _ & _)|(Sk & KE & NO & h & H & Bound & _)].
- subst;lia.
- change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Theorem append_keeps_clear {F}(s t:state 64 F) ev tab keys nodes ord cap size stride entry cursor rv:
gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab keys nodes ord cap size stride ->
scratch_table_order tab keys nodes ord ev stride cap ->owned_merge_log s ev (deletion_log_cells s tab ev) ->
data_clear s ev tab stride ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->data_clear t ev tab stride.
Proof.
intros P136 R Order Own Clear M Fr Hp Lim E Log Run.
set(P:=deletion_log_cells s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity) Own E Log Run)as(_ & Keep).
assert(Hdr:forall i,i<88 ->gas_cell t tab i=gas_cell s tab i).
{ intros i I;unfold gas_cell;apply Keep;right;right;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Tr:forall a,deletion_arrays_clear s tab stride a ->deletion_arrays_clear t tab stride a).
{ intros a C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). }
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t))
by(intros low A;exact(log_append_floor low s t _ M A Run I)).
destruct Own as(l & data & count & c & L88 & (V0 & V8 & V16) & Sl & Lp & Pos & Fit & Span & Disj).
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(appended_log_header s t ev entry l data cursor count c rv M Hp Lim ltac:(change(w2n heap_limit)with scratchStart;exact Sl) Pos Fit Span
ltac:(change(dimword 64)with 18446744073709551616;lia) Size E Log L88 (conj V0(conj V8 V16)) Run)as(Header & Count & End & Stored & Grew).
destruct(log_append_growth s t ev l cursor count c rv M E L88 V8 V16 Fit Size Hp Lim Run)as(stop & Hs & Gain).
intros l' d' c' A88 A0 A16 Cb.
assert(Ll:l'=l).
{ unfold gas_cell in A88;rewrite Keep in A88 by(left;reflexivity);change(gas_cell s ev 88=panSem.Word l')in A88;rewrite L88 in A88;injection A88 as <-;reflexivity. }
subst l'.
destruct Header as(H0 & H8 & H16).
rewrite H0 in A0;injection A0 as <-.
change(w2n heap_limit)with scratchStart in *.
destruct(count<?c)eqn:Room.
- assert(H16':gas_cell t l 16=panSem.Word(n2w c))by exact H16;rewrite H16' in A16.
assert(Ec:(n2w c:word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c'.
destruct(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))as(Sc & Hc);split;[exact Sc|].
intros Low i Ri;destruct(Hc Low i Ri)as(Al & Cl);exact(conj(Mono _ Al)(Tr _ Cl)).
- assert(H16':gas_cell t l 16=panSem.Word(n2w(2*c)))by exact H16;rewrite H16' in A16.
specialize(Grew eq_refl);change(w2n heap_limit)with scratchStart in Grew.
assert(Ec:(n2w(2*c):word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c'.
split;[intros Bad;lia|intros _ i Ri].
split.
+ exists stop;split;[exact Hs|split;[lia|change(w2n heap_limit)with scratchStart;lia]].
+ apply Tr;apply(fresh_slot_clear s tab keys nodes ord cap size stride ev cursor _ R Order Hp);
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1373.

Module Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz325 Qzd4 Qz8c Qz18 Qzde Qzf2 Qz461 Qz466 Qz3b9 Qz3d2 Qz3d1 Qz486 Qz2b4 Qz489 Qzd3.
Open Scope N_scope.

Import Qz704 Qz4b6 Qz3be Qz705.
Inductive nested_frames : word 64 ->list(word 64) ->list(word 64*word 64) ->Prop:=
| single_frame ev root:frame_record ev ->w2n root+104<=w2n ev ->nested_frames root [] [(ev,root)]
| allocated_child root stack parent prev tail child rec:
nested_frames root stack ((parent,prev)::tail) ->frame_record child ->w2n child+280<=w2n prev ->
w2n rec+104<=w2n child ->nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail).

Lemma nested_frame_geometry root stack fs:nested_frames root stack fs ->
match fs with []=>False |(ev,rec)::tail=>separated_records ev rec tail /\ record_chain_band ev rec root stack end.
Proof.
intro Frames;induction Frames as[ev root Frame Gap|root stack parent prev tail child rec Old IH Frame Below Gap].
- split;[split;[exact Frame|split;[exact Gap|intros f I;contradiction]]|split;[now left|intros r I;contradiction]].
- destruct IH as(Geo & Root & Older).
pose proof(parent_cells_above parent prev tail (w2n prev) Geo (N.le_refl _))as Above.
split.
+ split;[exact Frame|split;[exact Gap|]].
refine(footprint_implies _ _ _ _ Above);intros a Bound;split;[right|];lia.
+ destruct Geo as((Lo & End & Al) & ParentGap & _).
change(w2n parent+280<=2965299200) in End.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Extend:forall p,record_band parent prev p ->record_band child rec p).
{ intros p [->|(Upper & Space)];right;lia. }
split;[exact(Extend _ Root)|intros p [->|I];[now left|exact(Extend _ (Older _ I))]].
Qed.




Import Qz3 Qz5 Qz1 Qz63 Qz4a Qz610.
Theorem open_nested_child {F}(s t:state 64 F) root stack parent prev tail kind msg sp ret:
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n prev ->
nested_frames root stack ((parent,prev)::tail) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail).
Proof.
intros M (hp & fp & scratch & (_ & Fp & Sp) & _ & _ & Floor & Order & _) Ev Cur K Msg S Below Stack Run.
rewrite S in Sp;injection Sp as <-.
destruct(nested_frame_geometry _ _ _ Stack)as((Parent & Gap & _) & _).
destruct(frame_open_separation s t parent fp sp ret (proj1 M) Ev Fp S Floor Order ltac:(lia) Parent Run)
as(child & Ret & Kid & Place & _).
destruct(frame_open_record_gap s t parent kind msg ret M Ev (ex_intro _ prev Cur) K Msg Run)
as(actual & rec & A & EvT & RecT & End);rewrite Ret in A;injection A as <-.
exists child,rec;split;[exact Ret|split;[exact EvT|split;[exact RecT|]]].
apply allocated_child;try assumption;lia.
Qed.
End Qz1374.

Module Qz1375.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qz50 Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63 Qz3ab Qz1270.
Import Qz1275 Qz1278 Qz1279 Qz1273 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz1352 Qz718 Qz6b1 Qz1369 Qz1350 Qz134e Qz378 Qz1044 Qz159.


Import Qz136c Qz136e Qz136f Qz1374 Qz3d2.
Open Scope N_scope.
Local Opaque evaluate.

(* Companion over the suspended tail of the frame chain: every suspended pair carries its refund packet. *)



Lemma nested_records_above root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r /\frame_record p.
Proof.
intros N;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E.
induction N as[ev0 root Frame Gap|root stack parent prev tail0 child rec0 Old IH Frame Below Gap];intros ev rec tail E;
injection E as E1 E2 E3;subst;[intros p r[]|].
pose proof(nested_frame_geometry _ _ _ Old)as((Fp & Pg & _) & _).
intros p r [Eq|In];[injection Eq as <- <-;split;[exact Below|exact Fp]|].
destruct(IH parent prev tail0 eq_refl p r In)as(Hi & Fr);split;[lia|exact Fr].
Qed.

(* Transport: a step that keeps memory at and above the active frame's top, the heap cells the packets
   read below the heap pointer, memaddrs, and the heap floor keeps every tail packet. *)
End Qz1375.

Module Qz1376.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz718 Qz6b1 Qz134e Qz378 Qz1044.



Import Qz136c Qz136f Qz1368 Qz1352 Qz1369 Qz1279 Qz1350.
Import Qz76 Qz334 Qz3ab Qz335 Qz64c.

Import Qz1370 Qz135f Qz1363 Qz1273 Qz6c0 Qz1270.

Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz68 Qzd1.
Import Qz710 Qz1371 Qz8f Qz18 Qz67 Qz40.
Import Qz1128 Qz159 Qz4f Qz4a Qz2b5 Qz1321 Qze97 Qzc08.

Import Qz1372 Qz134f Qz1d0 Qz1373 Qz1375 Qz1374 Qz136e.
Open Scope N_scope.
Local Opaque evaluate.

(* The refund packet of a frame pair together with its log data clearance. *)
Definition full_packet {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,
gas_cell s p 136=panSem.Word tab /\deletion_ready s tab keys nodes ord cap size stride /\
scratch_table_order tab keys nodes ord p stride cap /\owned_merge_log s p (deletion_log_cells s tab p) /\
w2n r+104<=w2n ord /\(forall l,gas_cell s p 88=panSem.Word l ->w2n tab+88<=w2n l) /\data_clear s p tab stride.

Lemma full_pair {F}(s:state 64 F) p r:full_packet s p r ->pair_packet s p r.
Proof. intros(tab & keys & nodes & ord & cap & size & stride & A & B & C & D & E & G & _);exists tab,keys,nodes,ord,cap,size,stride;auto 8. Qed.

Lemma clear_transfer {F}(s t:state 64 F) tab stride a:
(forall i,i<88 ->gas_cell t tab i=gas_cell s tab i) ->deletion_arrays_clear s tab stride a ->deletion_arrays_clear t tab stride a.
Proof. intros Hdr C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). Qed.

Theorem full_packet_frame {F}(s t:state 64 F) p r:
full_packet s p r ->memaddrs t=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell s p a ->memory t a=memory s a) ->full_packet t p r.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & (l & data & count & c & P88 & (V0 & V8 & V16) & Rest) & Rb & Lh & Clear) Dom Mono Keep.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,deletion_log_cells s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,bounded_deletion_cell s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i)by(intros i I;unfold gas_cell;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
assert(Hdr:forall i,i<88 ->gas_cell t tab i=gas_cell s tab i)by(intros i I;unfold gas_cell;apply Bd;left;rewrite frame_slot_offset by lia;lia).
assert(K88:gas_cell t p 88=gas_cell s p 88)by(unfold gas_cell;apply Del;left;reflexivity).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(bounded_deletion_frame s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split]]]].
- exists l,data,count,c;split;[rewrite K88;exact P88|].
split;[unfold vector_words;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl & Lp & Pos & Fit & Span & Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(deletion_cells_transfer s t tab p Room Bd x));exact Px|exact Wx].
- intros l' L;rewrite K88 in L;exact(Lh l' L).
- intros l' d' c' A88 A0 A16 Cb;rewrite K88,P88 in A88;injection A88 as <-.
rewrite Hd in A0,A16 by(cbn;auto).
destruct(Clear l d' c' P88 A0 A16 Cb)as(Sc & Hc);split;[exact Sc|].
intros Lo i Ri;destruct(Hc Lo i Ri)as(Al & Cl);exact(conj(Mono _ Al)(clear_transfer s t tab stride _ Hdr Cl)).
Qed.

(* The active frame's direct writers: LOG appends and htab_set into its own table. *)
Theorem full_log_append {F}(s t:state 64 F) ev rec entry cursor rv:
full_packet s ev rec ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->full_packet t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Clear) M Fr Hp Lim E Log Run.
pose proof(append_keeps_clear s t ev tab keys nodes ord cap size stride entry cursor rv P136 R Order Own Clear M Fr Hp Lim E Log Run)as ClearT.
set(P:=deletion_log_cells s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity) Own E Log Run)as(Own' & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t))
by(intros low A;exact(log_append_floor low s t _ M A Run I)).
assert(Bd:forall a,bounded_deletion_cell s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(bounded_deletion_frame s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split;[|exact ClearT]]]]].
- apply(owned_footprint_iff t ev P);[|exact Own'].
intros a A;exact(proj1(deletion_cells_transfer s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold gas_cell in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.

Theorem full_table_set {F}(s t:state 64 F) ev rec b value ret:
full_packet s ev rec ->mapped s ->frame_record ev ->has_word s(strlit "t")(load_table(memory s)ev 136) ->
has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->full_packet t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Clear) M Fr T K V Run.
assert(Tt:has_word s(strlit "t")tab)by(unfold load_table in T;change(theWord(gas_cell s ev 136))with(load_table(memory s)ev 136)in T;unfold load_table in T;change(memory s(ev+n2w 136)%w)with(gas_cell s ev 136)in T;rewrite P136 in T;exact T).
destruct(setter_keeps_packet s t ev tab keys nodes ord cap size stride b value ret P136 R Order Own Lh Clear M Fr Tt K V Run)
as(P' & R' & Own' & Lh' & Clear').
exists tab,keys,nodes,ord,cap,size,stride;auto 8.
Qed.

(* Seed at the reached frame_open of the actual program. *)
Local Transparent guest_table.
Theorem installed_full_packet input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call(set_clock k s0)(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->guest_arenas t ->empty_word t ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\handler_frame_cells child /\
(w2n child<=scratchEnd ->full_packet t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=guest_table)by(change(code s0=guest_table);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(path_code _ _ Code _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(declaration_domain _ _ _ D)]).
assert(Prev:continuation_word s)by(apply(installed_frame_words input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D At ltac:(cbn;auto))as(parent & Ev).
destruct(installed_pair_packet input ctxt s0 k s t kind msg ret D At Kind Msg Run Arena Empty)as(child & rec & -> & Cur & Cells & Pk).
destruct(frame_open_log_table s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run Empty)as(c & Eq & _ & (l & data & tab' & L88 & L0 & L136 & Ord)).
injection Eq as <-.
destruct(frame_open_publishes_logs s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run)
as(c & rec' & Eq & _ & _ & _ & _ & (l' & data' & (fp' & Below) & D32 & L24 & G88 & G0 & G8 & G16)).
injection Eq as <-.
rewrite G88 in L88;injection L88 as <-;rewrite G0 in L0;injection L0 as <-.
pose proof Arena as(hp & fp & sp & (Hpg & Fp & Sp) & (Lo & HpHi & Low & _)).
destruct Below as(sp' & Fp' & Sp' & Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as <-.
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi;destruct(Pk Hi)as(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh).
rewrite P136 in L136;injection L136 as <-.
exists tab,keys,nodes,ord,cap,size,stride;split;[exact P136|split;[exact R|split;[exact Order|split;[exact Own|split;[exact Rb|split;[exact Lh|]]]]]].
intros l2 d2 c2 A88 A0 A16 Cb;rewrite G88 in A88;injection A88 as <-;rewrite G0 in A0;injection A0 as <-.
split;[intros _;exact Ord|intros Bad;lia].
Qed.

(* Tail companion with full packets. *)
Definition tail_full {F}(s:state 64 F)(tail:list(word 64*word 64)):=forall p r,List.In(p,r)tail ->full_packet s p r.

Theorem tail_full_frame {F}(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r a,List.In(p,r)tail ->owned_packet_cell s p a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
tail_full t tail.
Proof.
intros N Pk Hp Dom Mono High Heap p r In.
destruct(nested_records_above _ _ _ _ _ N p r In)as(Above & Fr).
apply(full_packet_frame s t p r (Pk p r In) Dom Mono).
intros a A;destruct(pair_cells_above s p r hp (full_pair s p r (Pk p r In)) Hp Fr a A)as[H|H].
- exact(Heap p r a In A H).
- apply High;lia.
Qed.

(* Push: the active pair joins the tail; pop: the head leaves it. *)
Lemma tail_full_push {F}(s:state 64 F) ev rec tail:full_packet s ev rec ->tail_full s tail ->tail_full s((ev,rec)::tail).
Proof. intros A T p r [E|In];[injection E as <- <-;exact A|exact(T p r In)]. Qed.
End Qz1376.

Module Qz1377.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz718 Qz6b1 Qz134e Qz378 Qz1044.



Import Qz136c Qz136f Qz1368 Qz1352 Qz1369 Qz1279 Qz1350.
Import Qz76 Qz334 Qz3ab Qz335 Qz64c.

Import Qz1370 Qz135f Qz1363 Qz1273 Qz6c0 Qz1270.

Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz68 Qzd1.
Import Qz710 Qz1371 Qz8f Qz18 Qz67 Qz40.
Import Qz1128 Qz159 Qz4f Qz4a Qz2b5 Qz1321 Qze97 Qzc08.

Import Qz1372 Qz134f Qz1d0 Qz1373 Qz1375 Qz1374 Qz136e.

Import Qz1376 Qz670.
Open Scope N_scope.
Local Opaque evaluate.

(* A frame's relocated deletion arrays (keys..order, contiguous in the heap) as one reserved segment. *)
Definition relocated_segment {F}(s:state 64 F)(p b:word 64)(len:N):=exists tab keys nodes ord cap,
gas_cell s p 136=panSem.Word tab /\gas_cell s tab 32=panSem.Word keys /\gas_cell s tab 40=panSem.Word nodes /\
gas_cell s tab 48=panSem.Word ord /\gas_cell s tab 80=panSem.Word(n2w cap) /\cap<134217728 /\w2n nodes<scratchStart /\
b=keys /\w2n keys+len=w2n ord+(cap+1)*8.

(* Every heap cell a packet reads lies inside its relocated segment. *)
Theorem packet_heap_reserved {F}(s:state 64 F) p r hp a:
pair_packet s p r ->frame_record p ->heap_ptr_at s hp ->owned_packet_cell s p a ->w2n a+8<=w2n hp ->
exists b len,relocated_segment s p b len /\contained_word b len a.
Proof.
intros(tab & ok & on & oo & oc & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A Below.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof R as(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Order as(S1 & S2 & S3 & S4 & S5).
pose proof(ready_heap s tab ok on oo oc size stride R)as(h & Hh & HhLim).
unfold heap_ptr_at in Hp,Hh;rewrite Hp in Hh;injection Hh as <-.
change(w2n heap_limit)with scratchStart in *.
pose proof(w2n_lt p)as Pb.
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|[Hdr|(ns & c & Small & V & C & Lo & Up)]]].
+ exfalso;assert(w2n(p+n2w 88)%w=w2n p+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia);lia.
+ exfalso;assert(w2n(p+n2w 136)%w=w2n p+136)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia);lia.
+ exfalso;lia.
+ pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
rewrite(proj2 Ns)in V;injection V as <-;subst c.
destruct Place as[(Ek & En & Eo & Ec & _ & _)|(Sk & KE & NO & h2 & H2 & Bound & _)].
* exfalso;subst;lia.
* unfold heap_ptr_at in Hp;rewrite Hp in H2;injection H2 as <-.
exists keys,(w2n ord+(cap+1)*8-w2n keys);split.
-- exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[lia|split;[reflexivity|lia]]]]]]]].
-- unfold contained_word;lia.
- exfalso;destruct Own as(l' & data & count & c & L' & _ & Sl & Lp & _).
rewrite L in L';injection L' as <-.
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

(* Tail transport with the heap premise stated over reserved segments. *)
Theorem tail_full_reserved {F}(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
tail_full t tail.
Proof.
intros N Pk Hp Dom Mono High Seg.
apply(tail_full_frame s t root stack ev rec tail hp N Pk Hp Dom Mono High).
intros p r a In A Below.
destruct(nested_records_above _ _ _ _ _ N p r In)as(_ & Fr).
destruct(packet_heap_reserved s p r hp a (full_pair s p r (Pk p r In)) Fr Hp A Below)as(b & len & Rs & Cw).
exact(Seg p r b len In Rs a Cw).
Qed.
End Qz1377.

Module Qz1378.
Import Base.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Qz3 Qz11b0 Qz68b Qz683 Qzebc Qzed5 Qzd4 Qz184 Qz189 Qz16b Qzc08 Qz66e Qz18 Qz4f Qz159 Qze96 Qzc06 Qze97 Qz1.
Open Scope N_scope.
Theorem resident_query_truncate_result {F}(s t:state 64 F)hp row key value ret:
let a:=table_arrays_at row in let tab:=table_address row in let bytes:=table_bytes row in
truncate_row s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride row)key bytes ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp row \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row row hp nodes order).
Proof.
intros a tab bytes R H Al Hi Q M T K V Run.
assert(Values:owned_terminal_table s tab(n2w bytes*n2w 8)%w(fun _=>True)).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
exists(array_nodes a),next;split;[exact Nodes|split;[apply Head;right;left;reflexivity|intros i v Low Tag Val;exact Logic.I]]. }
exact(proj1(valued_set_resident_key s t hp row key value ret(fun _=>True) R H Al Hi Q M T K V Logic.I Values Run)).
Qed.
End Qz1378.

Module Qz1379.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd65 Qz662 Qzef0 Qz128b Qzed5 Qz184 Qz55 Qz128d Qzf13 Qz128c Qz1291 Qz66e Qze97 Qz1292 Qz670 Qzc08 Qzf79 Qz159 Qzebc.

Import Qzd4 Qz3 Qz1 Qz18 Qzdf2 Qz6a5 Qz4f.

Open Scope N_scope.

Import Qz663 Qz1378 Qzc06 Qz66e Qz662 Qzda9 Qzf79.
Definition resident_read_key (hp:word 64) r key:=let a:=table_arrays_at r in
resident_table_query(table_address r)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r).
Lemma widen_resident_read_key hp stop r key:
resident_read_key hp r key ->w2n hp<=w2n stop ->resident_read_key stop r key.
Proof.
intros(Foot & End & Apart) Grow;split;[|split;[lia|exact Apart]].
intros addr Word;destruct(Foot addr Word);split;[lia|assumption].
Qed.
Lemma relocated_resident_read_key {F}(t:state 64 F)stop r keys nodes order key:
let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in
resident_table_query(table_address r)keys(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r) ->
w2n keys<=w2n stop ->truncate_row t stop q ->resident_read_key stop q key.
Proof.
intros a q (Foot & End & _) Grow ((Base & Width & Str & Min & Ak & An & Ao & Roof & pos & next & live & slots & Lay & Rest) & Shape).
split.
- intros addr Word;destruct(Foot addr Word)as(B & H);split;[lia|exact H].
- split;[change(w2n key+table_bytes r<=w2n stop);lia|].
exact(query_before_arrays t (table_address q) keys nodes order pos (table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))key Lay Foot End).
Qed.
Theorem runtime_resident_read_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
resident_read_key stop target key /\table_address target=table_address r /\
table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Q Map T K V Run.
apply(runtime_read_set_result s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret
(fun stop target=>resident_read_key stop target key)Tables Member Field Ready Ptr Align Limit);try assumption.
- intros;apply(widen_resident_read_key hp);assumption.
- destruct(resident_query_truncate_result s t hp r key value ret Ready Ptr Align Limit Q Map T K V Run)as[Same|(ns & ord & stop & Next & Al & Grown)];[now left|].
destruct(setter_layout_globals s t hp ret Map Ptr Align Limit Run)as(_ & top & H & _ & Span).
unfold heap_ptr_at in H,Next;rewrite Next in H;injection H as <-.
right;exists ns,ord,stop;exact(conj Next(conj Al(conj Grown(relocated_resident_read_key t stop r hp ns ord key Q (proj1 Span) Grown)))).
Qed.
End Qz1379.

Module Qz137a.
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
Import alignment.

Import Qzd4 Qz3 Qz1 Qz158 Qzf81 Qz54a Qzf80 Qzeb8 Qz128b Qzf7f Qzeb3 Qzed4 Qz18 Qzee1 Qzee5 Qze94 Qz1291 Qz1379 Qze96 Qze97 Qz5 Qz54b Qzc08 Qz159 Qzc06 Qzebc Qz4f.
Import Qz1293 Qz128c Qzf13.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* A reusable layout with a null free-list head has the stronger
   allocation invariant required at the four read-mark fields. *)
Lemma null_pool {F}(s:state 64 F)tab nodes next live slots:
gas_cell s tab 72=Word(n2w 0) ->free_node_pool s tab nodes next live slots ->slots=[].
Proof.
intros Zero((_ & Cell) & _ & Valid & _).
destruct slots as[|a rest];[reflexivity|].
change(gas_cell s tab 72=Word a)in Cell;rewrite Zero in Cell;injection Cell as <-.
inversion Valid as[|? ? ((Lo & _) & _) _];change(0<0)in Lo;lia.
Qed.

Lemma fresh_of_null {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->gas_cell s(table_address r)72=Word(n2w 0) ->
instance_ready s hp r.
Proof.
intros(Base & W & Wide & Min & Ak & An & Ao & End & pos & next & live & slots &
Lay & Head & Pool & Bal & Bound & Idx & Shape) Zero.
rewrite(null_pool _ _ _ _ _ _ Zero Pool)in Head,Bal.
refine(conj Base(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj End _)))))))).
destruct Shape as[(-> & Empty & _)|(Pos & root & tag & Route)].
- change(w2n next=1)in Bal.
assert(E:next=n2w 1)by(rewrite <-(n2w_w2n next);now rewrite Bal).
subst next;left;auto.
- right;exists pos,next;split.
+ split;[exact(conj Lay Head)|exists root,live,tag;auto].
+ split;[exact Bound|].
unfold pool_balance in Bal;rewrite (proj2(N.eqb_neq (w2n pos) 0)ltac:(lia))in Bal.
change(w2n next=2*w2n pos+0)in Bal;lia.
Qed.

Lemma fresh_linked_frontier {F}(s:state 64 F)hp r:
instance_ready s hp r ->linked_or_empty s r ->
root_known_empty s(table_address r) \/linked_fresh_frontier s r.
Proof.
intros(_ & _ & _ & C)[E|(pos & next & live & tag & slots & root & Pos & Row)];[now left|right].
pose proof Row as(_ & _ & Pool & _).
rewrite(null_pool _ _ _ _ _ _ (table_contents_free_head _ _ _ _ _ _ C) Pool)in Row.
exists pos,next,live,tag,root;auto.
Qed.




(* Follow the same setter execution independently of the catalog proof.
   The header address survives relocation, so no array identification is needed. *)
Theorem resident_read_null {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t(table_address r)72=Word(n2w 0).
Proof.
intros Fresh (Ready & Linked) Hp Al Lim Query M T K V Run.
destruct(fresh_linked_frontier s hp r Fresh Linked)as[Empty|Front].
- destruct(fresh_first_linked_set s t r hp value ret (proj2(proj2(proj2 Fresh))) Empty M T V Run)
as(_ & _ & _ & Pool & _).
exact(proj2(proj1 Pool)).
- destruct(public_set_preserves_resident_frontier s t hp r key value ret Ready Front Hp Al Lim Query M T K V Run)
as[(_ & pos & next & live & tag & root & _ & _ & _ & Pool & _)|
(nodes & order & stop & _ & _ & _ & pos & next & live & tag & root & _ & _ & _ & Pool & _)];
exact(proj2(proj1 Pool)).
Qed.

Theorem high_read_null {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n key -> w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 72=Word(n2w 0).
Proof.
intros a tab size Fresh (Ready & Shape) Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:external_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qzc08.table_stride r)key size).
{ split;[right;auto|apply(moved_query_regions tab (array_keys a) (array_nodes a) (array_order a) (array_capacity a) (Qzc08.table_stride r) key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:separated_query tab(array_order a)(array_capacity a)key size)by(left;unfold key_above_table;exact(N.le_trans _ _ _ End0 (N.le_trans _ _ _ Lim High))).
destruct(fresh_linked_frontier s hp r Fresh Shape)as[Empty|(pos & frontier & live & tag & root & Pos & Row)].
{ destruct(fresh_first_linked_set s t r hp value ret (proj2(proj2(proj2 Fresh))) Empty M T V Run)
as(_ & _ & _ & Pool & _).
exact(proj2(proj1 Pool)). }
set(cap:=array_capacity a).
destruct(classical_dec(w2n frontier=cap))as[AtCap|Spare].
- destruct Ready as(Base & Width & Wide & Min & Ak & An & Ao & End & Rep).
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as Rdy.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
destruct(external_linked_set s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qzc08.table_stride r)(table_lanes r)cap frontier value key ret Rdy (proj1 Nx) AtCap Room Heap Lim KBase Ak An Ao Al End eq_refl Cap Q M T V K Width Run)
as[Same|(ns & ord & New & _)].
+ exact(proj2(proj2(proj1 Same)72 _ (or_introl eq_refl))).
+ exact(proj2(proj2(proj1 New)72 _ (or_introl eq_refl))).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier [] cap).
{ intros _;unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(public_nongrowing_set s t r pos frontier live tag [] root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ exact(proj2(proj1(proj1(proj2(proj2 Old))))).
+ exact(proj2(proj1(proj1(proj2(proj2 New))))).
Qed.
End Qz137a.

Module Qz137b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz16c Qz167.
Import Qz1270.
Import Qz524 Qz85d Qz527 Qz521 Qz51d Qz14c Qz51e Qz14e Qz153 Qz184 Qzd4 Qz1 Qze96 Qze97 Qzc06 Qz582 Qz158 Qz159 Qzc14 Qz1262 Qz1011 Qz11fb Qz11fd Qz126e Qz126f Qz1010 Qz101e Qzc08 Qz2f5 Qz11f7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Lemma ld1 {F}(s:state 64 F) ex v:eval s(panLang.Load One ex)=Some v ->exists ad,eval s ex=Some(ValWord ad) /\v=Val(memory s ad).
Proof.
intros E;cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate].
destruct(eval s ex)as[vv|]eqn:Ex;[|discriminate];destruct vv as[wl| |];try discriminate;destruct wl as[w].
unfold mem_load,mem_load_f in E;destruct(classical_dec _);[injection E as <-;exists w;split;reflexivity|discriminate].
Qed.
Ltac lk:=repeat first[rewrite setv_here|rewrite setv_other by discriminate];cbn[set_locals locals].
Ltac nostore L:=apply lreach_leaf in L;[discriminate L|intros ? ? Hc;inversion Hc].
Lemma tab_ld {F}(s:state 64 F) tab c v:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->
eval s(panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c]))=Some v ->v=Val(memory s(tab+c)%w).
Proof.
intros Lt E;destruct(ld1 s _ v E)as(ad & A & ->);cbn[eval extra.OPT_MMAP]in A;rewrite Lt in A;cbn in A;injection A as <-.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma node_addr {F}(s:state 64 F) nk ik nodes i c dst:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord dst) ->
dst=node_field_word nodes i c.
Proof.
intros Hn Hi E;cbn[eval extra.OPT_MMAP]in E;rewrite Hn,Hi in E;cbn in E;injection E as <-.
unfold node_field_word;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma node_ld {F}(s:state 64 F) nk ik nodes i c v:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(panLang.Load One(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c]))=Some v ->
v=ValWord(match memory s(node_field_word nodes i c) with Word w=>w end).
Proof.
intros Hn Hi E;destruct(ld1 s _ v E)as(ad & A & ->);rewrite(node_addr s nk ik nodes i c ad Hn Hi A).
generalize(memory s(node_field_word nodes i c));intros[w'];reflexivity.
Qed.
Lemma order_addr {F}(s:state 64 F) ok pk order j dst:FLOOKUP(locals s)ok=Some(ValWord order) ->FLOOKUP(locals s)pk=Some(ValWord j) ->
eval s(Op asm.Add[Var Local ok;Panop Mul[Var Local pk;panLang.Const(n2w 8)]])=Some(ValWord dst) ->dst=order_slot order j.
Proof.
intros Ho Hp E;cbn[eval extra.OPT_MMAP]in E;rewrite Ho,Hp in E;cbn in E;injection E as <-.
unfold order_slot;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma fl_lookup:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fl_entry {F}(y:state 64 F) k b ls rt:code y=guest_table ->
Qz81.entry_call y(strlit "htab_find_leaf")[Var Local(strlit "t");Var Local k]b ls rt ->
b=function_body guestFn_htab_find_leaf /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,fl_lookup in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)k)as[v1|];[|discriminate Args];
cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Lemma guard0 {F}(s t:state 64 F) k c:
evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const c))panLang.Skip,s)=(None,t) ->
t=s /\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E;split;[exact(ret_if_none s t _(panLang.Return(panLang.Const c))eq_refl E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma store_locals {F}(s u:state 64 F) de dv:evaluate(panLang.Store de dv,s)=(None,u) ->locals u=locals s /\code u=code s /\memaddrs u=memaddrs s.
Proof. intros E;destruct(store_eval_frame _ _ _ _ E)as(L & _ & Cq & _);split;[exact L|split;[exact Cq|exact(proj1(evaluate_invariants _ _ _ _ E))]]. Qed.
Lemma store_word_frame {F}(s u:state 64 F) de dv(y:word 64):evaluate(panLang.Store de dv,s)=(None,u) ->
(exists dst,eval s de=Some(ValWord dst) /\y<>dst) ->(exists x,eval s dv=Some(ValWord x)) ->memory u y=memory s y.
Proof.
intros E(dst & De & Ne)(x & Dv);destruct(store_eval_frame _ _ _ _ E)as(_ & _ & _ & Mx).
apply Mx;intros dst0 v0 D0 V0;rewrite De in D0;injection D0 as <-;rewrite Dv in V0;injection V0 as <-;exact(conj Ne I).
Qed.
Lemma sub_eval {F}(s:state 64 F) ex c v:eval s(Op asm.Sub[ex;panLang.Const c])=Some v ->exists w,eval s ex=Some(ValWord w) /\v=ValWord(w-c)%w.
Proof.
intros E;cbn[eval extra.OPT_MMAP]in E;destruct(eval s ex)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as <-;exists w;split;reflexivity.
Qed.
Lemma kl {F}(s t:state 64 F) k p:evaluate(p,s)=(None,t) ->keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof. intros E K;exact(keeps_local_sound k(p,s)K None t E(or_introl eq_refl)). Qed.
Ltac hdr_bad L Hd:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & _ & _);vm_compute in Hd;discriminate Hd.
Definition in_arrays(nodes order:word 64) cap(dst:word 64):=
(exists i off,w2n i<=cap /\off<32 /\dst=node_field_word nodes i(n2w off)) \/(exists j,w2n j<=cap /\dst=order_slot order j).
Lemma arrays_miss tab nodes order cap(a dst:word 64):array_ranges tab nodes order cap ->arrays_apart a nodes order cap ->
in_arrays nodes order cap dst ->a<>dst.
Proof.
intros(Lo & NR & OR)(An & Ao)[(i & off & I & O & ->)|(j & J & ->)] Q.
- assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply(f_equal w2n)in Q;rewrite(bounded_node_field nodes i(n2w off)cap Fit I ltac:(lia)),Of in Q;lia.
- apply(f_equal w2n)in Q;rewrite(order_slot_unsigned order j cap OR J)in Q;lia.
Qed.
Lemma fit_transfer {F}(s t:state 64 F) nodes leaf cap:
(forall j off,w2n j<=cap ->off<32 ->node_word t nodes j off=node_word s nodes j off) ->w2n leaf<=cap ->
selected_links_fit s nodes leaf cap ->selected_links_fit t nodes leaf cap.
Proof.
intros Same Lc;unfold selected_links_fit;cbv zeta;intros(Pc & Gc & Sc).
rewrite(Same leaf 0 Lc ltac:(lia));rewrite(Same _ 0 Pc ltac:(lia)),(Same _ 8 Pc ltac:(lia)),(Same _ 16 Pc ltac:(lia)).
exact(conj Pc(conj Gc Sc)).
Qed.
Lemma fit_mem {F}(s t:state 64 F) nodes leaf cap:memory t=memory s ->selected_links_fit s nodes leaf cap ->selected_links_fit t nodes leaf cap.
Proof. intros M;unfold selected_links_fit,node_word;rewrite M;exact id. Qed.
Lemma hdr_node tab ns ord cap o j off:array_ranges tab ns ord cap ->o<88 ->w2n j<=cap ->off<32 ->(tab+n2w o)%w<>node_field_word ns j(n2w off).
Proof.
intros(Lo & NR & OR)Ho J Of Q.
assert(Fit:w2n ns+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt ord);lia).
assert(Ow:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(pose proof(w2n_lt ns);lia).
rewrite(bounded_node_field ns j(n2w off)cap Fit J ltac:(lia)),Ow in Q;lia.
Qed.
Lemma hdr_order tab ns ord cap o j:array_ranges tab ns ord cap ->o<88 ->w2n j<=cap ->(tab+n2w o)%w<>order_slot ord j.
Proof.
intros(Lo & NR & OR)Ho J Q;apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(pose proof(w2n_lt ns);lia).
rewrite(order_slot_unsigned ord j cap OR J)in Q;lia.
Qed.
Lemma cmp0 {F}(s:state 64 F) e1 e2 a w:eval s(Cmp asm.Equal e1 e2)=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=false ->
eval s e1=Some(ValWord a) ->exists b,eval s e2=Some(ValWord b) /\a<>b.
Proof.
intros E N A;cbn[eval]in E;rewrite A in E;destruct(eval s e2)as[[[b]| |]|];cbn in E;try discriminate E.
exists b;split;[reflexivity|];injection E as <-;intro Q;subst b.
rewrite(bd_true(a=a))in N by reflexivity;vm_compute in N;discriminate N.
Qed.
Lemma sib_if {F}(s t:state 64 F) ex a b:
evaluate(If(Cmp asm.Equal(Var Local(strlit "s"))(Var Local(strlit "leaf")))(Assign Local(strlit "s")ex)panLang.Skip,s)=(None,t) ->
FLOOKUP(locals s)(strlit "s")=Some(ValWord a) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord b) ->
memory t=memory s /\(forall k,k<>strlit "s" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(FLOOKUP(locals t)(strlit "s")=Some(ValWord a) \/(a=b /\exists v,eval s ex=Some v /\FLOOKUP(locals t)(strlit "s")=Some v)).
Proof.
intros E A B;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite A,B in E;cbn in E.
destruct(bool_decide(a=b))eqn:Q;cbn in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|]eqn:V;[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
split;[reflexivity|split;[intros k Nk;apply setv_other;intro Q';apply Nk;symmetry;exact Q'|]].
right;split;[apply bool_decide_spec in Q;exact Q|exists v;split;[reflexivity|apply setv_here]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|split;[reflexivity|left;exact A]].
Qed.
Definition del_ready {F}(e:state 64 F) r:=code e=guest_table /\has_word e(strlit "t")(table_address r) /\exists hp,reusable_instance_ready e hp r.
Theorem del_sites {F}(e x:state 64 F) r de dv dst:
del_ready e r ->lreach(function_body guestFn_htab_del)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->
let ar:=table_arrays_at r in array_ranges(table_address r)(array_nodes ar)(array_order ar)(array_capacity ar) /\
in_arrays(array_nodes ar)(array_order ar)(array_capacity ar)dst.
Proof.
intros(C & T & hp & _ & _ & _ & Ct) L Hd D;cbv zeta.
unfold has_word in T.
set(tab:=table_address r)in *;set(ar:=table_arrays_at r)in *.
unfold reusable_table_contents in Ct;cbv zeta in Ct.
destruct Ct as(_ & _ & _ & _ & _ & cur & next & live & slots & _ & _ & _ & _ & _ & _ & Cases).
set(ns:=array_nodes ar)in *;set(ord:=array_order ar)in *;set(cap:=array_capacity ar)in *.
cbn[function_body guestFn_htab_del body]in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v1 & _ & _ & L)];[discriminate E0|].
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & _ & _ & L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd1 & ls1 & rt1 & val1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(ro_call_frame e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C En1 Run1)as(M1 & _ & D1 & C1).
destruct(fl_entry e2 _ _ _ _ C En1)as(-> & Tl).
set(c1:=set_locals ls1(dec_clock e2))in *.
assert(Tc1:has_word c1(strlit "t")tab)by(unfold has_word;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb _);nostore L. }
destruct(guard0 _ _ _ _ E2)as(-> & NZ).
destruct Cases as[(_ & Rk & _)|(Pos & root & tag & RI)].
{ pose proof(empty_leaf_search c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR & _ & _);destruct IR as(Ar & Cc & S0 & S24 & S40 & S48 & S56 & Tree & Index).
pose proof Tree as(O & Vr & B & Lf).
destruct(lookup_terminal_result c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i & -> & Li & Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Lt1:FLOOKUP(locals x1)(strlit "t")=Some(ValWord tab))by(unfold x1,e2;lk;exact T).
assert(Li1:FLOOKUP(locals x1)(strlit "leaf")=Some(ValWord i))by(unfold x1;lk;reflexivity).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[discriminate E0|].
set(x3:=set_var(strlit "keys")v3 x1)in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd4 & ls4 & rt4 & val4 & z4 & En4 & Run4 & _ & _ & L)];[discriminate E0|].
assert(C3:code x3=guest_table)by exact(eq_trans C1 C).
destruct(ro_call_frame x3(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C3 En4 Run4)as(M4 & _ & D4 & C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x3)z4))in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb _);nostore L. }
destruct(guard0 _ _ _ _ E5)as(-> & _).
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Cx4:code x4=guest_table)by exact(eq_trans C4 C3).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4,x3;lk;exact Lt1).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4,x3;lk;exact Li1).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[discriminate E0|].
pose proof(tab_ld x4 tab _ v6 Lt4 Ev6)as V6;rewrite Mx4 in V6;unfold leaf_table_slot,gas_cell in S40;rewrite(proj2 S40)in V6;subst v6.
set(x6:=set_var(strlit "nodes")(ValWord ns)x4)in L.
assert(Ln6:FLOOKUP(locals x6)(strlit "nodes")=Some(ValWord ns))by(unfold x6;lk;reflexivity).
assert(Li6:FLOOKUP(locals x6)(strlit "leaf")=Some(ValWord i))by(unfold x6;lk;exact Li4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & Ev7 & _ & L)];[discriminate E0|].
pose proof(node_ld x6 _ _ ns i _ v7 Ln6 Li6 Ev7)as V7;change(memory x6)with(memory x4)in V7;rewrite Mx4 in V7;
change(match memory e(node_field_word ns i(n2w 16))with Word w=>w end)with(node_word e ns i 16)in V7;subst v7.
set(pw0:=node_word e ns i 16)in *.
assert(Pb:w2n pw0<=cap)by exact(proj1(Lf i Li Tg)).
set(x7:=set_var(strlit "pos")(ValWord pw0)x6)in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v8 & Ev8 & _ & L)];[discriminate E0|].
assert(V8:v8=ValWord(cur-n2w 1)%w).
{ destruct(sub_eval _ _ _ _ Ev8)as(w24 & E24 & ->).
assert(Lt7:FLOOKUP(locals x7)(strlit "t")=Some(ValWord tab))by(unfold x7;lk;exact Lt6).
pose proof(tab_ld x7 tab _ _ Lt7 E24)as V24;change(memory x7)with(memory x4)in V24;rewrite Mx4 in V24.
unfold leaf_table_slot,gas_cell in S24;rewrite(proj2 S24)in V24;injection V24 as ->;reflexivity. }
subst v8.
set(last:=(cur-n2w 1)%w)in *.
set(xc:=set_var(strlit "count")(ValWord last)x7)in L.
assert(Mxc:memory xc=memory e)by exact Mx4.
assert(Dxc:memaddrs xc=memaddrs e)by exact Dx4.
assert(Ltc:FLOOKUP(locals xc)(strlit "t")=Some(ValWord tab))by(unfold xc,x7;lk;exact Lt6).
assert(Lnc:FLOOKUP(locals xc)(strlit "nodes")=Some(ValWord ns))by(unfold xc,x7;lk;exact Ln6).
assert(Lic:FLOOKUP(locals xc)(strlit "leaf")=Some(ValWord i))by(unfold xc,x7;lk;exact Li6).
assert(Lpc:FLOOKUP(locals xc)(strlit "pos")=Some(ValWord pw0))by(unfold xc,x7;lk;reflexivity).
assert(Lcc:FLOOKUP(locals xc)(strlit "count")=Some(ValWord last))by(unfold xc;lk;reflexivity).
assert(Lw:w2n last<w2n cur).
{ unfold last;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cur);lia);change(w2n cur-1<w2n cur);lia. }
destruct(Index last Lw)as(mv & Mv & Lmv).
assert(Mb:w2n mv<=cap)by exact(B mv Lmv).
assert(Ib:w2n i<=cap)by exact(B i Li).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3s & E3 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb _);[|nostore L].
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v9 & Ev9 & _ & L)];[discriminate E0|].
pose proof(tab_ld xc tab _ v9 Ltc Ev9)as V9;rewrite Mxc in V9;unfold leaf_table_slot,gas_cell in S48;rewrite(proj2 S48)in V9;subst v9.
set(x9:=set_var(strlit "order")(ValWord ord)xc)in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v10 & Ev10 & _ & L)];[discriminate E0|].
destruct(ld1 x9 _ v10 Ev10)as(ad & A10 & ->).
assert(Lo9:FLOOKUP(locals x9)(strlit "order")=Some(ValWord ord))by(unfold x9;lk;reflexivity).
assert(Lc9:FLOOKUP(locals x9)(strlit "count")=Some(ValWord last))by(unfold x9;lk;exact Lcc).
rewrite(order_addr x9 _ _ ord last ad Lo9 Lc9 A10)in L.
change(memory x9)with(memory xc)in L;rewrite Mxc,Mv in L.
set(x10:=set_var(strlit "moved")(Val(Word mv))x9)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x11 & E11 & L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
assert(Lo10:FLOOKUP(locals x10)(strlit "order")=Some(ValWord ord))by(unfold x10;lk;exact Lo9).
assert(Lp10:FLOOKUP(locals x10)(strlit "pos")=Some(ValWord pw0))by(unfold x10,x9;lk;exact Lpc).
rewrite(order_addr x10 _ _ ord pw0 dst Lo10 Lp10 D);split;[exact Ar|right;exists pw0;split;[exact Pb|reflexivity]].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
destruct(store_locals _ _ _ _ E11)as(Lx & _ & _).
assert(Ln11:FLOOKUP(locals x11)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx;unfold x10,x9;lk;exact Lnc).
assert(Lm11:FLOOKUP(locals x11)(strlit "moved")=Some(ValWord mv))by(rewrite Lx;unfold x10;lk;reflexivity).
rewrite(node_addr x11 _ _ ns mv _ dst Ln11 Lm11 D);split;[exact Ar|left;exists mv,16;split;[exact Mb|split;[lia|reflexivity]]]. }
assert(Kn3:FLOOKUP(locals x3s)(strlit "nodes")=Some(ValWord ns))by(rewrite(kl _ _(strlit "nodes")_ E3 ltac:(vm_compute;reflexivity));exact Lnc).
assert(Ki3:FLOOKUP(locals x3s)(strlit "leaf")=Some(ValWord i))by(rewrite(kl _ _(strlit "leaf")_ E3 ltac:(vm_compute;reflexivity));exact Lic).
assert(Kt3:FLOOKUP(locals x3s)(strlit "t")=Some(ValWord tab))by(rewrite(kl _ _(strlit "t")_ E3 ltac:(vm_compute;reflexivity));exact Ltc).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4s & E4 & L)]];[discriminate E0|hdr_bad L Hd|].
destruct(store_locals _ _ _ _ E4)as(Lx4 & Cx4s & Dx4s).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5s & E5s & L)]];[discriminate E0| |].
2:{ apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6s & E6s & L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
assert(Ln5:FLOOKUP(locals x5s)(strlit "nodes")=Some(ValWord ns))by(rewrite(kl _ _(strlit "nodes")_ E5s ltac:(vm_compute;reflexivity)),Lx4;exact Kn3).
assert(Li5:FLOOKUP(locals x5s)(strlit "leaf")=Some(ValWord i))by(rewrite(kl _ _(strlit "leaf")_ E5s ltac:(vm_compute;reflexivity)),Lx4;exact Ki3).
rewrite(node_addr x5s _ _ ns i _ dst Ln5 Li5 D);split;[exact Ar|left;exists i,0;split;[exact Ib|split;[lia|reflexivity]]].
- apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x7s & E7s & L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
apply lreach_if_inv in L;destruct L as[[E0 _]|(w & G & L)];[discriminate E0|];destruct(negb _)eqn:Nb;[hdr_bad L Hd|].
assert(Li4s:FLOOKUP(locals x4s)(strlit "leaf")=Some(ValWord i))by(rewrite Lx4;exact Ki3).
assert(Ln4s:FLOOKUP(locals x4s)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx4;exact Kn3).
assert(Lt4s:FLOOKUP(locals x4s)(strlit "t")=Some(ValWord tab))by(rewrite Lx4;exact Kt3).
assert(Lk3:FLOOKUP(locals x3s)(strlit "count")=Some(ValWord last))by(rewrite(kl _ _(strlit "count")_ E3 ltac:(vm_compute;reflexivity));exact Lcc).
assert(S48c:leaf_table_slot xc tab 48 ord)by(unfold leaf_table_slot,gas_cell;rewrite Dxc,Mxc;exact S48).
assert(Lastc:memory xc(order_slot ord last)=Word mv)by(rewrite Mxc;exact Mv).
assert(E3c:evaluate(count_shuffle,xc)=(None,x3s))by exact E3.
pose proof(shuffle_table_words xc x3s tab ns ord pw0 last mv Ltc Lnc Lpc Lcc S48c Lastc E3c)as Changed.
pose proof Ar as(ArL & ArN & ArO).
assert(Tfit:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ns);lia).
assert(Store4:forall y,y<>(tab+n2w 24)%w ->memory x4s y=memory x3s y).
{ intros y Ny;apply(store_word_frame x3s x4s _ _ y E4).
- exists(tab+n2w 24)%w;split;[cbn[eval extra.OPT_MMAP];rewrite Kt3;cbn;rewrite(proj1 WORD_ADD_0);reflexivity|exact Ny].
- exists last;cbn[eval];exact Lk3. }
assert(R56:memory x4s(tab+n2w 56)%w=Word root).
{ rewrite Store4 by(apply off_ne;[lia|lia|lia|exact Tfit]).
rewrite(proj1(Changed _))by(first[exact(hdr_order tab ns ord cap 56 pw0 Ar ltac:(lia)Pb)|exact(hdr_node tab ns ord cap 56 mv 16 Ar ltac:(lia)Mb ltac:(lia))]).
rewrite Mxc;exact(proj2 S56). }
destruct(cmp0 x4s _ _ i w G Nb ltac:(cbn[eval];exact Li4s))as(b & Eb & Nib).
pose proof(tab_ld x4s tab _ _ Lt4s Eb)as Vb;rewrite R56 in Vb;injection Vb as ->.
pose proof(rollback_tree_links e ns root _ cap live tag i Tree Li Tg Nib)as Fe.
pose proof(fit_mem e xc ns i cap Mxc Fe)as Fc.
pose proof(compacted_links_fit xc x3s tab ns ord pw0 last mv i cap Ar Pb Mb Ib Ltc Lnc Lpc Lcc S48c Lastc Fc E3c)as F3.
assert(Same4:forall j off,w2n j<=cap ->off<32 ->node_word x4s ns j off=node_word x3s ns j off).
{ intros j off J Of;unfold node_word;rewrite Store4;[reflexivity|].
intro Q;exact(hdr_node tab ns ord cap 24 j off Ar ltac:(lia)J Of(eq_sym Q)). }
pose proof(fit_transfer x3s x4s ns i cap Same4 Ib F3)as F4.
unfold selected_links_fit in F4;cbv zeta in F4.
set(pw:=node_word x4s ns i 0)in F4;set(gw:=node_word x4s ns pw 0)in F4;set(sw:=node_word x4s ns pw 8)in F4.
destruct F4 as(Pc & Gc & Sc).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(vp & Evp & _ & L)];[discriminate E0|].
rewrite(node_ld x4s _ _ ns i _ vp Ln4s Li4s Evp)in L.
change(match memory x4s(node_field_word ns i(n2w 0))with Word w=>w end)with pw in L.
set(xp:=set_var(strlit "p")(ValWord pw)x4s)in L.
assert(Lnp:FLOOKUP(locals xp)(strlit "nodes")=Some(ValWord ns))by(unfold xp;lk;exact Ln4s).
assert(Lpp:FLOOKUP(locals xp)(strlit "p")=Some(ValWord pw))by(unfold xp;lk;reflexivity).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(vg & Evg & _ & L)];[discriminate E0|].
rewrite(node_ld xp _ _ ns pw _ vg Lnp Lpp Evg)in L.
change(match memory xp(node_field_word ns pw(n2w 0))with Word w=>w end)with gw in L.
set(xg:=set_var(strlit "g")(ValWord gw)xp)in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(vs & Evs & _ & L)];[discriminate E0|].
assert(Lng:FLOOKUP(locals xg)(strlit "nodes")=Some(ValWord ns))by(unfold xg;lk;exact Lnp).
assert(Lpg:FLOOKUP(locals xg)(strlit "p")=Some(ValWord pw))by(unfold xg;lk;exact Lpp).
rewrite(node_ld xg _ _ ns pw _ vs Lng Lpg Evs)in L.
change(match memory xg(node_field_word ns pw(n2w 8))with Word w=>w end)with sw in L.
set(xs:=set_var(strlit "s")(ValWord sw)xg)in L.
assert(Lns:FLOOKUP(locals xs)(strlit "nodes")=Some(ValWord ns))by(unfold xs;lk;exact Lng).
assert(Lps:FLOOKUP(locals xs)(strlit "p")=Some(ValWord pw))by(unfold xs;lk;exact Lpg).
assert(Lgs:FLOOKUP(locals xs)(strlit "g")=Some(ValWord gw))by(unfold xs,xg;lk;reflexivity).
assert(Lss:FLOOKUP(locals xs)(strlit "s")=Some(ValWord sw))by(unfold xs;lk;reflexivity).
assert(Lis:FLOOKUP(locals xs)(strlit "leaf")=Some(ValWord i))by(unfold xs,xg,xp;lk;exact Li4s).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xs1 & Es1 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w1 & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w1=n2w 0)));nostore L. }
destruct(sib_if xs xs1 _ sw i Es1 Lss Lis)as(Ms1 & Ks1 & Sv).
assert(Sb:exists s',FLOOKUP(locals xs1)(strlit "s")=Some(ValWord s') /\w2n s'<=cap).
{ destruct Sv as[Sv|(Q & v & Ev & Sv)].
- exists sw;split;[exact Sv|];destruct(classical_dec(sw=i))as[->|Ne];[exact Ib|].
destruct(bool_decide(sw=i))eqn:Q in Sc;[apply bool_decide_spec in Q;contradiction|exact Sc].
- rewrite(node_ld xs _ _ ns pw _ v Lns Lps Ev)in Sv.
change(match memory xs(node_field_word ns pw(n2w 16))with Word w=>w end)with(node_word x4s ns pw 16)in Sv.
exists(node_word x4s ns pw 16);split;[exact Sv|];rewrite(bd_true(sw=i))in Sc by exact Q;exact Sc. }
destruct Sb as(s' & Ls' & Sb').
assert(Ln1:FLOOKUP(locals xs1)(strlit "nodes")=Some(ValWord ns))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lns).
assert(Lp1:FLOOKUP(locals xs1)(strlit "p")=Some(ValWord pw))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lps).
assert(Lg1:FLOOKUP(locals xs1)(strlit "g")=Some(ValWord gw))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lgs).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xs2 & Es2 & L)]];[discriminate E0| |].
{ destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
rewrite(node_addr xs1 _ _ ns s' _ dst Ln1 Ls' D);split;[exact Ar|left;exists s',0;split;[exact Sb'|split;[lia|reflexivity]]]. }
destruct(store_locals _ _ _ _ Es2)as(Lx2 & _ & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xs3 & Es3 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w1 & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w1=n2w 0)));[hdr_bad L Hd|].
assert(Ln2:FLOOKUP(locals xs2)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx2;exact Ln1).
assert(Lg2:FLOOKUP(locals xs2)(strlit "g")=Some(ValWord gw))by(rewrite Lx2;exact Lg1).
apply lreach_if_inv in L;destruct L as[[E0 _]|(w2 & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w2=n2w 0)));
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);
rewrite(node_addr xs2 _ _ ns gw _ dst Ln2 Lg2 D);split;try exact Ar;left;
[exists gw,8|exists gw,16];(split;[exact Gc|split;[lia|reflexivity]]). }
assert(Ln3:FLOOKUP(locals xs3)(strlit "nodes")=Some(ValWord ns))
by(rewrite(kl _ _(strlit "nodes")_ Es3 ltac:(vm_compute;reflexivity)),Lx2;exact Ln1).
assert(Lp3:FLOOKUP(locals xs3)(strlit "p")=Some(ValWord pw))
by(rewrite(kl _ _(strlit "p")_ Es3 ltac:(vm_compute;reflexivity)),Lx2;exact Lp1).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xs4 & Es4 & L)]];[discriminate E0| |hdr_bad L Hd].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
rewrite(node_addr xs3 _ _ ns pw _ dst Ln3 Lp3 D);split;[exact Ar|left;exists pw,0;split;[exact Pc|split;[lia|reflexivity]]].
Qed.

(* The seven htab_del array stores: node fields (offsets 0,8,16) of live indices and the order slot of pos. *)
Example del_shape:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_del"))(function_body guestFn_htab_del)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hd_lookup:FLOOKUP guest_table(strlit "htab_del")=Some(params(strlit "htab_del"),(function_body guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.


Definition htab_del_ready {F}(en:state 64 F)(a:word 64):=forall p s args b ls rt,reached message_wrapper en p s ->calls_here p(strlit "htab_del")args ->
Qz81.entry_call s(strlit "htab_del")args b ls rt ->exists r,del_ready(set_locals ls(dec_clock s))r /\
arrays_apart a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r)).
End Qz137b.

Module Qz137c.
Import Qz8b7.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Import Qzd65.
Import Qzd66.
Import Qz14b Qze98 Qze9a Qze97 Qze99 Qze96 Qz2c8 Qzdf2 Qz5bc ProtectedGlobal Qz17c.
Import Qzefe Qz670 Qze9b Qzd4f Qzd57 Qzd5e Qzd62.


Theorem runtime_selected_segments {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->
exists hp r,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready s hp r /\
apart_from owns r /\forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r R)as(Ready & Sep).
exists hp,r;repeat first[assumption|split|congruence].
Qed.
End Qz137c.

Module Qz137d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz126e Qze97 Qzc08 Qz670 Qzc06 Qze96 Qz1 Qz189 Qz159 Qze1 Qz81 Qz31e.
Open Scope N_scope.


Import Qz137c Qzdf2 Qzd65 Qzd4 Qz6a5 Qz6a6.
Import Qz1270 Qz18 Qz1da.
Theorem selected_set_ready {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab base len a:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->
message_table_regions bs pl rows n bo arr tx log builder fence first base len ->
contained_word base len a ->mapped s ->has_word s(strlit "t")tab ->
exists hp r,set_ready s hp r /\ w2n a+8<=w2n hp /\
arrays_apart a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r)).
Proof.
intros R Member Slot Own (Lo & Hi) M T.
destruct(runtime_selected_segments s bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)
as(hp & r & H & Limit & <- & Ready & Apart & Bounds).
destruct(Bounds _ _ Own)as(_ & _ & End).
destruct(proj1(apart_as_segments _ _)Apart base len Own)as(_ & _ & Ns & Os).
exists hp,r;split;[unfold set_ready;auto 8|split;[lia|]].
unfold arrays_apart,segment_apart in *;intuition lia.
Qed.
End Qz137d.

Module Qz137e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz126e Qze97 Qzc08 Qz670 Qzc06 Qze96 Qz1 Qz189 Qz159 Qze1 Qz81 Qz31e.
Open Scope N_scope.


Import Qz137c Qzdf2 Qzd65 Qzd4 Qz6a5 Qz6a6.
Import Qz1270 Qz18 Qz1da.
Import Qz137b Qz137d.

Import panLang.
Import Ast.
Import Qz3 Qz1010 Qz8b7 Qzd5d Qzd5e Qzd62.
Lemma builder_message_word bs pl rows n bo arr tx log builder fence first a:
w2n(builder_base builder)<=w2n a ->w2n a+8<=w2n(builder_end builder tx) ->
exists b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len /\ contained_word b len a.
Proof.
intros Low High;exists(builder_base builder),(w2n(builder_end builder tx)-w2n(builder_base builder)).
split.
- unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions.
left;left;right;right;right;right;left;auto.
- unfold contained_word;lia.
Qed.
End Qz137e.

Module Qz137f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz126e Qze97 Qzc08 Qz670 Qzc06 Qze96 Qz1 Qz189 Qz159 Qze1 Qz81 Qz31e.
Open Scope N_scope.


Import Qz137c Qzdf2 Qzd65 Qzd4 Qz6a5 Qz6a6.
Theorem selected_header_apart {F}(s e:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab base len a:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->
message_table_regions bs pl rows n bo arr tx log builder fence first base len ->
contained_word base len a ->has_word e(strlit "t")tab ->htab_apart a e.
Proof.
intros R Member Slot Own (Lo & Hi) T.
destruct(runtime_selected_segments s bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)
as(hp & r & H & Limit & <- & Ready & Apart & _).
assert(Header:instance_segments r(table_address r)88)by(left;auto).
specialize(Apart _ _ _ _ Own Header);unfold segment_apart in Apart.
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & _).
destruct Lay as((Tab & Nodes & Ord) & _).
exists(table_address r);split;[exact T|split;[lia|pose proof(w2n_lt hp);lia]].
Qed.
End Qz137f.
