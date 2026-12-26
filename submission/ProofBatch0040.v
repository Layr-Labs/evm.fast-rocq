From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0002 ProofBatch0028 ProofBatch0023 ProofBatch0010 ProofBatch0029 ProofBatch0038 ProofBatch0011 ProofBatch0012 ProofBatch0014 ProofBatch0039 ProofBatch0013 ProofBatch0037 ProofBatch0032 ProofBatch0026 ProofBatch0006 ProofBatch0008 ProofBatch0004 ProofBatch0007 ProofBatch0005 ProofBatch0009 ProofBatch0024 ProofBatch0025 ProofBatch0036 ProofBatch0035 ProofBatch0021 ProofBatch0031 ProofBatch0020 ProofBatch0018 ProofBatch0017 ProofBatch0034 ProofBatch0027 ProofBatch0030 ProofBatch0033 ProofBatch0022 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE.Baseline Require Submission.

Module Qz680.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Definition table_segment tab ks ns ord cap stride (b:word 64) len:=
(b=tab /\len=88) \/ (b=ks /\len=(cap+1)*stride) \/ (b=ns /\len=(cap+1)*32) \/(b=ord /\len=(cap+1)*8).
Theorem frame_routed_table {F}(s t:state 64 F) tab ks ns ord size stride lanes cap pos next:
ready_routed_table s tab ks ns ord size stride cap pos next ->w2n next<=cap ->
aligned 3 ks ->stride=8*lanes ->table_key_width size ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,table_segment tab ks ns ord cap stride b len ->contained_word b len a ->memory t a=memory s a) ->
ready_routed_table t tab ks ns ord size stride cap pos next.
Proof.
intros((Layout & Head) & root & live & tag & (Idx & Part & Prefix) & Bound) Nx Al Step Width Dom Endian Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off))).
{ intros i off Live O;pose proof(Bound i Live) as Valid;apply(Same ns ((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold contained_word;rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),Of;lia. }
split.
- split.
+ pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+ intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
- exists root,live,tag;split;[|exact Bound].
pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(rollback_tree_transfer s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In) as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord ((cap+1)*8));[exact Read|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64) in *.
assert(Tree0:ordered_nodes s ns bits live tag) by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(transport_key_invariants s t ns ns bits live tag Tree0 (fun i=>Qz598.slot_address ks i stride)(fun i=>Qz598.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold node_word;destruct side;rewrite Node by (assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive) as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Al Step Small ltac:(lia) Fit) as(_ & Cells).
assert(A:Qz598.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qz598.slot_address,byte_offset;rewrite <-(n2w_w2n i) at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le (size*8)(dimword 64) ltac:(discriminate));lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks ((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto].
Qed.
End Qz680.

Module Qz681.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a Qz66d.
Import Qz185.
Definition empty_owned_table {F}(s:state 64 F) (heap tab:word 64) size stride (owns:word 64 ->N ->Prop):=
exists ks ns ord half,let cap:=2*half in
insertion_table_layout s tab ks ns ord (n2w 0) size stride cap /\
node_header s tab (n2w 0)(n2w 1)cap stride /\root_known_empty s tab /\1<=half /\
aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\
separated_segments owns tab stride ks ns ord cap.

Theorem first_owned_table_insert {F}(s t:state 64 F) tab heap size stride owns key value ret:
empty_owned_table s heap tab size stride owns ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t heap /\owned_heap_table t heap tab size stride (separated_segments owns tab stride) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)
Bounds Hp Limit M T K V Run.
set(cap:=2*half) in *.
destruct(empty_table_set_ready s t tab (n2w 1) size stride ks ns ord (n2w 0) cap (Word value) ret M T V
Empty Head ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Run) as(G & Ready).
split;[unfold heap_ptr_at;rewrite G;exact Hp|split].
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact Sep|split].
+ apply singleton_ready_routed;[lia|exact Ready].
+ repeat split;try assumption;change(2<=2*half);lia.
- intros b len a O Own;destruct(Bounds _ _ O) as(Low & Size & Fits).
pose proof Lay as((Floor & NR & ORoom) & _).
eapply setter_segment_frame with(tab:=tab)(heap:=heap)(pos:=n2w 0)(next:=n2w 1)(size:=size)
(keys:=ks)(nodes:=ns)(ord:=ord)(cap:=cap)(stride:=stride)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit|unfold cap;lia|exact T|exact K|exact V| |exact Low|exact Size|exact Fits|exact(Sep b len O)|exact Run|exact Own].
left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
Qed.
End Qz681.

Module Qz682.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import Qz46 Qz36 Qz12.

Import finite_map.
Import string.
Import mlstring.
Import asm.

Import panProps.
Import Ast.
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz4b Qz4c Qz4d Qz49 Qz8c Qz3c Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz182 Qz157 Qz15c.
Import Qz183.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Import Qz51b Qz51c.
Lemma stored_scalar {F} (s t:state 64 F) a e addr w :
eval s a=Some (ValWord addr) -> eval s e=Some (Val w) ->
evaluate(panLang.Store a e,s)=(None,t) ->
memaddrs s addr /\ memory t addr=w /\
(forall x,x<>addr -> memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,W in E.
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
destruct (classical_dec (pred_set.IN addr (memaddrs s))) as [inside|];[|discriminate E].
injection E as <-. split;[exact inside|]. cbn [memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
Lemma marked_value_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret value:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
memory s(node_field_word nodes idx(n2w 8))=value -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 8) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 8));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem leaf_copy_value {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (panLang.Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (leaf_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (leaf_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(node_field_word nodes idx(n2w 8))=value).
{ exact(proj1(proj2(stored_scalar u z _ (Var Local(strlit "value")) _ _ (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8))). }
destruct(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16) as(_ & _ & Other).
change(memory fin(node_field_word nodes idx(n2w 8))=value).
eapply(marked_value_survives endst fin tab nodes idx bytes pos order cap ret value Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem constructed_leaf_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact (leaf_copy_value u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.
End Qz682.

Module Qz683.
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
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz3c Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz182 Qz157 Qz15c.
Import Qz183.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz51e Qz526 Qz15a.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz51f.
Import Qz520 Qz52a Qz51c.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz517.
Import Qz16f Qz161 Qz154 Qz50.
Import Qz52b.

Import Qz682 Qz52c.
Theorem in_capacity_leaf_value {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes next(n2w 8))=value.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(in_capacity_node_globals entry z tab next (n2w cap) id (proj1 M) eq_refl H Ixw Node) as Gz.
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab (n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next (or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:leaf_array_layout pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as (R & KL & KR & W & S & L & StrideSlot & KeySlot & NodeSlot & LengthSlot & OrderSlot).
assert(Times:w2n next*stride<=cap*stride) by (apply N.mul_le_mono_r;exact Ix).
unfold leaf_array_layout;repeat first[assumption|split|lia]. }
pose proof(constructed_leaf_value pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
exact Result.
Qed.

Lemma first_insert_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
pose proof(in_capacity_leaf_value entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as Cell.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
destruct(return_after_store _ _ _ _ _ _ Tail) as(fin & Store & End).
pose proof(return_zero_state _ _ _ End) as EndState.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Lp:has_word pre(strlit "nl")idx) by apply bind_same.
destruct(stored_word pre fin _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) Lp Store) as(_ & _ & Other).
change(memory u(node_field_word nodes idx(n2w 8))=value);rewrite EndState;change(memory fin(node_field_word nodes idx(n2w 8))=value).
rewrite Other;[exact Cell|].
destruct Layout as((Low & NR & OR) & _);intro Eq;apply(f_equal w2n) in Eq.
rewrite(bounded_node_field nodes idx(n2w 8)cap ltac:(pose proof(w2n_lt order);lia) Ix ltac:(reflexivity)),frame_slot_offset in Eq by(pose proof(w2n_lt order);lia).
change(w2n(n2w 8:word 64)) with 8 in Eq;lia.
Qed.

Theorem empty_table_set_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
exact(first_insert_value st0 fin tab idx size stride keys nodes order pos cap value ret
(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Qz683.

Module Qz684.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import Qz50.
Definition local_destination (dst:option varname):option(varkind*varname):=
match dst with Some n=>Some(Local,n)|None=>None end.
Definition restored_bindings {F}(s:state 64 F)(dst:option varname)(ret:panSem.v 64):=
match dst with Some n=>locals s |+ (n,ret)|None=>locals s end.
Lemma returning_local_call {F}(s t:state 64 F) dst f args:
evaluate(Call(Some(local_destination dst,None)) f args,s)=(None,t) ->
exists body ls sh ret u,Qz7e.entry_call s f args body ls sh /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\
state_frame t=state_frame u /\locals t=restored_bindings s dst ret.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ args) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_)) as[[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|].
exists p,ls,sh,v,u;split;[exists vs;auto|split;[exact B|]].
destruct dst;cbn [local_destination] in E.
- destruct(is_valid_value _ _ _ _) in E;[injection E as <-;split;reflexivity|discriminate E].
- injection E as <-;split;reflexivity.
Qed.
End Qz684.

Module Qz685.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Local Abbreviation new_body := (function_body guestFn_htab_new).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition bind_inner:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")
[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition publish_inner:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Definition fresh_publication:=Seq bind_inner publish_inner.
End Qz685.

Module Qz686.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import asm.
Import Qz685 Qz661.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Definition inner_union_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))].
Definition select_inner:exp 64:=Cmp Equal (RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition existing_inner:prog 64:=panLang.Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))).
Definition select_and_union:=panLang.Seq (If select_inner fresh_publication existing_inner) inner_union_call.




Local Opaque guest_table evaluate.
End Qz686.

Module Qz687.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import asm.
Import Qz685 Qz661.
Import Qz686 Qz662 Qz50.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Local Abbreviation get_body:=(function_body guestFn_htab_get).










Example get_decl:FLOOKUP guest_table(strlit "htab_get")=
Some([(strlit "t",One);(strlit "key",One)],(get_body,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Qz687.

Module Qz688.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Fixpoint local_returns(p:prog 64):option(list(exp 64)):=
match p with
|Skip=>Some []
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match local_returns a,local_returns b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end
|Dec _ _ _ p|DecCall _ _ _ _ p=>local_returns p
|_=>None end.
Local Opaque evaluate.
Theorem reached_return_expression {F} p xs:local_returns p=Some xs ->
forall (root:prog 64)(start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists expr st,List.In expr xs /\ reached root start (panLang.Return expr) st /\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn [local_returns] in Check;try discriminate Check;
intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval st0 e) as[val|] eqn:E;[|discriminate Run];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(p,_)) as[o u] eqn:Body;injection Run as -> _.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Body].
- destruct(local_returns p1) as[lefts|];[|discriminate Check];destruct(local_returns p2) as[rights|];[injection Check as <-|discriminate Check].
destruct(evaluate(p1,st0)) as[[r|] u] eqn:First.
+ injection Run as -> <-. destruct(IHp1 _ eq_refl _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) First) as(x & st & In & R & E).
exists x,st;split;[apply in_or_app;left;exact In|auto].
+ destruct(IHp2 _ eq_refl _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)) Run) as(x & st & In & R & E).
exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(local_returns p1) as[lefts|];[|discriminate Check];destruct(local_returns p2) as[rights|];[injection Check as <-|discriminate Check].
destruct(eval st0 e) as[[[w]| | ]|] eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G)) as Branch.
destruct(negb _) eqn:Z in Run,Branch.
+ destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run) as(x & st & In & R & E);exists x,st;split;[apply in_or_app;left;exact In|auto].
+ destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run) as(x & st & In & R & E);exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate Run].
destruct(clock st0=?0) eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_)) as[[r|] u] eqn:B;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as[o z] eqn:Body;injection Run as -> _.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body].
repeat split;assumption.
- injection Check as <-;destruct(eval st0 e) eqn:E;[|discriminate Run];destruct(_<=?_) in Run;[injection Run as -> _|discriminate Run].
exists e,st0;split;[now left|auto].
Qed.
End Qz688.

Module Qz689.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import asm.
Import Qz685 Qz661.
Import Qz686 Qz662 Qz50.
Import Qz687 Qz688 Qz153 Qz51.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Definition lookup_missing:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition lookup_value_address:exp 64:=Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].
Definition lookup_found:exp 64:=panLang.RStruct[panLang.Const(n2w 1);panLang.Load One lookup_value_address].
Example lookup_returns:local_returns get_body=Some[lookup_missing;lookup_missing;lookup_found].
Proof. reflexivity. Qed.
Lemma checked_lookup_return_value {F} p (s t:state 64 F) ret:
local_returns p=Some[lookup_missing;lookup_missing;lookup_found] ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/
exists st val,reached p s (panLang.Return lookup_found)st /\
eval st(panLang.Load One lookup_value_address)=Some val /\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof.
intros Returns Run;destruct(reached_return_expression _ _ Returns p s s t ret (reached_root _ _) Run)
as(e & st & [<-|[<-|[<-|[]]]] & At & Read);try solve[left;injection Read as <-;reflexivity].
right;change(eval st(panLang.RStruct[panLang.Const(n2w 1);panLang.Load One lookup_value_address])=Some ret) in Read.
remember(panLang.Load One lookup_value_address) as expr in Read;cbn [eval extra.OPT_MMAP] in Read.
destruct(eval st expr) as[v|] eqn:Val in Read;[|discriminate Read];subst expr.
injection Read as <-;exists st,v;auto.
Qed.
Lemma lookup_return_value {F}(s t:state 64 F) ret:
evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/
exists st val,reached get_body s (panLang.Return lookup_found)st /\
eval st(panLang.Load One lookup_value_address)=Some val /\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof. exact(checked_lookup_return_value get_body s t ret lookup_returns). Qed.
End Qz689.

Module Qz68a.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import asm.
Import Qz685 Qz661.
Import Qz686 Qz662 Qz50.
Import Qz687 Qz688 Qz153 Qz51.
Import Qz689 Qz65b Qz65a Qz65c Qz154 Qz5f7 Qz5ed.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Definition after_find:=match get_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition eq_reader(f:mlstring):=bool_decide(f=strlit "memeq").
Definition hit_pair(p:prog 64):=match p with panLang.Return(panLang.RStruct[panLang.Const one;panLang.Load One _])=>bool_decide(one=n2w 1)|_=>false end.
Example hit_frame_checks:forallb(excluded_entry hit_pair eq_reader)(functions guestAst)=true /\
local_path_check(strlit "t")eq_reader after_find=true /\local_path_check(strlit "leaf")eq_reader after_find=true /\
checked_frame_control(fun _=>false)eq_reader after_find=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma hit_frame {F}(start st:state 64 F):code start=guest_table ->reached after_find start(panLang.Return lookup_found)st ->
FLOOKUP(locals st)(strlit "t")=FLOOKUP(locals start)(strlit "t") /\
FLOOKUP(locals st)(strlit "leaf")=FLOOKUP(locals start)(strlit "leaf") /\state_frame st=state_frame start.
Proof.
intros Code At;destruct hit_frame_checks as(Closed & T & Leaf & Frame).
split;[exact(checked_local_at_site hit_pair eq_reader _ _ _ Closed Code T _ _ At eq_refl)|split].
- exact(checked_local_at_site hit_pair eq_reader _ _ _ Closed Code Leaf _ _ At eq_refl).
- refine(checked_frame_at_site hit_pair eq_reader eq_reader after_find start
(fun s=>s=state_frame start) Closed (fun _ x=>x) Code _ _ _ Frame eq_refl At eq_refl).
intros f vs p ls rt H L entry finish v Reach Run Initial.
apply bool_decide_spec in H;subst f;lookup_merge_table_body L (function_body guestFn_memeq).
rewrite(comparison_preserves_frame entry finish _ (path_code _ _ Code _ _ Reach) Run);exact Initial.
Qed.
End Qz68a.

Module Qz68b.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import asm.
Import Qz685 Qz661.
Import Qz686 Qz662 Qz50.
Import Qz687 Qz153 Qz51.
Import Qz689 Qz65b Qz65a Qz65c Qz154 Qz5f7 Qz5ed.
Import Qz15a Qz586 Qz68a Qz15b Qz5a8 Qz63 Qz183 Qz157 Qz186 Qz46 Qz638 Qz688 Qz43.
Import lemmas.
Import Qz161.
Local Abbreviation get_body := (function_body guestFn_htab_get).
Local Abbreviation find_body := (function_body guestFn_htab_find_leaf).
Local Opaque evaluate guest_table.
Lemma empty_get_returns {F}(s t:state 64 F) tab key ret:
code s=guest_table ->has_word s(strlit "key")key ->has_word s(strlit "t")tab ->
root_known_empty s tab ->evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x) in * end.
pose proof(empty_lookup_returns en z tab v eq_refl Empty Call) as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x) in * end.
assert(L:has_word cont(strlit "leaf")(n2w 0)) by(unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;
cbn [evaluate_body eval] in Tail;rewrite L in Tail.
change(evaluate(panLang.Return lookup_missing,cont)=(Some(panSem.Return ret),u)) in Tail || idtac.
rewrite(evaluate_eqn(panLang.Return _)) in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u)) in Tail.
now injection Tail.
Qed.
End Qz68b.

Module Qz68c.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import asm.
Import Qz685 Qz661.
Import Qz686 Qz662 Qz50.
Import Qz687 Qz153 Qz51.
Import Qz689 Qz65b Qz65a Qz65c Qz154 Qz5f7 Qz5ed.
Import Qz15a Qz586 Qz68a Qz15b Qz5a8 Qz63 Qz183 Qz157 Qz186 Qz46 Qz638 Qz688 Qz43.
Import lemmas.
Local Abbreviation get_body := (function_body guestFn_htab_get).
Local Abbreviation find_body := (function_body guestFn_htab_find_leaf).
Local Opaque guest_table evaluate.
Lemma loaded_lookup_value {F}(s:state 64 F) tab nodes leaf result:
has_word s(strlit "t")tab ->has_word s(strlit "leaf")leaf ->leaf_table_slot s tab 40 nodes ->
eval s(panLang.Load One lookup_value_address)=Some(ValWord result) ->
memory s(node_field_word nodes leaf(n2w 8))=Word result.
Proof.
intros T L [D N] Read.
assert(A:eval s lookup_value_address=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ unfold lookup_value_address;cbn [eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ T D N),L.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=Some(ValWord(node_field_word nodes leaf(n2w 8))));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn [eval] in Read;rewrite A in Read;cbn [ValWord mem_load mem_load_f is_wf_shape] in Read.
destruct(classical_dec _) in Read;[|discriminate Read];destruct(memory s(node_field_word nodes leaf(n2w 8))) eqn:H;
injection Read as <-;reflexivity.
Qed.
Lemma path_stops next stop a b:lookup_path next stop a b ->stop b.
Proof. intro Path;induction Path;assumption. Qed.
Theorem lookup_hit_live_value {F}(s t:state 64 F) tab key bytes nodes root live tag ptr:
code s=guest_table ->has_word s(strlit "key")key ->has_word s(strlit "t")tab ->
leaf_table_slot s tab 0 bytes ->leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes (bytes*n2w 8)%w live tag ->live root ->(forall i,live i ->i<>n2w 0) ->
evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),t) ->
exists leaf,live leaf /\tag leaf=(bytes*n2w 8)%w /\ memory s(node_field_word nodes leaf(n2w 8))=Word ptr.
Proof.
intros C K T B N R Tree Top NZ Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & ret & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x) in * end.
destruct(lookup_routed_result en z tab bytes nodes root live tag key ret eq_refl eq_refl B N R Tree Top Call) as(leaf & -> & Valid & Path).
destruct(path_stops _ _ _ _ Path) as[Zero|Terminal];[contradiction(NZ leaf Valid)|].
pose proof(leaf_preserves_frame en z _ C Call) as Frame.
set(cont:=set_var(strlit "leaf")(ValWord leaf)(set_locals(locals s)z)) in *.
assert(InitialFrame:state_frame cont=state_frame s) by exact Frame.
change(evaluate(after_find,cont)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),u)) in Tail.
destruct(checked_lookup_return_value after_find cont u _ eq_refl Tail) as[Bad|(st & val & Site & Read & Eq)];[discriminate Bad|injection Eq as <-].
destruct(hit_frame cont st (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Site) as(Tst & Leaf & Fr).
assert(Tab:has_word st(strlit "t")tab) by(unfold has_word;rewrite Tst;unfold cont;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(L:has_word st(strlit "leaf")leaf) by(unfold has_word;rewrite Leaf;unfold cont;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Slot:leaf_table_slot st tab 40 nodes) by(change(leaf_table_slot(state_frame st)tab 40 nodes);rewrite Fr,InitialFrame;exact N).
exists leaf;split;[exact Valid|split;[exact Terminal|]];pose proof(loaded_lookup_value st tab nodes leaf ptr Tab L Slot Read) as Cell.
change(memory(state_frame st)(node_field_word nodes leaf(n2w 8))=Word ptr) in Cell;rewrite Fr,InitialFrame in Cell;exact Cell.
Qed.
End Qz68c.

Module Qz68d.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import asm.
Import Qz685 Qz661.
Import Qz686 Qz662 Qz50.
Import Qz687 Qz153 Qz51.
Import Qz689 Qz65b Qz65a Qz65c Qz154 Qz5f7 Qz5ed.
Import Qz15a Qz586 Qz68a Qz15b Qz5a8 Qz63 Qz183 Qz157 Qz186 Qz46 Qz638 Qz688 Qz43.
Import lemmas.
Import Qz68b Qz161 Qz68c Qz65f Qz196.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Definition lookup_reader(f:mlstring):=bool_decide(f=strlit "htab_find_leaf" \/ f=strlit "memeq").
Lemma get_return_frame {F}(s t:state 64 F) v:code s=guest_table ->
evaluate(get_body,s)=(Some(panSem.Return v),t) ->state_frame t=state_frame s.
Proof.
intros C Run;refine(checked_normal_frame_control get_body s (fun st=>st=state_frame s) C
(fun _=>false) lookup_reader _ ltac:(intros p H;discriminate H) get_body eq_refl s t _ (reached_root _ _) Run I eq_refl).
intros f vs p ls rt H L entry finish r At E Initial;apply bool_decide_spec in H as[->| ->].
- lookup_merge_table_body L (function_body guestFn_htab_find_leaf).
rewrite(leaf_preserves_frame entry finish _ (path_code _ _ C _ _ At) E);exact Initial.
- lookup_merge_table_body L (function_body guestFn_memeq).
rewrite(comparison_preserves_frame entry finish _ (path_code _ _ C _ _ At) E);exact Initial.
Qed.
Definition terminal_values {F}(s:state 64 F)(t:word 64)(owns:word 64->Prop):=
exists bytes nodes root live tag, leaf_table_slot s t 0 bytes /\leaf_table_slot s t 40 nodes /\
leaf_table_slot s t 56 root /\ordered_nodes s nodes(bytes*n2w 8)%w live tag /\live root /\
(forall i,live i ->i<>n2w 0) /\
forall i v,live i ->tag i=(bytes*n2w 8)%w ->memory s(node_field_word nodes i(n2w 8))=Word v ->owns v.
Lemma found_value_owned {F}(s t:state 64 F) tab key value owns:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
terminal_values s tab owns ->evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->
owns value.
Proof.
intros C T K (bytes & nodes & root & live & tag & B & N & R & Tree & Top & NZ & Row) Run.
destruct(lookup_hit_live_value s t tab key bytes nodes root live tag value C K T B N R Tree Top NZ Run)
as(i & Valid & Terminal & Read);exact(Row i value Valid Terminal Read).
Qed.
Definition outer_values {F}(s:state 64 F) tab owns:=root_known_empty s tab \/terminal_values s tab owns.
Lemma outer_hit_owned {F}(s t:state 64 F) tab key value owns:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
outer_values s tab owns ->evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->
owns value.
Proof.
intros C T K [Empty|Rows] Run;[pose proof(empty_get_returns s t tab key _ C K T Empty Run);discriminate|].
exact(found_value_owned s t tab key value owns C T K Rows Run).
Qed.
Local Opaque evaluate guest_table.
End Qz68d.

Module Qz68e.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz683 Qz52b Qz52c Qz157.
Import Qz15a Qz68d Qz668 Qz17f.
Definition allocated_terminals {F}(s:state 64 F) (nodes bits next:word 64) (owns:word 64 ->Prop):=
forall i v,0<w2n i<w2n next ->node_link s nodes i 24 bits ->
node_link s nodes i 8 v ->owns v.

Lemma routed_terminal_values {F}(s:state 64 F) tab ks ns ord size stride cap pos next owns:
ready_routed_table s tab ks ns ord size stride cap pos next ->
allocated_terminals s ns (n2w(size*8)) next owns ->terminal_values s tab owns.
Proof.
intros(_ & root & live & tag & (Index & _) & Bound) Rows.
destruct Index as(_ & _ & Len & _ & Nodes & _ & Root & (Tree & Top & NZ & _) & _).
exists(n2w size),ns,root,live,tag;split;[exact Len|split;[exact Nodes|split;[exact Root|split;[exact Tree|split;[exact Top|]]]]].
split;[intros i L E;specialize(Bound i L);subst i;change(0<0<w2n next) in Bound;lia|].
intros i v L Term Value;apply(Rows i v (Bound i L));[|exact Value].
rewrite <-word_mul_n2w,<-Term;exact(proj1(proj1(Tree i L))).
Qed.

Lemma copy_terminal_values {F}(s t:state 64 F) old new bits next owns:
allocated_terminals s old bits next owns ->
(forall i lane,0<w2n i<w2n next ->(lane=1 \/lane=3) ->
memory t(node_field_word new i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane)))) ->
allocated_terminals t new bits next owns.
Proof.
intros Rows Copy i v I Tag Val;apply(Rows i v I);unfold node_link in *.
- pose proof(Copy i 3 I (or_intror eq_refl)) as H;change(8*3) with 24 in H;congruence.
- pose proof(Copy i 1 I (or_introl eq_refl)) as H;change(8*1) with 8 in H;congruence.
Qed.

Lemma extend_terminal_values {F}(s:state 64 F) nodes bits next (after:word 64) owns:
w2n after=w2n next+1 ->allocated_terminals s nodes bits next owns ->
(forall v,node_link s nodes next 24 bits ->node_link s nodes next 8 v ->owns v) ->
allocated_terminals s nodes bits after owns.
Proof.
intros End Rows New i v Bound Tag V;destruct(N.eq_dec(w2n i)(w2n next)) as[E|E].
- apply w2n_11 in E;subst i;auto.
- apply(Rows i v);[lia|exact Tag|exact V].
Qed.
End Qz68e.

Module Qz68f.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Import Qz183.

Import Qz52b Qz52c Qz157.
Import Qz15a Qz68d Qz17f.
Import Qz68e Qz683 Qz568 Qz668 Qz17b Qz170 Qz160 Qz17c Qz185 Qz15e Qz544 Qzdb.
Import Qz543 Qz548 Qz529 Qz51c Qz17d Qz153.
Lemma terminal_relink_exclusion tab nodes order cap ni nl n p i off v:
array_ranges tab nodes order cap ->w2n i<=cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
(off=24 \/(off=8 /\ i<>ni /\ i<>p)) ->
~List.In(node_field_word nodes i(n2w off),v)(relink_word_pairs tab nodes ni nl n p).
Proof.
intros (Floor & Room & End) I Ni Nl Nn P Fields Writes.
assert(O:off<32) by lia.
assert(H:forall j k,w2n j<=cap ->k<32 ->node_field_word nodes j(n2w k)=node_field_word nodes i(n2w off) ->i=j /\off=k).
{ intros j k J K Eq;exact(node_address_unique nodes order cap i j off k Room I J O K (eq_sym Eq)). }
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|now left]]).
assert(Dtab:(tab+n2w 56)%w<>node_field_word nodes i(n2w off)).
{ apply(header_outside_nodes tab nodes cap i _ 56 Sep I);[rewrite w2n_n2w,N.mod_small;[lia|change(off<18446744073709551616);lia]|lia]. }
cbn [relink_word_pairs List.In] in Writes.
repeat destruct Writes as[Pair|Writes];try contradiction;
pose proof(f_equal (@fst (word 64)(word 64)) Pair) as Eq;cbn [fst] in Eq;
first[exact(Dtab Eq)|match type of Eq with node_field_word _ ?j (n2w ?k)=_ =>destruct(H j k ltac:(assumption) ltac:(lia) Eq);intuition congruence end].
Qed.
Theorem relink_keeps_terminal_values {F}(s t:state 64 F) tab nodes order cap ni nl n p ret bits next owns:
array_ranges tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
~node_link s nodes ni 24 bits ->(p=n2w 0 \/~node_link s nodes p 24 bits) ->
allocated_terminals s nodes bits next owns ->has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->allocated_terminals t nodes bits next owns.
Proof.
intros R Bound Ni Nl Nn P New Parent Rows T Read Bi Bl Bn Bp Run i v Id Tag V.
pose proof(insertion_relink_values s t tab nodes ni nl n p ret T Read Bi Bl Bn Bp Run) as Effect.
assert(Keep:forall off,(off=24 \/(off=8 /\ i<>ni /\ i<>p)) ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros off Field;destruct(Effect(node_field_word nodes i(n2w off))) as[Same|(w & _ & Write)];[exact Same|].
exfalso;exact(terminal_relink_exclusion tab nodes order cap ni nl n p i off w R ltac:(lia) Ni Nl Nn P Field Write). }
unfold node_link in Tag,V;rewrite(Keep 24 (or_introl eq_refl)) in Tag.
apply(Rows i v Id Tag);unfold node_link;rewrite <-Keep;[exact V|right;split;[reflexivity|]].
split;intro E;subst i;[exact(New Tag)|destruct Parent as[Z|Diff];[subst p;change(0<0<w2n next) in Id;lia|exact(Diff Tag)]].
Qed.
End Qz68f.

Module Qz690.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Import Qz183.

Import Qz52b Qz52c Qz157.
Import Qz15a Qz68d Qz17f.
Import Qz68e Qz683 Qz568 Qz668 Qz17b Qz170 Qz160 Qz17c Qz185 Qz15e Qz544 Qzdb.
Theorem leaf_extends_terminal_values {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret owns:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "value")value ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
allocated_terminals s nodes (n2w(size*8)) next owns ->owns value ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
allocated_terminals t nodes (n2w(size*8)) (next+n2w 1)%w owns.
Proof.
intros M T V Head Ix P Layout Rows New Run.
destruct(unused_leaf_old_records s t tab next size stride keys nodes order pos cap (Word value) ret M T V Head Ix P Layout Run) as(Old & _).
pose proof(in_capacity_leaf_value s t tab next size stride keys nodes order pos cap (Word value) ret M T V Head Ix P Layout Run) as Stored.
pose proof Layout as((_ & _ & Room) & _);change(w2n heap_limit) with 2952790016 in Room.
apply(extend_terminal_values t nodes (n2w(size*8)) next _ owns).
- apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia.
- apply(copy_terminal_values s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v _ R;unfold node_link in R;rewrite Stored in R;injection R as <-;exact New.
Qed.
Theorem growth_transports_terminal_values {F} (s t:state 64 F) tab heap old order idx cap stride ret bits owns:
code s=guest_table ->array_ranges tab old order cap ->gas_cell s tab 40=Word old ->gas_cell s tab 48=Word order ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
w2n idx=cap+1 ->allocated_terminals s old bits idx owns ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes,gas_cell t tab 40=Word nodes /\allocated_terminals t nodes bits idx owns.
Proof.
intros C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Edge Rows Run.
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run)
as(nodes & ord & Ns & _ & _ & _ & _ & _ & _ & Copy & _).
exists nodes;split;[exact Ns|apply(copy_terminal_values s t old nodes bits idx owns Rows)].
intros i lane Range Cases;apply Copy;lia.
Qed.
Theorem internal_extends_terminal_values {F}(s t:state 64 F) tab nodes order next cap bit bits ret owns:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next(n2w cap) ->leaf_table_slot s tab 40 nodes ->
allocated_terminals s nodes bits next owns ->bit<>bits ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
allocated_terminals t nodes bits (next+n2w 1)%w owns.
Proof.
intros R Ix C T B Head Ns Rows Diff Run.
destruct(unused_internal_frame s t tab nodes order next cap bit ret R Ix C T B Head Ns Run)
as(_ & Tag & _ & Old & _).
destruct R as(_ & _ & Room);change(w2n heap_limit) with 2952790016 in Room.
apply(extend_terminal_values t nodes bits next _ owns).
- apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia.
- apply(copy_terminal_values s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v E;unfold node_link in Tag,E;congruence.
Qed.
End Qz690.

Module Qz691.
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
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz68f Qz690 Qz68e.
Theorem spare_splice_terminals {F}(s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret owns:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->
rollback_tree s nodes root bits cap live tag ->w2n nl<=cap ->~live ni ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
allocated_terminals s nodes bits ni owns ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
allocated_terminals t nodes bits (ni+n2w 1)%w owns.
Proof.
intros bits Layout Tree BL Fresh Sub Par Strict Head Code Bit T L N P Rows Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as(Ordered & Top & Bound & _).
assert(Small:w2n d<w2n bits) by(pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call) as (-> & Internal & Header & Other & _).
pose proof(internal_extends_terminal_values entry z tab nodes order ni cap d bits (ValWord ni) owns Ranges BI Code eq_refl eq_refl Head Ns Rows ltac:(intro E;rewrite E in Small;lia) Call) as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bound p Valid)]).
pose proof Ranges as(_ & _ & End);change(w2n heap_limit) with 2952790016 in End.
apply(relink_keeps_terminal_values pre fin tab nodes order cap ni nl n p ret bits (ni+n2w 1)%w owns Ranges
ltac:(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia) BI BL (Bound n Sub) BP).
- change(~node_link z nodes ni 24 bits);unfold node_link in Internal;intro E;unfold node_link in E;rewrite Internal in E;injection E as Eq;rewrite Eq in Small;lia.
- destruct Par as[(-> & _)|(Valid & Cut & _)];[now left|right].
pose proof(proj1(proj1(Ordered p Valid))) as Tag;change(~node_link z nodes p 24 bits);unfold node_link.
rewrite Other by(first[exact BP|intro E;subst p;contradiction|lia]);change(~node_link s nodes p 24 bits);unfold node_link in Tag |- *;rewrite Tag;intro E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Kept.
- apply bind_other;[discriminate|exact T].
- apply(header_read_at pre tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]));[change(memaddrs z (tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|change(gas_cell z tab 40=Word nodes);rewrite Header by lia;exact(proj2 Ns)].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qz691.

Module Qz692.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Import Parameters SourceSemantics.
Import Qz328 Qz57d Qz57e Qz185 Qz162 Qz53e Qz17 Qz46.
Import Qz581 Qz582 Qz17f Qz15c Qz183.
Import Qz180.
Import Qz17c Qz15e Qz556 Qz181.
Import Qz186.
Import Qz668 Qz669 Qz583 Qz56f Qz570.
Import Qz519 Qz5ad Qz66a Qz547.
Import Qz690 Qz68e Qz5ac.
Theorem growing_internal_terminal_values {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret bits owns:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
w2n idx=cap+1 ->allocated_terminals s old bits idx owns ->d<>bits ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes,leaf_table_slot t tab 40 nodes /\allocated_terminals t nodes bits (idx+n2w 1)%w owns.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Edge Rows Diff Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_staged_allocator entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & nodes & ord & Layout2 & Stage2 & Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
pose proof Layout as(Ranges & _ & _ & _ & _ & _ & _ & _ & [_ Old] & _ & [_ Ord]).
destruct(growth_transports_terminal_values entry z tab heap old order idx cap stride (ValWord idx) bits owns C Ranges Old Ord eq_refl Head Hp Lim Al AO End ltac:(lia) Fit Large Edge Rows Call) as(ns & Stored & Kept).
pose proof Layout2 as(R2 & _ & _ & _ & _ & _ & _ & _ & Slot & _).
assert(Same:ns=nodes) by(pose proof(proj2 Slot) as S;change(gas_cell z tab 40=Word nodes) in S;congruence).
subst ns.
destruct(initialize_internal_frame pre fin tab nodes ord idx (2*cap) d ret R2 ltac:(lia)
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Slot Tail)
as(_ & Tag & Header & Other & _).
exists nodes;split.
- change(leaf_table_slot fin tab 40 nodes);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Slot)|rewrite Header by lia;exact(proj2 Slot)].
- apply(extend_terminal_values fin nodes bits idx _ owns).
+ apply frame_slot_offset;destruct R2 as(_ & _ & B);change(w2n heap_limit) with 2952790016 in B;change(dimword 64) with 18446744073709551616;lia.
+ apply(copy_terminal_values pre fin nodes nodes bits idx owns Kept);intros i lane I Case;apply Other;[lia|intro E;subst i;lia|lia].
+ intros v E;unfold node_link in E,Tag;congruence.
Qed.
End Qz692.

Module Qz693.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Import Parameters SourceSemantics.
Import Qz328 Qz57d Qz57e Qz185 Qz162 Qz53e Qz17 Qz46.
Import Qz581 Qz582 Qz17f Qz15c Qz183.
Import Qz180.
Import Qz17c Qz15e Qz556 Qz181.
Import Qz186.
Import Qz668 Qz669 Qz583 Qz56f Qz570.
Import Qz519 Qz5ad Qz66a Qz547.
Import Qz690 Qz5ac.
Import Qz68e Qz68f Qz17d.
Theorem initialized_relink_terminals {F}(s t:state 64 F) tab keys nodes ord root size stride pos ni nl n p d cap live tag next owns ret:
let bits:=(n2w size*n2w 8)%w in
initialized_split s tab keys nodes ord root size stride pos ni nl n p d cap live tag ->
live n ->w2n d<w2n bits ->w2n next<=cap+1 ->w2n nl<=cap ->allocated_terminals s nodes bits next owns ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->allocated_terminals t nodes bits next owns.
Proof.
intros bits ((R & BI & _ & _ & _ & _ & _ & _ & _ & NS & _) & (_ & (Tree & Top & Bounds & _) & _) &
Parent & (Node & _) & _) Live Strict End BL Rows T I L N P Run.
assert(BP:w2n p<=cap) by(destruct Parent as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
apply(relink_keeps_terminal_values s t tab nodes ord cap ni nl n p ret bits next owns R End BI BL (Bounds n Live) BP).
- intro E;unfold node_link in Node,E;rewrite Node in E;injection E as Eq;rewrite Eq in Strict;lia.
- destruct Parent as[(-> & _)|(Valid & Cut & _)];[now left|right].
pose proof(proj1(proj1(Tree p Valid))) as Tag;unfold node_link in Tag;intro E;unfold node_link in E;rewrite Tag in E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Rows.
- exact T.
- exact(header_read_at s tab 40 nodes T (proj1 NS)(proj2 NS)).
- exact I.
- exact L.
- exact N.
- exact P.
- exact Run.
Qed.
End Qz693.

Module Qz694.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Import Parameters SourceSemantics.
Import Qz328 Qz57d Qz57e Qz185 Qz162 Qz53e Qz17 Qz46.
Import Qz581 Qz582 Qz17f Qz15c Qz183.
Import Qz180.
Import Qz17c Qz15e Qz556 Qz181.
Import Qz186.
Import Qz668 Qz669 Qz583 Qz56f Qz570.
Import Qz519 Qz5ad Qz66a Qz547.
Import Qz17d Qz564 Qz676 Qz576 Qz56b Qz56d.
Import Qz692 Qz693 Qz68e.
Theorem growing_splice_terminals {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret owns:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
w2n idx=cap+1 ->allocated_terminals s old (n2w size*n2w 8)%w idx owns ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,allocated_terminals t nodes (n2w size*n2w 8)%w (idx+n2w 1)%w owns /\indexed_rollback_table t tab nodes ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Edge Rows Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_ready entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & moved & ord & Layout & (Root & Tree & Leaf & Back & Entries) & Parent & Internal & D8 & D16).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(D:w2n d<w2n((n2w size:word 64)*n2w 8)%w) by(pose proof Stage as(_ & (Tr & _) & _);pose proof(proj1(proj2(Tr n Sub)));lia).
destruct(growing_internal_terminal_values entry z tab heap keys old order root size pos nl idx cap stride live tag p n d (ValWord idx) (n2w size*n2w 8)%w owns M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Edge Rows ltac:(intros E;rewrite E in D;lia) Call) as(ns & S & Kept).
assert(NS:ns=moved) by(destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & [_ X] & _);destruct S as[_ Y];rewrite X in Y;now injection Y).
subst ns;exists moved,ord;split.
{ apply(initialized_relink_terminals pre fin tab heap moved ord root size stride pos idx nl n p d (2*cap) live tag (idx+n2w 1)%w owns ret).
- exact(conj Layout(conj(conj Root(conj Tree(conj Leaf(conj Back Entries))))(conj Parent(conj Internal(conj D8 D16))))).
- exact Sub.
- exact D.
- destruct Layout as((_ & _ & Room) & _);change(w2n heap_limit) with 2952790016 in Room;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia.
- lia.
- exact Kept.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail. }
change(indexed_rollback_table fin tab moved ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)).
apply(general_splice_indexed pre fin tab moved ord heap size stride (2*cap) root count idx nl n p d live tag ret Layout Root Tree NZ ltac:(lia) ltac:(intro E;rewrite E in Bound;lia) IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(node_word z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Entries.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qz694.

Module Qz695.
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
Import Qz562 Qz5b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.
Import Qz5b9 Qz5a9 Qz598 Qz560 Qz561 Qz599.
Import Qz17c Qz17f.
Import Qz5bd Qz675 Qz5bb Qz5bc Qz691 Qz694 Qz690 Qz68e.
Theorem pair_preserves_terminal_values {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap root next n p d live tag value ret owns:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next<=cap ->w2n pos<cap ->2<=cap ->
(forall i,live i ->0<w2n i<w2n next) ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
has_word s(strlit "value")value ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
allocated_terminals s nodes bits next owns ->owns value ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 64 (ni+n2w 1)%w /\exists ns,leaf_table_slot t tab 40 ns /\allocated_terminals t ns bits (ni+n2w 1)%w owns.
Proof.
intros ni count bits Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Bound Pos Min Before Sub Par Strict Hp Lim KB An Ao End M T Bit V N P Rows New Run.
assert(Free:~live next) by(intro H;specialize(Before next H);lia).
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i H E;specialize(Before i H);subst i;change(0<0<w2n next) in Before;lia).
assert(LZ:next<>n2w 0) by(intro E;rewrite E in Bound;change(0<0<=cap) in Bound;lia).
split.
{ pose proof(Before n Sub) as BN;assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
assert(Floor:w2n tab+88<=w2n heap) by(destruct Ranges as(Floor & NR & OR);lia).
assert(Header:exists c,node_header t tab(n2w 0)(ni+n2w 1)%w c stride).
{ destruct(N.eq_dec(w2n next)cap) as[Edge|Spare].
- destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d (Word value) ret
(conj Lay Head) Hp Floor Lim Min Edge Pos ltac:(lia) BP M T Bit V N P Run) as(ns & ord & _ & Done);eauto.
- destruct(fresh_pair_layout s t tab keys nodes order pos size stride cap next n p d (Word value) ret
(conj Lay Head) ltac:(lia) Pos ltac:(lia) BP M T Bit V N P Run) as(_ & Done);eauto. }
destruct Header as(c & H);apply H;right;left;reflexivity. }
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap (Word value) id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap (Word value) _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap (Word value) _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap (Word value) _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(leaf_extends_terminal_values entry z tab next size stride keys nodes order pos cap value (ValWord next) owns M eq_refl eq_refl Head B Pos Lay ltac:(rewrite <-word_mul_n2w;exact Rows) New Call) as More.
change(allocated_terminals pre nodes (n2w(size*8)) ni owns) in More;rewrite <-word_mul_n2w in More.
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
destruct(N.eq_dec(w2n next)cap) as[Edge|Spare].
- assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
destruct(growing_splice_terminals pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret owns
(mapped_preserved _ _ _ _ Call M) ltac:(destruct Ranges as(_ & NR & _);lia) Layout Stage Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim An Ao End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict (proj1 Fits)(proj2 Fits) ltac:(lia) More Tail) as(ns & ord & Done & _ & _ & _ & _ & Node & _).
exists ns;split;[exact Node|exact Done].
- assert(S:leaf_array_layout pre tab ni size stride keys nodes order count cap)
by(apply next_leaf_layout;[exact Layout|lia]).
assert(H:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
assert(Code:code pre=guest_table) by exact(proj1(mapped_preserved _ _ _ _ Call M)).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")n) by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p) by(apply bind_other;[discriminate|exact P]).
pose proof(internal_relink_layout pre fin tab keys nodes order count size stride cap ni next n p d ret
(conj Layout Next) ltac:(lia) B (Bounds n Sub) BP Code Tp Dp (bind_same _ _ _) Np Pp Tail) as(( _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
exists nodes;split;[exact Ns|].
exact(spare_splice_terminals pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret owns S Tr B
ltac:(intro I;specialize(Before ni I);lia) Sub Pr Strict H Code Dp Tp (bind_same _ _ _) Np Pp More Tail).
Qed.
End Qz695.

Module Qz696.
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
Import Qz562 Qz5b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz3c Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz182 Qz157 Qz15c.
Import Qz183.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qz543 Qz548.
Import Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Qz560 Qz5a9 Qz59c Qz598 Qz59f Qz553 Qz54d Qz561 Qz5ad Qz583 Qz599 Qz58e Qz589.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569.

Import Parameters.

Import Qz5b9.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz58a Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba.
Import Qz5bb Qz5bd.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a1 Qz176 Qz189 Qz5a7.

Import Qz5be.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a8 Qz53b Qz154 Qz16f.

Import Qz5c5.
Import Qz5c4.
Import Qz66e Qz66f.
Import Qz695 Qz690 Qz68e.
Definition owned_terminal_table {F}(s:state 64 F) tab bits owns:=exists nodes next,
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 64 next /\allocated_terminals s nodes bits next owns.
Theorem search_terminal_values {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
has_word s(strlit "value")value ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
allocated_terminals s nodes bits next owns ->owns value ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
owned_terminal_table t tab bits owns.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Rows New Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:has_word u(strlit "value")value) by(unfold has_word;rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Post:owned_terminal_table fin tab bits owns).
{ assert(Result:leaf_table_slot fin tab 64 (ni+n2w 1)%w /\exists ns,leaf_table_slot fin tab 40 ns /\allocated_terminals fin ns bits (ni+n2w 1)%w owns).
{ apply(pair_preserves_terminal_values u fin tab heap keys nodes order pos size stride cap root next i p d live tag value ret owns);try assumption;try lia.
all:first [change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(heap_ptr_at(state_frame u)heap)|change(allocated_terminals(state_frame u) nodes bits next owns)];rewrite Fr;assumption. }
destruct Result as(Next & ns & Slot & Keep);exists ns,(ni+n2w 1)%w;auto. }
change(owned_terminal_table(state_frame t)tab bits owns);rewrite <-Final;exact Post.
Qed.
End Qz696.

Module Qz697.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Import Qz183.

Import Qz52b Qz52c Qz157.
Import Qz15a Qz68d Qz17f.
Import Qz68e Qz683 Qz568 Qz668 Qz17b Qz170 Qz160 Qz17c Qz185 Qz15e Qz544 Qzdb.
Import Qz543 Qz548 Qz529 Qz51c Qz17d Qz153.
Import Qz7f Qz59b Qz59a Qz682 Qz189.
Theorem hit_preserves_terminal_values {F}(s t:state 64 F) (nodes order:word 64) cap idx value ret bits next owns:
w2n nodes+(cap+1)*32<=w2n order ->w2n next<=cap+1 ->w2n idx<=cap ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->
has_word s(strlit "value")value ->allocated_terminals s nodes bits next owns ->owns value ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->allocated_terminals t nodes bits next owns.
Proof.
intros Room Bound Ix Nodes Leaf V Rows New Run.
change(evaluate(Seq(Store existing_value_address (Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(return_after_store _ _ _ _ _ _ Run) as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;destruct(_<=?_) in Done;[injection Done as _ <-|discriminate Done].
assert(A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx(n2w 8)))).
{ unfold existing_value_address;cbn [eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
destruct(stored_scalar s u existing_value_address (Var Local(strlit "value")) _ (Word value) A V Write) as(_ & Written & Old).
change(allocated_terminals u nodes bits next owns);intros i v I Tag Val;unfold node_link in *.
destruct(decide(node_field_word nodes i(n2w 8)=node_field_word nodes idx(n2w 8))) as[Eq|Diff].
- rewrite Eq,Written in Val;injection Val as <-;exact New.
- apply(Rows i v I);unfold node_link.
+ rewrite <-Old;[exact Tag|]. intro E.
destruct(node_address_unique nodes order cap i idx 24 8 Room ltac:(lia) Ix ltac:(lia) ltac:(lia) E);discriminate.
+ rewrite <-Old by exact Diff;exact Val.
Qed.
End Qz697.

Module Qz698.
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
Import Qz562 Qz5b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz3c Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz182 Qz157 Qz15c.
Import Qz183.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qz543 Qz548.
Import Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Qz560 Qz5a9 Qz59c Qz598 Qz59f Qz553 Qz54d Qz561 Qz5ad Qz583 Qz599 Qz58e Qz589.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569.

Import Parameters.

Import Qz5b9.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz58a Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba.
Import Qz5bb Qz5bd.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a1 Qz176 Qz189 Qz5a7.

Import Qz5be.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a8 Qz53b Qz154 Qz16f.

Import Qz5c5.
Import Qz5c4.
Import Qz66e Qz66f.
Import Qz695 Qz690 Qz68e.
Import Qz696 Qz697.
Theorem comparison_terminal_values {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
has_word s(strlit "value")value ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
allocated_terminals s nodes bits next owns ->owns value ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->owned_terminal_table t tab bits owns.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T V Key Len Width Leaf Live Tag A Path Rows NewValue Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
assert(Tp:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Lp:has_word pre(strlit "leaf")leaf) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vp:has_word pre(strlit "value")value) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf (Word value) ret (conj Lay Head) ltac:(lia) Tp Lp Vp Up) as(Layout & Header).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Lay as((_ & NR & _) & _ & _ & _ & _ & _ & _ & _ & Os & _).
change(owned_terminal_table(state_frame t)tab bits owns);rewrite Frame.
exists nodes,next;split;[exact Ns|split;[apply Header;right;left;reflexivity|]].
exact(hit_preserves_terminal_values pre fin nodes order cap leaf value ret bits next owns NR ltac:(lia) ltac:(lia)
(header_read_at pre tab 40 nodes Tp (proj1 Os)(proj2 Os)) Lp Vp Rows NewValue Up).
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:has_word pre(strlit "value")value) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
change(owned_terminal_table(state_frame t)tab bits owns);rewrite Frame.
exact(search_terminal_values pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path Rows NewValue New).
Qed.
End Qz698.

Module Qz699.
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
Import Qz562 Qz5b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz3c Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz182 Qz157 Qz15c.
Import Qz183.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qz543 Qz548.
Import Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Qz560 Qz5a9 Qz59c Qz598 Qz59f Qz553 Qz54d Qz561 Qz5ad Qz583 Qz599 Qz58e Qz589.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569.

Import Parameters.

Import Qz5b9.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz58a Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba.
Import Qz5bb Qz5bd.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a1 Qz176 Qz189 Qz5a7.

Import Qz5be.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a8 Qz53b Qz154 Qz16f.

Import Qz5c5.
Import Qz5c4.
Import Qz66e Qz66f.
Import Qz695 Qz690 Qz68e.
Import Qz696 Qz698.
Theorem setter_terminal_values {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next value key ret owns:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
mapped s ->has_word s(strlit "t")tab ->
has_word s(strlit "value")value ->has_word s(strlit "key")key ->
table_key_width size ->allocated_terminals s nodes (n2w size*n2w 8)%w next owns ->owns value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owned_terminal_table t tab (n2w size*n2w 8)%w owns.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Min Hp Limit Base An Ao BeforeEnd M T V K Width Rows New Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
change(owned_terminal_table last tab (n2w size*n2w 8)%w owns).
apply(comparison_terminal_values st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Limit.
- exact Base.
- exact An.
- exact Ao.
- exact BeforeEnd.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold has_word,st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- change(allocated_terminals(state_frame st0)nodes (n2w size*n2w 8)%w next owns);rewrite F0;exact Rows.
- exact New.
- exact End.
Qed.
End Qz699.

Module Qz69a.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a Qz66d.
Import Qz185.
Import Qz683 Qz68e Qz696 Qz699 Qz681 Qz183 Qz68d.
Lemma owned_table_records {F}(s:state 64 F) tab ns next bits owns:
leaf_table_slot s tab 40 ns ->leaf_table_slot s tab 64 next ->
owned_terminal_table s tab bits owns ->allocated_terminals s ns bits next owns.
Proof.
intros [_ N] [_ H] (other & bound & [_ A] & [_ B] & Rows).
rewrite N in A;rewrite H in B;injection A as <-;injection B as <-;exact Rows.
Qed.

Lemma live_outer_values {F}(s:state 64 F) tab hp size stride P owns:
owned_heap_table s hp tab size stride P ->owned_terminal_table s tab (n2w size*n2w 8)%w owns ->
outer_values s tab owns.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & _) Rows;right.
pose proof Ready as(((_ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & Head) & _).
apply(routed_terminal_values s tab ks ns ord size stride (2*half) pos next owns Ready).
rewrite <-word_mul_n2w;apply(owned_table_records s tab ns next _ owns Ns);[apply Head;right;left;reflexivity|exact Rows].
Qed.

Theorem publish_terminal_pointer {F}(s t:state 64 F) tab heap size stride segments key value ret owns:
(empty_owned_table s heap tab size stride segments \/
(owned_heap_table s heap tab size stride (separated_segments segments tab stride) /\
owned_terminal_table s tab (n2w size*n2w 8)%w owns)) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
table_key_width size ->owns value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owned_terminal_table t tab (n2w size*n2w 8)%w owns.
Proof.
intros[Empty|(Table & Rows)] Hp Limit Base M T K V Width New Run.
- destruct Empty as(ks & ns & ord & half & Lay & Head & Empty & Min & _).
set(cap:=2*half) in *.
destruct(empty_table_set_ready s t tab(n2w 1)size stride ks ns ord(n2w 0)cap (Word value) ret M T V Empty Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Run) as(_ & Layout & Done & _).
pose proof(empty_table_set_value s t tab(n2w 1)size stride ks ns ord(n2w 0)cap (Word value) ret M T V Empty Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Run) as Stored.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists ns,(n2w 2);split;[exact Ns|split;[apply Done;right;left;reflexivity|]].
intros i v I Tag Val;change(0<w2n i<2) in I;assert(E:i=n2w 1) by(apply word_eq_w2n;change(w2n i=1);lia).
subst i;unfold node_link in Val;rewrite Stored in Val;injection Val as <-;exact New.
- destruct Table as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((( _ & Floor & _ & _ & _ & _ & _ & _ & Ns & _) & Head) & _).
exact(setter_terminal_values s t tab heap ks ns ord pos size stride (2*half) next value key ret owns
Ready ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Limit ltac:(lia) An Ao End M T V K Width
(owned_table_records s tab ns next _ owns Ns (Head 64 next (or_intror(or_introl eq_refl))) Rows) New Run).
Qed.
End Qz69a.

Module Qz69b.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a Qz66d.
Import Qz67e Qz681 Qz660.
Section UnionLifecycle.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).


Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz1d.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End UnionLifecycle.
End Qz69b.

Module Qz69c.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a Qz66d.
Import Qz185.
Import Qz683 Qz699 Qz681 Qz183 Qz68d.
Import Qz69a Qz69b Qz696 Qz68e.



Lemma terminal_table_mono {F}(s:state 64 F) tab bits (P Q:word 64 ->Prop):
(forall ptr,P ptr ->Q ptr) ->owned_terminal_table s tab bits P ->owned_terminal_table s tab bits Q.
Proof.
intros Move(ns & next & N & H & Rows);exists ns,next;split;[exact N|split;[exact H|]].
intros i v I Tag Value;apply Move;exact(Rows i v I Tag Value).
Qed.
End Qz69c.

Module Qz69d.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a Qz66d.
Import Qz185.
Import Qz681 Qz525.
Theorem construct_owned_destination {F}(s t:state 64 F) tab size stride half ret (owns:word 64 ->N ->Prop):
let cap:=2*half in mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
aligned 3 tab ->has_word s(strlit "key_len")(n2w size) ->has_word s(strlit "cap")(n2w cap) ->
1<=half ->(cap+1)*32<dimword 64 ->table_stride(n2w size)=n2w stride ->size<=stride ->
(cap+1)*stride<dimword 64 ->(forall b len,owns b len ->w2n b+len<=w2n tab) ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\exists stop,heap_ptr_at t stop /\aligned 3 stop /\
w2n tab<=w2n stop /\empty_owned_table t stop tab size stride owns.
Proof.
intros cap M Hp Base Limit A K C Min Fit Str Width Room Before Run.
assert(Cap:2<=cap) by(unfold cap;lia).
assert(Norm:N.max 2(w2n(n2w cap:word 64))=cap) by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
destruct(constructor_insert_layout s t tab size stride cap ret M Hp Base Limit ((proj1(aligned_iff 3 tab))A)
K C Cap Fit Str Width Room Run) as(Id & ks & ns & ord & Lay & Head & Empty).
pose proof(constructor_storage_frontier s t tab _ _ ret (proj1 M) Hp Limit K C ltac:(rewrite Norm;exact Fit) Run) as Storage.
rewrite Norm in Storage;destruct Storage as(k & n & o & stop & K0 & N0 & O0 & Ak & An & Ao & Ptr & Al & End).
pose proof Lay as((Low & NR & ORoom) & KF & KN & _ & _ & _ & _ & [_ Ks] & [_ Ns] & _ & [_ Os]).
rewrite Ks in K0;rewrite Ns in N0;rewrite Os in O0;injection K0 as <-;injection N0 as <-;injection O0 as <-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]]].
exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
intros b len O;specialize(Before b len O);unfold table_outside_segment;repeat split;left;lia.
Qed.
End Qz69d.

Module Qz69e.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Lemma table_segments_fit {F}(s:state 64 F) tab ks ns ord pos size stride cap (heap:word 64):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
forall b len,table_segment tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros ((Nfloor & Nodes & _) & KeyFloor & Keys & _) End b len Cases;
destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Lemma empty_owned_frame {F}(s t:state 64 F) (hp stop tab:word 64) size stride owns:
empty_owned_table s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->empty_owned_table t stop tab size stride owns.
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep) Grows Dom Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Cell:forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off).
{ intros off O;unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold root_known_empty;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
End Qz69e.

Module Qz69f.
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
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5c4.
Import Qz562 Qz161 Qz5c7 Qz52c Qz5c9 Qz5c6 Qz5cd Qz5ce Qz46.
Definition node_database_index {F}(s:state 64 F) tab keys nodes order cap rows:=
(rows=0 /\ root_known_empty s tab /\fresh_layout s tab keys nodes order(n2w 0)32 32 cap(n2w 1)) \/
exists pos next,ready_routed_table s tab keys nodes order 32 32 cap pos next /\
1<=w2n pos<=rows /\w2n next=2*w2n pos.
Theorem node_database_insert {F}(s t:state 64 F)tab keys nodes order cap rows total key value ret:
node_database_index s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
node_database_index t tab keys nodes order cap (rows+1) /\
(forall cell,outside_table tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Capacity Fits Sep Addr M T V K Run;destruct Index as[(-> & Empty & Lay & Head)|(pos & next & Ready & Count & Frontier)].
- destruct(empty_table_set_ready s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head
ltac:(change(1<=cap);lia) ltac:(change(0<cap);lia) Lay Run) as(_ & One).
split;[right;exists(n2w 1),(n2w 2);split;[apply(singleton_ready_routed t tab keys nodes order 32 32 cap ltac:(lia) One)|change ((1<=1<=0+1) /\2=2*1);lia]|].
exact(empty_setter_outside s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head
ltac:(change(1<=cap);lia) ltac:(change(0<cap);lia) Lay Run).
- assert(Width:table_key_width 32) by(right;reflexivity).
split;[|exact(table_set_outside s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia) ltac:(lia) ltac:(lia) Sep Addr M T V K Width Run)].
right;destruct(table_ready_set s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia) ltac:(lia) ltac:(lia) Sep Addr M T V K Width Run) as[Same|New].
+ exists pos,next;split;[exact Same|lia].
+ exists(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact New|].
assert(P:w2n(pos+n2w 1)%w=w2n pos+1) by(apply frame_slot_offset;lia).
assert(N:w2n(next+n2w 1)%w=w2n next+1) by(apply frame_slot_offset;lia).
rewrite P,frame_slot_offset by lia;lia.
Qed.
End Qz69f.

Module Qz6a0.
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
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Qz560 Qz5a9 Qz59c Qz598 Qz59f Qz553 Qz54d Qz561 Qz5ad Qz583 Qz599 Qz58e Qz589.
Import Qz5c5 Qz5bb Qz53f Qz538 Qza4 Qz54c.
Theorem ready_after_separated_write {F} (s t:state 64 F) tab keys nodes order size stride cap pos next buf bytes:
ready_routed_table s tab keys nodes order size stride cap pos next ->
(key_above_table order cap buf \/ w2n buf+bytes<=w2n tab) ->unchanged_around_bytes s t(w2n buf)bytes ->
memaddrs t=memaddrs s ->be t=be s ->
ready_routed_table t tab keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & (Index & Part & Prefix) & Before) Above Outside Dom Endian.
pose proof Lay as ((Lo & NR & OR) & Low & Room & P & Width & _);unfold key_above_table in Above.
assert(Frame:forall a,indexed_cell tab nodes order cap a ->memory t a=memory s a).
{ intros a Cell;apply Outside;destruct Cell as [off B|i off BI B|j J].
- rewrite frame_slot_offset by(pose proof(w2n_lt nodes);lia);lia.
- rewrite(bounded_node_field nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia) BI ltac:(rewrite w2n_n2w,N.mod_small;[exact B|change(off<18446744073709551616);lia])).
rewrite w2n_n2w,N.mod_small by(change(off<18446744073709551616);lia);lia.
- rewrite(order_slot_unsigned order j cap OR J);lia. }
assert(New:indexed_rollback_table t tab nodes order root(n2w size)pos cap live tag) by(apply(indexed_table_frame s t _ _ _ _ _ _ _ _ _ Index);intros a C;split;[apply Frame;exact C|rewrite Dom;auto]).
split.
- apply(transport_fresh_layout s t);[|exact(conj Lay Head)];intros off w B _ (D & V);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Frame;[exact V|apply indexed_header;exact B]].
- exists root,live,tag;split;[split;[exact New|]|exact Before].
pose proof Index as (_ & _ & _ & _ & _ & _ & _ & (Tree & _ & Bounds & _) & _);rewrite word_mul_n2w in Tree.
apply(transport_key_invariants s t nodes nodes(n2w(size*8))live tag Tree (fun i=>slot_address keys i stride)(fun i=>slot_address keys i stride));try assumption.
+ intros i b V H;unfold node_word;rewrite Frame;[reflexivity|apply indexed_node;[exact(Bounds i V)|destruct b;reflexivity]].
+ intros i q V Leaf Q;pose proof(Bounds i V) as B;pose proof(N.mul_le_mono_r _ _ stride B) as Prod.
assert(SS:size*8<dimword 64) by(change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small in Q by exact SS.
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Slot:w2n(slot_address keys i stride)=w2n keys+w2n i*stride) by(unfold slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(slot_address keys i stride)j)=w2n(slot_address keys i stride)+j) by(apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Cell:memory t(byte_align(byte_offset(slot_address keys i stride)j))=memory s(byte_align(byte_offset(slot_address keys i stride)j))).
{ apply Outside;unfold byte_align;rewrite w2n_align;change(w2n(byte_offset(slot_address keys i stride)j)/8*8+8<=w2n buf \/ w2n buf+bytes<=w2n(byte_offset(slot_address keys i stride)j)/8*8);lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian;fold j;change(byte_offset(slot_address keys i stride)j) with (slot_address keys i stride+n2w j)%w in Cell;rewrite Cell;reflexivity.
Qed.

Theorem ready_after_external_write {F} (s t:state 64 F) tab keys nodes order size stride cap pos next buf bytes:
ready_routed_table s tab keys nodes order size stride cap pos next ->
key_above_table order cap buf ->unchanged_around_bytes s t(w2n buf)bytes ->
memaddrs t=memaddrs s ->be t=be s ->
ready_routed_table t tab keys nodes order size stride cap pos next.
Proof.
intros Ready Above;apply ready_after_separated_write;[exact Ready|left;exact Above].
Qed.
End Qz6a0.

Module Qz6a1.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3a3 Qz39b Qz46 Qz3 Qz5 Qz1.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz25 Qz1b Qz7 Qz3e Qz7f Qz4c Qz4d Qza5 Qz6f Qz3c Qz60 Qz49 Qza8 Qz131 Qz2a0 Qz191 Qz17.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz3f8 Qz26 Qz8c Qz387 Qz6.
Import Qz3f9.
Lemma word_sponge_guard {F} (s:state 64 F) n i:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n<dimword 64 ->
eval s (fst(fst hash_parts))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower (local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn [eval];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w;cbn [word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n ((i+136) mod dimword 64)),(N.leb_spec ((i+136) mod dimword 64)n);try lia;reflexivity.
Qed.

Theorem word_sponge_frame {F} (s t:state 64 F) base n i:
code s=guest_table ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(full_block_loop,s)=(None,t) ->
exists end_,
has_word t(strlit "i")(n2w end_) /\end_<=n /\n-end_<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(clock s) as remaining eqn:Rank;revert s t i Rank.
induction remaining as [remaining IH] using (well_founded_induction N.lt_wf_0).
intros s t i -> C Nw I B Le Fit E;unfold full_block_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(word_sponge_guard s n i Nw I Le Fit) in E;destruct(N.leb_spec((i+136) mod dimword 64)n) as [More|Done].
2:{ injection E as <-;exists i;pose proof(N.mod_le (i+136)(dimword 64) ltac:(discriminate));split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0) eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_or_raise_sound hash_step eq_refl _ _ _ Body) as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";hash_ptr])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u)) in Body.
destruct(seq_done _ _ _ _ Body) as (v & Call & Next).
pose proof(discard_call_locals _ _ _ _ Call) as Lv.
assert(Iv:has_word v(strlit "i")(n2w i)) by (unfold has_word;rewrite Lv;exact I).
destruct(assignment_state _ _ _ _ Next) as (w & V & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136))) v) in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:has_word next(strlit "i")(n2w(i+136))) by (unfold next,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock next<=clock s-1) in Fuel.
set(j:=(i+136) mod dimword 64) in *.
assert(J:has_word next(strlit "i")(n2w j)) by(unfold j;rewrite <- (@w2n_n2w 64 (i+136)),n2w_w2n;exact Inext).
destruct(IH (clock next) ltac:(lia) next t j eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Body) C)
ltac:(unfold has_word;rewrite Names by discriminate;exact Nw) J
ltac:(unfold has_word;rewrite Names by discriminate;exact B) More Fit E) as (k & Id & Bound & Small & Later & Keep).
exists k.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(sponge_call_frame (dec_clock s) v (local_arg "stp") hash_ptr base C B Call frame D Own).
Qed.
End Qz6a1.

Module Qz6a2.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3a3 Qz39b Qz46 Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz25 Qz1b Qz7 Qz3e Qz7f Qz4c Qz4d Qza5 Qz6f Qz3c Qz60 Qz49 Qza8 Qz131 Qz2a0 Qz191 Qz17.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz3f8 Qz26 Qz8c Qz387 Qz6.
Import Qz3f9 Qz14f Qza4 Qz19f Qz29f.
Import Qz3fa Qz29a Qz29c Qz29b ProtectedGlobal Qz2a5 Qza3 Qz7f Qz4d Qz46.
Import alignment.
Import Qz3fc Qz63.
Import Qz3fd Qz5.
Import Qz3fe Qz6a1.
Lemma word_indexed_hash_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_index_scope,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
set(entry:=set_var (strlit "i")(ValWord(n2w 0)) s) in *.
destruct(seq_return_after full_block_loop remainder_body entry last ret (fun a b v R=>ordinary_or_raise_sound full_block_loop eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(S:has_word entry(strlit "stp")st) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(word_sponge_frame entry u st n 0 C Ns Z S ltac:(lia) Fit Loop) as (blocks & Idx & Le & Small & Other & W).
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 6) full_block_loop eq_refl entry u None C Loop) as Gu.
refine(hash_remainder_frame u last st pad out n _ ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop) C) (eq_trans Gu Pad) _ _ _ Idx Le ltac:(lia) Small Al Rs Rp Ro Tail frame P _).
- unfold has_word;rewrite Other by discriminate;exact S.
- unfold has_word;rewrite Other by discriminate;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Other by discriminate;exact Ns.
- exact(W frame (lane_separation frame st Rs (proj1 P)) Own).
Qed.
Theorem word_keccak256_preserves_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with (Dec (strlit "stp") One (Var Global (strlit "keccak_st")) (Seq keccak_state_clear hash_index_scope)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval] in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s) in *.
destruct(returning_sequence keccak_state_clear _ entry last ret eq_refl Body) as (u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st)) by (unfold entry;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_call_range entry u (local_arg "stp") 200 st C S eq_refl eq_refl As Rs Clear) as (Gu & W).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
refine(word_indexed_hash_frame u last st pad out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) _ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold has_word;rewrite Lu;exact S.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(frame_byte_range entry u _ _ W frame (proj1 P) Own).
Qed.
End Qz6a2.

Module Qz6a3.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3a3 Qz39b Qz46 Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz25 Qz1b Qz7 Qz3e Qz7f Qz4c Qz4d Qza5 Qz6f Qz3c Qz60 Qz49 Qza8 Qz131 Qz2a0 Qz191 Qz17.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz3f8 Qz26 Qz8c Qz387 Qz6.
Import Qz3f9 Qz14f Qza4 Qz19f Qz29f.
Import Qz3fa Qz29a Qz29c Qz29b ProtectedGlobal Qz2a5 Qza3 Qz7f Qz4d Qz46.
Import alignment.
Import Qz3fc Qz63.
Import Qz3fd Qz5.
Import Qz3fe Qz3ff Qz3b2 Qz1ad Qz3ac Qz1a2 Qz3af Qz3b0 Qz39b Qz4b Qza6 Qz17e.
Import Qz6a2.
Lemma word_keccak_call_frame {F} (s t:state 64 F) src len dst st pad out (n:word 64):
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw As Ap Rs Rp Ro E frame P Own.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Out,Nw in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry mid st pad out (w2n n) rv C St Pad _ _ (w2n_lt n) As Ap Rs Rp Ro R frame P Own) end.
all:rewrite ?n2w_w2n;unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma keccak_preserves_low_cell {F} (s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad D L As Ap ltac:(lia) ltac:(lia) Fit E (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qz6a3.

Module Qz6a4.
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
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5c4.
Import Qz562 Qz161 Qz5c7 Qz52c Qz5c9 Qz5c6 Qz5cd Qz5ce Qz46.
Import Qz162 Qz183 Qz4b Qzdb.
Import Qz7 Qz3fc Qz69f Qz6a0 Qza4 Qz6a3 Qz39b Qz3fe Qz3fa Qz400 Qz3af.
Lemma database_index_below_write {F}(s t:state 64 F) tab keys nodes order cap rows:
node_database_index s tab keys nodes order cap rows ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->memory t a=memory s a) ->
node_database_index t tab keys nodes order cap rows.
Proof.
intros Index Dom Endian Keep;destruct Index as[(Rows & Empty & Lay)|(pos & next & Ready & Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay)) as(Lo & R & Hi).
assert(Header:forall off,off<88 ->gas_cell t tab off=gas_cell s tab off).
{ intros off O;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold root_known_empty;rewrite Header by lia;exact Empty|].
apply(transport_fresh_layout s t tab keys nodes order (n2w 0) 32 32 cap (n2w 1));[|exact Lay].
intros off w Small _ (D & V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(ready_after_separated_write s t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab) Ready);
[right;change(0+w2n tab<=w2n tab);lia|intros a [Bad|Good];[change(w2n a+8<=0) in Bad;lia|apply Keep;exact Good]|exact Dom|exact Endian].
Qed.
Lemma database_hash_high_cell {F}(s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad Out Len As Ap S P O Hash;pose proof(w2n_lt a) as Limit.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad Out Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Hash (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem database_index_after_hash {F}(s t:state 64 F) tab keys nodes order cap rows src len dst st pad out n:
node_database_index s tab keys nodes order cap rows ->code s=guest_table ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
node_database_index t tab keys nodes order cap rows.
Proof.
intros Index C St Pad Out Len As Ap S P O Hash;destruct(evaluate_invariants _ _ _ _ Hash) as(D & _ & B & _).
apply(database_index_below_write s t tab keys nodes order cap rows Index D B);intros a Above.
exact(database_hash_high_cell s t src len dst st pad out n a C St Pad Out Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Hash).
Qed.
End Qz6a4.

Module Qz6a5.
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
Import Qz3 Qz1 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz236 Qz234 Qz5a Qzc Qz7d Qz2d Qz29 Qz1f.
Definition database_rows:=match db_tail with DecCall _ _ _ _ (Dec _ _ _ (Seq (While g b) _))=>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip) end.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Definition row_work:=4621034542786344334083133964418385287093167.
Lemma database_row_work {F}:@fine_budget F statement_steps (snd database_rows) row_work.
Proof. apply(normal_quote_sound attempt_fixed_prices attempt_fixed_sound);vm_compute;reflexivity. Qed.
End Qz6a5.

Module Qz6a6.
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
Import Qz3 Qz1 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz236 Qz234 Qz5a Qzc Qz7d Qz2d Qz29 Qz1f.
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Lemma indexed_row_window {F} guard body base key scale stride byte b :
(forall (s t:state 64 F) r,evaluate(body,s)=(r,t) ->(r=None \/ r=Some panSem.Continue) -> exists v,eval s(access_load byte(indexed_address base key scale))=Some v) ->
nested_stride base body=Some 0 -> nested_stride key body=Some stride ->
0<stride*scale<=32 -> @fine_budget F statement_steps body b ->
let cost:=statement_steps (While guard body) in @fine_budget F statement_steps (While guard body) (cost+(cost+b)*window_budget (stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set (rank:=fun st:state 64 F=>1+index_rank base key scale stride st).
assert (bound:h<=cost+(cost+b)*rank s).
{ eapply (ranked_fine_work statement_steps guard body (fun st k=>mapped st /\ k=rank st) b);
[|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u [Map ->] G nz clk B nt.
split;[intros j;exact (price (dec_clock st) res u j Map B nt)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia].
all: destruct (read _ _ _ B ltac:(auto)) as [val V];
destruct (loaded_inside _ _ (dec_clock st) _ (proj2 Map) V) as (w & A & inside);
destruct (indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
- pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta;exact (False_ind _ delta).
- pose proof (nested_stride_sound _ _ _ base_fixed (dec_clock st) p P) as p';rewrite B,(proj1 WORD_ADD_0) in p'.
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as i';rewrite B in i'.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ scale p' i'),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;assumption.
}
unfold rank,index_rank in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold window_budget;destruct (eval s _) as [[[w]|fs|nm fs]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Lemma database_reads_descriptor {F}(s t:state 64 F) r:evaluate(snd database_rows,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->
exists v,eval s(access_load false(indexed_address(strlit "slice_arr")(strlit "i")16))=Some v.
Proof.
intros E Active;change(snd database_rows) with (match snd database_rows with Seq a b=>Seq a b|p=>p end) in E.
lazymatch type of E with _=>set(a:=match snd database_rows with Seq a _=>a|_=>panLang.Skip end);set(b:=match snd database_rows with Seq _ b=>b|_=>panLang.Skip end);change(evaluate(Seq a b,s)=(r,t)) in E end.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn a) in E;unfold a in E;cbn [snd database_rows db_tail function_body guestFn_nodedb_build body evaluate_body extra.OPT_MMAP] in E.
destruct(eval s(access_load false(indexed_address(strlit "slice_arr")(strlit "i")16))) as[v|] eqn:V;[eauto|].
change(eval s(panLang.Load One(indexed_address(strlit "slice_arr")(strlit "i")16))=None) in V.
change(eval s(panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]))=None) in V;rewrite V in E;destruct Active as[->| ->];discriminate.
Qed.
Lemma database_row_loop_work {F}:let g:=fst database_rows in let b:=snd database_rows in
@fine_budget F statement_steps (While g b) (statement_steps(While g b)+(statement_steps(While g b)+row_work)*window_budget 16).
Proof.
apply(indexed_row_window _ _ (strlit "slice_arr")(strlit "i")16 1 false row_work);
[apply database_reads_descriptor|reflexivity|reflexivity|split;reflexivity || discriminate|apply database_row_work].
Qed.
End Qz6a6.

Module Qz6a7.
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
Import Qz3 Qz1 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz236 Qz234 Qz5a Qzc Qz7d Qz2d Qz29 Qz1f.
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Definition row_loop:=While(fst database_rows)(snd database_rows).
End Qz6a7.

Module Qz6a8.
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
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5c4.
Import Qz562 Qz161 Qz5c7 Qz52c Qz5c9 Qz5c6 Qz5cd Qz5ce Qz46.
Import Qz162 Qz183 Qz4b Qzdb.
Import Qz7 Qz3fc Qz69f Qz6a0 Qza4 Qz6a3 Qz39b Qz3fe Qz3fa Qz400 Qz3af.
Import Qz6a4 Qz8c Qz2d.
Theorem database_set_call {F}(s t:state 64 F) tab keys nodes order cap rows total key value tab_exp key_exp val_exp:
node_database_index s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->
eval s tab_exp=Some(ValWord tab) ->eval s key_exp=Some(ValWord key) ->eval s val_exp=Some(Val value) ->
evaluate(discard "htab_set"[tab_exp;key_exp;val_exp],s)=(None,t) ->
node_database_index t tab keys nodes order cap(rows+1) /\
(forall cell,outside_table tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Room Cap Sep Fit M T K V E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & p & ls & rt & rv & z & Args & Look & Call & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1(proj2 database_declarations)) in Look.
destruct(_ && _)%bool in Look;[injection Look as P L R;subst p ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(LocalT:has_word entry(strlit "t")tab) by reflexivity.
assert(LocalV:FLOOKUP(locals entry)(strlit "value")=Some(Val value)) by reflexivity.
assert(LocalK:has_word entry(strlit "key")key) by reflexivity.
destruct(node_database_insert entry z tab keys nodes order cap rows total key value rv
ltac:(apply(database_index_below_write s entry tab keys nodes order cap rows Index);reflexivity) Row Room Cap Sep Fit M LocalT LocalV LocalK Call)
as(New & Frame).
split;[apply(database_index_below_write z _ tab keys nodes order cap (rows+1) New);reflexivity|exact Frame].
Qed.
End Qz6a8.

Module Qz6a9.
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
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5c4.
Import Qz562 Qz161 Qz5c7 Qz52c Qz5c9 Qz5c6 Qz5cd Qz5ce Qz46.
Import Qz162 Qz183 Qz4b Qzdb.
Import Qz7 Qz3fc Qz69f Qz6a0 Qza4 Qz6a3 Qz39b Qz3fe Qz3fa Qz400 Qz3af.
Import Qz6a4 Qz8c Qz2d.
Import Qz6a8 Qz6a5 Qz3d Qz1b Qz2f5 Qz2a5 Qz29f Qz1 Qz159.
Import Qz60.
Definition db_offset:=indexed_address(strlit "slice_arr")(strlit "i")16.
Definition db_src:=panLang.Load One db_offset.
Definition db_len:=panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]):exp 64.
Definition db_key:=Var Global(strlit "mpt_hash_scratch"):exp 64.
Definition db_hash:=discard "keccak256"[db_src;db_len;db_key].
Definition db_set:=discard "htab_set"[Var Local(strlit "t");db_key;db_offset].
Definition db_advance:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Example db_row_shape:snd database_rows=Seq db_hash(Seq db_set db_advance).
Proof. reflexivity. Qed.
Theorem completed_database_row {F}(s t:state 64 F)tab keys nodes order cap rows total base st pad out:
node_database_index s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")base ->has_word s(strlit "i")(n2w rows) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->
evaluate(snd database_rows,s)=(None,t) ->
node_database_index t tab keys nodes order cap(rows+1) /\
(forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a).
Proof.
intros Index Row Room Cap M T Base I St Pad Out As Ap S P O E;rewrite db_row_shape in E.
destruct(seq_done _ _ _ _ E) as(mid & Hash & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Hset & Inc).
destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I) as(vs & pc & ls & rt & v & w & Args & _ & _ & _ & Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s db_src);[|discriminate Args];destruct(eval s db_len) as[len|] eqn:L;[|discriminate Args].
destruct(scalar_load_word _ _ _ L) as(n & ->).
pose proof(database_index_after_hash s mid tab keys nodes order cap rows db_src db_len db_key st pad out n Index (proj1 M) St Pad Out L As Ap S P ltac:(lia) Hash) as Im.
pose proof(f_equal (@locals 64 F) Eq) as Loc;change(locals mid=locals s) in Loc.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound (strlit "mpt_hash_scratch") 6) db_hash eq_refl s mid _ (proj1 M) Hash);exact Out. }
pose proof(w2n_lt tab) as Limit;destruct(database_set_call mid z tab keys nodes order cap rows total out
(panSem.Word(indexed_word base(n2w rows)16)) (Var Local(strlit "t")) db_key db_offset Im Row Room Cap
ltac:(right;lia) ltac:(lia) (mapped_preserved _ _ _ _ Hash M)
ltac:(cbn [eval];rewrite Loc;exact T) Key
ltac:(apply indexed_eval;unfold has_word;rewrite Loc;assumption) Hset) as(New & Outside).
destruct(assignment_state _ _ _ _ Inc) as(value & _ & ->).
split;[apply(database_index_below_write z _ tab keys nodes order cap (rows+1) New);reflexivity|].
intros a S0 P0 O0 Before;change(memory z a=memory s a);rewrite(Outside a (or_introl Before)).
exact(database_hash_high_cell s mid db_src db_len db_key st pad out n a (proj1 M) St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End Qz6a9.

Module Qz6aa.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz7e Qz51 Qz45b Qz45f Qz460.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz461 Qz387 Qz6f.
Import Qz465.
Lemma normal_while_invariant {F}(P:state 64 F->Prop) g body:
ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) ->
(forall s t,P s ->evaluate(body,s)=(None,t) ->P t) ->
forall s t,P s -> evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t Inv Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:On in Run;[|injection Run as <-;exact Inv].
destruct(clock s=?0) eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s)) as[[r|]u] eqn:B in Run.
- pose proof(byte_flow_sound body Safe _ _ _ B) as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B) as C;change(clock u<=clock s-1) in C.
exact(IH(clock u) ltac:(lia) u eq_refl t (Step _ _ (Tick _ Inv) B) Run).
Qed.
End Qz6aa.

Module Qz6ab.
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
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5c4.
Import Qz562 Qz161 Qz5c7 Qz52c Qz5c9 Qz5c6 Qz5cd Qz5ce Qz46.
Import Qz162 Qz183 Qz4b Qzdb.
Import Qz7 Qz3fc Qz69f Qz6a0 Qza4 Qz6a3 Qz39b Qz3fe Qz3fa Qz400 Qz3af.
Import Qz6a4 Qz8c Qz2d.
Import Qz6a8 Qz6a5 Qz3d Qz1b Qz2f5 Qz2a5 Qz29f Qz1 Qz159.
Import Qz60.
Import Qz48 Qz6a9 Qz6a7 Qz31 Qz2 Qz465 Qz6aa.
Theorem database_rows_frame {F}(s t:state 64 F) tab keys nodes order cap total base st pad out a:
mapped s ->node_database_index s tab keys nodes order cap 0 ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")total ->
has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
aligned 3 st -> aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n tab ->2*w2n total+2<=cap ->cap<dimword 64 ->
evaluate(row_loop,s)=(None,t) ->memory t a=memory s a /\ node_database_index t tab keys nodes order cap(w2n total).
Proof.
intros Map Index Zero Count Tab Base St Pad Out Ast Apad S P O Before Room Cap Run.
set(Inv:=fun (z:state 64 F) i=>mapped z /\ node_database_index z tab keys nodes order cap i /\
has_word z(strlit "i")(n2w i) /\ has_word z(strlit "n")total /\ has_word z(strlit "t")tab /\ has_word z(strlit "slice_arr")base /\
FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ memory z a=memory s a).
assert(Start:Inv s 0) by (unfold Inv;repeat first [assumption|reflexivity|apply conj];assumption || reflexivity).
assert(Loop:forall z u i,Inv z i ->i<=w2n total ->evaluate(row_loop,z)=(None,u) ->
memory u a=memory s a /\ node_database_index u tab keys nodes order cap(w2n total)).
{ intros z;remember(clock z) as fuel;revert z Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros z -> u i (M & Idx & Ix & Nn & T & B & Ks & Kp & Ko & Mem) Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval z (fst database_rows)) as[[[v]| | ]|] eqn:G;try discriminate E.
destruct(negb _) eqn:On in E.
- destruct(clock z=?0) eqn:Fuel in E;[discriminate|apply N.eqb_neq in Fuel].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd database_rows,dec_clock z)) as[[r|]mid] eqn:R in E.
{ pose proof(byte_flow_sound (snd database_rows) eq_refl _ _ _ R) as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n total).
{ destruct(lower_true z (strlit "i")(Var Local(strlit "n")) v G ltac:(intro Eq;subst v;discriminate On)) as(j & n & J & Nw & H).
unfold has_word in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n)) in Nw.
rewrite Ix in J;rewrite Nn in Nw;injection J as <-;injection Nw as <-;rewrite w2n_n2w,N.mod_small in H by(pose proof(w2n_lt total);lia);exact H. }
destruct(completed_database_row (dec_clock z) mid tab keys nodes order cap i (w2n total) base st pad out Idx Lt Room Cap M T B Ix Ks Kp Ko Ast Apad ltac:(lia) ltac:(lia) ltac:(lia) R) as(New & Earlier).
pose proof(evaluate_clock _ _ _ _ R) as C;change(clock mid<=clock z-1) in C.
apply(IH(clock mid) ltac:(lia) mid eq_refl u (i+1));[|lia|exact E].
unfold Inv;refine(conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (_)))))))))).
+ exact(mapped_preserved _ _ _ _ R M).
+ exact New.
+ pose proof(nested_stride_sound (strlit "i") (snd database_rows) 1 eq_refl (dec_clock z) _ Ix) as A;rewrite R,word_add_n2w in A;exact A.
+ pose proof(nested_stride_sound (strlit "n") (snd database_rows) 0 eq_refl (dec_clock z) _ Nn) as A;rewrite R,(proj1 WORD_ADD_0) in A;exact A.
+ pose proof(nested_stride_sound (strlit "t") (snd database_rows) 0 eq_refl (dec_clock z) _ T) as A;rewrite R,(proj1 WORD_ADD_0) in A;exact A.
+ pose proof(nested_stride_sound (strlit "slice_arr") (snd database_rows) 0 eq_refl (dec_clock z) _ B) as A;rewrite R,(proj1 WORD_ADD_0) in A;exact A.
+ rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_st") 6) (snd database_rows) eq_refl (dec_clock z) mid None (proj1 M) R);exact Ks.
+ rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_pad") 6) (snd database_rows) eq_refl (dec_clock z) mid None (proj1 M) R);exact Kp.
+ rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "mpt_hash_scratch") 6) (snd database_rows) eq_refl (dec_clock z) mid None (proj1 M) R);exact Ko.
+ rewrite(Earlier a S P O Before);exact Mem.
- injection E as <-;split;[exact Mem|].
assert(Not:i=w2n total).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(cmp_lower_false z (Var Local(strlit "i"))(Var Local(strlit "n")) G) as(x & y & X & Y & Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x)) in X;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y)) in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as <-;injection Y as <-;rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt total);lia);lia. }
subst i;exact Idx. }
exact(Loop s t 0 Start ltac:(lia) Run).
Qed.
End Qz6ab.

Module Qz6ac.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39d Qz70 Qz18f Qzca.

Import Qz3a7 Qz63 Qz4b Qz15d Qz162 Qz5cf Qz159.
Lemma allocating_call_memory {F} vs pc ls rt (s t:state 64 F) ret:
lookup_code guest_table(strlit "alloc")vs=Some(pc,(ls,rt)) ->code s=guest_table ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros L C Run;pose proof L as Shape;unfold lookup_code in Shape;rewrite alloc_lookup_fields in Shape.
destruct(_ && _)%bool eqn:B in Shape;[|discriminate];apply Bool.andb_true_iff in B as[_ OK];apply bool_decide_spec in OK.
inversion OK as[|? arg ? rest Eq Nil];subst;inversion Nil;subst;destruct arg as[[bytes]| |];try discriminate Eq.
injection Shape as <- <- <-;lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st t bytes ret C eq_refl Run) as(p & _ & _ & _ & _ & Mem & _);exact Mem end.
Qed.
Definition header_prefix {F}(p:prog 64):=forall(s t:state 64 F) tab ret,
mapped s ->has_word s(strlit "t")tab ->w2n tab+88<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Lemma prefix_return {F} e:@header_prefix F (panLang.Return e).
Proof.
intros s t tab ret M T Fit E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[|discriminate];destruct(_ <=? _) in E;[injection E as _ <-;reflexivity|discriminate].
Qed.
Lemma prefix_local {F} k sh e q:k<>strlit "t" ->@header_prefix F q ->@header_prefix F (Dec k sh e q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & z & _ & Body & ->).
exact(IH (set_var k v s) z tab ret M (bind_other _ _ _ _ _ Ne T) Fit Body).
Qed.
Lemma prefix_allocate {F} k sh args q:k<>strlit "t" ->@header_prefix F q ->@header_prefix F (DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L;pose proof(allocating_call_memory _ _ _ _ (dec_clock s) _ _ L (proj1 M) Call) as Mem.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "t")tab) by(apply bind_other;[exact Ne|exact T]).
intros cell Low;change(memory last cell=memory s cell);rewrite(IH bound last tab ret (mapped_preserved _ _ _ _ Call M) Tb Fit Body cell Low);change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Lemma prefix_store {F} e off q:off<88 ->@header_prefix F q ->
@header_prefix F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab ret M T Fit Run cell Low;destruct(return_after_store _ _ _ _ _ _ Run) as(u & Put & Tail).
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu;exact T).
rewrite(IH u t tab ret (mapped_preserved _ _ _ _ Put M) Tu Fit Tail cell Low).
eapply(store_above s u _ _ (tab+n2w off)%w (w2n tab) M (increment_eval _ _ _ _ T));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma prefix_read {F} a q:falls_through a=true ->read_only no_reads a=true ->Qz3e.framed(strlit "t")a=true ->
@header_prefix F q ->@header_prefix F (Seq a q).
Proof.
intros Flow Read Frame IH s t tab ret M T Fit E;destruct(returning_sequence _ _ _ _ _ Flow E) as(u & A & B).
pose proof(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ (proj1 M) A) as MG.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Qz3e.framed_sound _ _ Frame _ _ _ A Logic.I);exact T).
intros cell Low;rewrite(IH u t tab ret (mapped_preserved _ _ _ _ A M) Tu Fit B cell Low),(f_equal fst MG:memory u=memory s);reflexivity.
Qed.
Lemma checked_header_prefix {F}:@header_prefix F constructor_tail.
Proof.
unfold constructor_tail,function_body;cbn [guestFn_htab_new body].
repeat first [apply prefix_return|apply prefix_local;[discriminate|]|apply prefix_allocate;[discriminate|]|
lazymatch goal with |- header_prefix(Seq(Store(Op asm.Add [_;Const(n2w ?off)])?e)?q)=>apply(prefix_store e off q);[vm_compute;reflexivity|] end|
apply prefix_read;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem constructor_heap_prefix {F}(s t:state 64 F) tab ret:
mapped s ->heap_ptr_at s tab ->w2n tab<=w2n heap_limit ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Hp Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & mid & last & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st mid (n2w 88) val (proj1 M) eq_refl Call) as(p & Ptr & Room & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n tab+88<=w2n(heap_next tab(n2w 88))) in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
intros cell Low;change(memory last cell=memory s cell);rewrite(checked_header_prefix bound last tab ret (mapped_preserved _ _ _ _ Call M) (bind_same _ _ _) ltac:(pose proof(w2n_lt(heap_next tab(n2w 88)));lia) Body cell Low).
change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End Qz6ac.

Module Qz6ad.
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
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Definition allocated_cell_safe {F}(p:prog 64):=forall(s t:state 64 F)a,
mapped s ->allocated_through(w2n a+8)(globals s) ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma allocated_call_safe {F} kind key f args:(f=strlit "htab_new" \/f=strlit "alloc") ->
@allocated_cell_safe F (Call(Some(Some(kind,key),None))f args).
Proof.
intros Fn s t a M (hp & Hp & Low & Hi) E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E].
destruct(lookup_code _ _ _) as[[pc[ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as[[r|]z] eqn:Run;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
assert(Mem:memory z a=memory s a).
{ rewrite(proj1 M) in L;destruct Fn as[-> | ->].
- assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[|discriminate L]. injection L as P _ _;subst pc.
exact(constructor_heap_prefix (set_locals ls(dec_clock s)) z hp _ M Hp Hi Run a Low).
- rewrite(allocating_call_memory vs pc ls rt (dec_clock s) z _ L (proj1 M) Run);reflexivity. }
destruct kind;exact Mem.
Qed.
Lemma assigned_global_memory {F} key e:@allocated_cell_safe F (Assign Global key e).
Proof.
intros s t a M Hp Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s e);[|discriminate Run].
destruct(is_valid_value _ _ _ _);[injection Run as <-;reflexivity|discriminate Run].
Qed.
End Qz6ad.

Module Qz6ae.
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
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Definition field_constructors(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "trap_with")||bool_decide(f=strlit "htab_new").
Definition global_field key w:exp 64:=Op Add[Var Global key;panLang.Const w].
Definition field_cell_safe {F}(key:varname)(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64),
mapped s ->allocated_through(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n heap_limit ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma field_cell_call {F} key p:@allocated_cell_safe F p ->@field_cell_safe F key p.
Proof. intros P s t a ptr M F0 K Lo Hi Run;exact(P s t a M F0 Run). Qed.
Lemma field_cell_store {F} key w e:w2n w<128 ->@field_cell_safe F key (Store(global_field key w)e).
Proof.
intros Small s t a ptr M H K Low High E.
apply(store_above s t (global_field key w) e (ptr+w)%w (w2n ptr) M).
- unfold global_field;cbn [eval extra.OPT_MMAP];rewrite K;change(Some(ValWord(ptr+(w+n2w 0))%w)=Some(ValWord(ptr+w)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite <- (n2w_w2n w) at 1;rewrite frame_slot_offset;[lia|change(w2n heap_limit) with 2952790016 in High;change(dimword 64) with 18446744073709551616;lia].
- exact E.
- lia.
Qed.
Definition field_tail_safe {F} key (p:prog 64):=forall(s t:state 64 F)(a ptr:word 64)ret,
mapped s ->allocated_through(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n heap_limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma field_tail_return {F} key e:@field_tail_safe F key(panLang.Return e).
Proof. intros s t a ptr ret M H K L B E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma field_tail_sequence {F} key head tail:falls_through head=true ->arena_check table_floor_env head=true ->
List.forallb(entry_ok key field_constructors)(functions guestAst)=true ->keeps_key key field_constructors head=true ->@field_cell_safe F key head ->
@field_tail_safe F key tail ->@field_tail_safe F key(Seq head tail).
Proof.
intros Fall Check Closed Key Head Tail s t a ptr ret M Floor K L Hi E.
destruct(returning_sequence head tail s t ret Fall E) as(u & H & T).
rewrite(Tail u t a ptr ret (mapped_preserved _ _ _ _ H M) (table_run_floor s u head _ _ Check M Floor H (or_introl eq_refl))
ltac:(rewrite(run_keeps_key key _ Closed (head,s) (proj1 M) Key _ _ H);exact K) L Hi T).
exact(Head s u a ptr M Floor K L Hi H).
Qed.
Fixpoint after_global_alloc key(p:prog 64):option(prog 64):=match p with
|Seq a b=>match a with Call(Some(Some(Global,k),None)) f _=>if bool_decide(k=key /\f=strlit "alloc")then Some b else after_global_alloc key b
|_=>after_global_alloc key b end
|Dec _ _ _ b|DecCall _ _ _ _ b=>after_global_alloc key b|_=>None end.
Definition block_state_fields:=match after_global_alloc(strlit "bs")(function_body guestFn_state_init) with Some p=>p|_=>panLang.Skip end.
Example block_state_unchanged_by_tables:List.forallb(entry_ok(strlit "bs")field_constructors)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem block_state_fields_preserve_input {F}:@field_tail_safe F(strlit "bs")block_state_fields.
Proof.
unfold block_state_fields,after_global_alloc,function_body;cbn [guestFn_state_init body].
repeat first[apply field_tail_return|apply field_tail_sequence;[reflexivity|vm_compute;reflexivity|exact block_state_unchanged_by_tables|vm_compute;reflexivity|
first[apply field_cell_store;vm_compute;reflexivity|apply field_cell_call;first[apply assigned_global_memory|apply allocated_call_safe;first[left;reflexivity|right;reflexivity]]]|]].
Qed.
End Qz6ae.

Module Qz6af.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Definition no_segments (_:word 64)(_:N):Prop:=False.
Definition table_constructor_ok size stride half:=
let cap:=2*half in bool_decide(1<=half /\(cap+1)*32<dimword 64 /\table_stride(n2w size)=n2w stride /\
size<=stride /\(cap+1)*stride<dimword 64).
Definition constructor_operands size half:list(exp 64):=[panLang.Const(n2w size);panLang.Const(n2w(2*half))].
Definition local_table_constructor size half:prog 64:=panLang.Call(Some(Some(Local,strlit "t"),None))(strlit "htab_new")(constructor_operands size half).
Definition created_table {F}(s:state 64 F) tab stop size stride:=
heap_ptr_at s stop /\aligned 3 stop /\ w2n tab+88<=w2n stop<=w2n heap_limit /\
empty_owned_table s stop tab size stride no_segments.

Theorem returned_record_constructor {F}(s t:state 64 F) tab size stride half ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->
table_constructor_ok size stride half=true ->has_word s(strlit "key_len")(n2w size) ->
has_word s(strlit "cap")(n2w(2*half)) ->evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\exists stop,created_table t tab stop size stride.
Proof.
intros M Hp Base Limit Al Ok K C Run;apply bool_decide_spec in Ok as(Min & Fit & Str & W & Size).
destruct(construct_owned_destination s t tab size stride half ret no_segments M Hp Base Limit Al K C Min Fit Str W Size
ltac:(intros b len X;contradiction) Run) as(Id & stop & Ptr & A & Grow & Empty).
pose proof Empty as(ks & ns & ord & h & ((Floor & NR & _) & _) & _ & _ & _ & _ & _ & _ & End & _).
assert(Credit:allocated_through(w2n tab)(globals t)).
{ apply(table_run_floor s t (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M);[exists tab;split;[exact Hp|lia]|exact Run|right;exists ret;reflexivity]. }
destruct Credit as(q & P & Low & Fits);rewrite Ptr in P;injection P as <-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact A|split;[lia|exact Empty]]]].
Qed.

Lemma record_constructor_call {F}(s t:state 64 F) tab size stride half:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->
table_constructor_ok size stride half=true ->evaluate(local_table_constructor size half,s)=(None,t) ->
has_word t(strlit "t")tab /\(exists stop,created_table t tab stop size stride) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M Hp Low Hi Al Ok Run;destruct(returning_local_call s t (Some(strlit "t")) _ _ Run) as(p & ls & sh & ret & fin & (vs & A & Lookup & Tick) & E & Frame & Loc).
cbn [constructor_operands extra.OPT_MMAP eval] in A;injection A as <-.
unfold lookup_code in Lookup;rewrite(proj1 M) in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st) in E end.
destruct(returned_record_constructor en fin tab size stride half ret M Hp Low Hi Al Ok eq_refl eq_refl E) as(-> & stop & New).
split;[unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exists stop;change(created_table (state_frame t) tab stop size stride);rewrite Frame;exact New.
- intros a Fits;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(fresh_table_keeps_cell en fin tab _ a M Hp Hi Fits E).
Qed.
End Qz6af.

Module Qz6b0.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6af Qzdb Qz183.
Lemma empty_header_transport {F}(s t:state 64 F) (hp stop tab:word 64) size stride owns:
empty_owned_table s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->empty_owned_table t stop tab size stride owns.
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep) Grows Dom Cell.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold root_known_empty;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.

Record record_table:= {
record_offset:N; record_key_size:N; record_stride:N; record_half:N
}.
Definition install_field record row :=
panLang.Store (global_field record(n2w(record_offset row))) (Var Local(strlit "t")).
Definition stored_record_table {F}(s:state 64 F)(record tab endp:word 64)(row:record_table) :=
leaf_table_slot s record (record_offset row) tab /\w2n tab+88<=w2n endp /\
empty_owned_table s endp tab (record_key_size row)(record_stride row) no_segments.
Lemma table_field_store {F}(s t:state 64 F) record name tab endp width row:
FLOOKUP(globals s)name=Some(ValWord record) ->has_word s(strlit "t")tab ->
record_offset row+8<=width ->w2n record+width<=w2n tab ->created_table s tab endp (record_key_size row)(record_stride row) ->
evaluate(install_field name row,s)=(None,t) ->
stored_record_table t record tab endp row /\globals t=globals s /\locals t=locals s /\
forall a,a<>(record+n2w(record_offset row))%w ->memory t a=memory s a.
Proof.
intros Rec T Off Base (Hp & Al & Bounds & Layout) Run.
assert(Addr:eval s(global_field name(n2w(record_offset row)))=Some(ValWord(record+n2w(record_offset row))%w)).
{ unfold global_field;cbn [eval extra.OPT_MMAP];rewrite Rec;change(Some(ValWord(record+(n2w(record_offset row)+n2w 0))%w)=Some(ValWord(record+n2w(record_offset row))%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(stored_scalar s t _ (Var Local(strlit "t")) _ (Word tab) Addr T Run) as(D & Cell & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
assert(UG:locals t=locals s /\globals t=globals s) by(exact(store_keeps_bindings _ _ _ _ Run)).
split;[split;[split;[rewrite Dom;exact D|exact Cell]|split;[lia|]]|tauto].
apply(empty_header_transport s t endp endp tab _ _ _ Layout ltac:(lia) Dom).
intros k K;unfold gas_cell;apply Other;intro E;apply(f_equal w2n) in E.
rewrite !frame_slot_offset in E by(pose proof(w2n_lt endp);lia);lia.
Qed.
End Qz6b0.

Module Qz6b1.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6af Qzdb Qz183.
Import Qz6b0.
Fixpoint records_in_order {F}(s:state 64 F)(base lo hi:word 64)(rows:list record_table):Prop:=
match rows with
|[]=>w2n lo<=w2n hi
|r::more=>exists tab stop,w2n lo<=w2n tab /\stored_record_table s base tab stop r /\
w2n stop<=w2n hi /\records_in_order s base stop hi more
end.
Definition outside_fields (base a:word 64)(rows:list record_table):=
forall r,List.In r rows ->a<>(base+n2w(record_offset r))%w.
Definition records_result {F}(s t:state 64 F)(base initial last:word 64) rows :=
heap_ptr_at t last /\aligned 3 last /\w2n initial<=w2n last<=w2n heap_limit /\
records_in_order t base initial last rows /\
forall a,w2n a+8<=w2n initial ->outside_fields base a rows ->memory t a=memory s a.

Lemma prepend_stored_table {F}(s u t:state 64 F) base tab stop last width row rows:
(forall r,List.In r (row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
w2n base+width<=w2n tab ->stored_record_table u base tab stop row ->
memaddrs t=memaddrs u ->
(forall a,w2n a+8<=w2n tab ->a<>(base+n2w(record_offset row))%w ->memory u a=memory s a) ->
records_result u t base stop last rows ->records_result s t base tab last(row::rows).
Proof.
intros Size Fresh Before (Slot & Range & Layout) Dom Prefix (Hp & Al & End & Built & Frame).
pose proof(Size row (or_introl eq_refl)) as Off.
pose proof(w2n_lt tab) as Fit.
assert(Field:memory t(base+n2w(record_offset row))%w=memory u(base+n2w(record_offset row))%w).
{ apply Frame;[rewrite frame_slot_offset by lia;lia|].
intros r Member E;specialize(Fresh r Member);specialize(Size r(or_intror Member));apply(f_equal w2n) in E;rewrite !frame_slot_offset in E by lia;lia. }
assert(Head:forall k,k<=80 ->gas_cell t tab k=gas_cell u tab k).
{ intros k K;unfold gas_cell;apply Frame;[rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia|].
intros r Member E;specialize(Size r(or_intror Member));apply(f_equal w2n) in E;
rewrite !frame_slot_offset in E by(pose proof(w2n_lt stop);lia);lia. }
split;[exact Hp|split;[exact Al|split;[lia|split]]].
- exists tab,stop;split;[lia|split;[|split;[lia|exact Built]]].
split;[destruct Slot as(D & C);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Field;exact C]|split;[exact Range|]].
exact(empty_header_transport u t stop stop tab _ _ _ Layout ltac:(lia) Dom Head).
- intros a Low Apart;rewrite Frame;[apply Prefix;[exact Low|apply(Apart row);now left]|lia|intros r I;apply(Apart r);now right].
Qed.
End Qz6b1.

Module Qz6b2.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682.
Import Qz6af Qzdb Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Definition record_chain name row tail:prog 64:=
Seq(local_table_constructor(record_key_size row)(record_half row))(Seq(install_field name row)tail).
Definition record_tail_contract {F}(name:varname) width rows (p:prog 64):=
forall(s t:state 64 F)(base hp:word 64)ret,
mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists stop,records_result s t base hp stop rows.
Definition installed_record_name n:=n=strlit "ts" \/n=strlit "bs".
Lemma record_constructors_closed n:installed_record_name n ->
forallb(entry_ok n field_constructors)(functions guestAst)=true.
Proof. intros [->| ->];vm_compute;reflexivity. Qed.

Lemma put_created_record_field {F} name width rows (row:record_table) tail:
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@record_tail_contract F name width rows tail ->
forall(s t:state 64 F) base tab hp ret,
mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->has_word s(strlit "t")tab ->
sourceBase<=w2n tab ->w2n base+width<=w2n tab ->created_table s tab hp(record_key_size row)(record_stride row) ->
evaluate(Seq(install_field name row)tail,s)=(Some(panSem.Return ret),t) ->
exists stop,records_result s t base tab stop(row::rows).
Proof.
intros Width Dist IH s t base tab hp ret M G T Low Room Created E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Write & Tail).
destruct(table_field_store s u base name tab hp width row G T (Width row (or_introl eq_refl)) Room Created Write)
as(Stored & Globals & Loc & Other).
destruct Created as(Ptr & Al & End & _).
destruct(IH u t base hp ret (mapped_preserved _ _ _ _ Write M) ltac:(rewrite Globals;exact G)
ltac:(unfold heap_ptr_at in *;rewrite Globals;exact Ptr) Al ltac:(lia) ltac:(lia) ltac:(lia) Tail) as(stop & Post).
exists stop;exact(prepend_stored_table s u t base tab hp stop width row rows Width Dist Room Stored
(proj1(evaluate_invariants _ _ _ _ Tail)) (fun a _ X=>Other a X) Post).
Qed.
Lemma record_chain_sound {F} name width rows (row:record_table) tail:
installed_record_name name ->table_constructor_ok (record_key_size row)(record_stride row)(record_half row)=true ->
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@record_tail_contract F name width rows tail ->@record_tail_contract F name width(row::rows)(record_chain name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
unfold record_chain in Run.
destruct(returning_sequence (local_table_constructor (record_key_size row)(record_half row)) _ _ _ _ eq_refl Run) as(mid & New & Tail).
destruct(record_constructor_call s mid hp _ _ _ M Ptr Low Limit Al Ok New) as(T & (endp & Created) & Old).
assert(Gmid:FLOOKUP(globals mid)name=Some(ValWord base)).
{ rewrite(run_keeps_key name field_constructors (record_constructors_closed name Name)
(local_table_constructor (record_key_size row)(record_half row),s)(proj1 M) eq_refl _ _ New);exact G. }
destruct(put_created_record_field name width rows row tail Width Dist IH mid t base hp endp ret
(mapped_preserved _ _ _ _ New M) Gmid T Low Room Created Tail) as(stop & H & A & E & Tables & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact Tables|]]]].
intros a B X;rewrite Frame by assumption;exact(Old a B).
Qed.
End Qz6b2.

Module Qz6b3.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682.
Import Qz6af Qzdb Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2.
Definition record_bind name row tail:prog 64:=DecCall(strlit "t")One(strlit "htab_new")(constructor_operands (record_key_size row)(record_half row))(Seq(install_field name row)tail).

Lemma records_ignore_locals {F}(s t:state 64 F) base lo hi rows:
state_frame s=state_frame t ->records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Eq;revert lo;induction rows as[|r rs IH];intros lo H;[exact H|].
destruct H as(tab & stop & Begin & Stored & Bound & Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact Bound|exact(IH stop Tail)]]].
change(stored_record_table(state_frame t)base tab stop r);rewrite <-Eq;exact Stored.
Qed.
Lemma record_bind_sound {F} name width rows (row:record_table) tail:
installed_record_name name ->table_constructor_ok (record_key_size row)(record_stride row)(record_half row)=true ->
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@record_tail_contract F name width rows tail ->@record_tail_contract F name width(row::rows)(record_bind name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & p & ls & sh & value & mid & fin & A & L & New & Tail & ->).
cbn [constructor_operands extra.OPT_MMAP eval] in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M) in L.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st) in New end.
destruct(returned_record_constructor en mid hp _ _ _ value M Ptr Low Limit Al Ok eq_refl eq_refl New) as(-> & endp & Created).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in Tail end.
assert(Binding:FLOOKUP(globals pre)name=Some(ValWord base)).
{ change(FLOOKUP(globals mid)name=Some(ValWord base));rewrite(run_keeps_key name field_constructors
(record_constructors_closed name Name)(function_body guestFn_htab_new,en)(proj1 M) ltac:(vm_compute;reflexivity) _ _ New);exact G. }
destruct(put_created_record_field name width rows row tail Width Dist IH pre fin base hp endp ret
(mapped_preserved _ _ _ _ New M) Binding (bind_same _ _ _) Low Room Created Tail) as(stop & H & A & E & Tables & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact(records_ignore_locals fin (leave_local s fin (strlit "t")) base hp stop _ eq_refl Tables)|]]]].
intros a B X;change(memory fin a=memory s a);rewrite Frame by assumption;exact(fresh_table_keeps_cell en mid hp _ a M Ptr Limit B New).
Qed.
Fixpoint plan_fields_ok width (rows:list record_table):bool:=match rows with
|[]=>true
|r::rs=>table_constructor_ok(record_key_size r)(record_stride r)(record_half r) &&
(record_offset r+8<=?width) && forallb(fun k=>negb(record_offset k=?record_offset r))rs &&
plan_fields_ok width rs end.
Lemma planned_offsets width rows:plan_fields_ok width rows=true ->forall r,List.In r rows ->record_offset r+8<=width.
Proof.
induction rows as[|h tl IH];intros Check r In;[contradiction|];cbn [plan_fields_ok] in Check;
repeat rewrite andb_true_iff in Check;destruct Check as(((_ & B) & _) & C).
destruct In as[<-|In];[now apply N.leb_le|exact(IH C r In)].
Qed.
Lemma plan_head width row rows:plan_fields_ok width (row::rows)=true ->
table_constructor_ok(record_key_size row)(record_stride row)(record_half row)=true /\
(forall r,List.In r(row::rows) ->record_offset r+8<=width) /\
(forall r,List.In r rows ->record_offset r<>record_offset row) /\plan_fields_ok width rows=true.
Proof.
intros C;pose proof(planned_offsets width _ C) as Bound;cbn [plan_fields_ok] in C;repeat rewrite andb_true_iff in C.
destruct C as(((Ok & _) & Different) & Good);split;[exact Ok|split;[exact Bound|split;[|exact Good]]].
rewrite forallb_forall in Different;intros r In;specialize(Different r In);apply negb_true_iff,N.eqb_neq in Different;exact Different.
Qed.
Theorem checked_record_chain {F} name width rows tail:
installed_record_name name ->plan_fields_ok width rows=true ->@record_tail_contract F name width [] tail ->
@record_tail_contract F name width rows (fold_right(record_chain name)tail rows).
Proof.
intros Name;induction rows as[|r rs IH];intros Check End;[exact End|].
destruct(plan_head width r rs Check) as(Ok & B & D & More).
apply(record_chain_sound name width rs r _ Name Ok B D);exact(IH More End).
Qed.
End Qz6b3.

Module Qz6b4.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682.
Import Qz6af Qzdb Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2.
Import Qz6b3.
Theorem record_sequence_prefix {F} name width rows tail (s t:state 64 F) base hp ret:
installed_record_name name ->plan_fields_ok width rows=true ->mapped s ->
FLOOKUP(globals s)name=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(fold_right(record_chain name)tail rows,s)=(Some(panSem.Return ret),t) ->
exists mid stop,records_result s mid base hp stop rows /\mapped mid /\memaddrs mid=memaddrs s /\
FLOOKUP(globals mid)name=Some(ValWord base) /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
intros Name;revert s hp;induction rows as[|row rows IH];intros s hp Good M G Ptr Al Low Room Limit Run.
- exists s,hp;split;[split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]]|auto].
- destruct(plan_head _ _ _ Good) as(Ok & Width & Fresh & Checked).
change(evaluate(record_chain name row (fold_right(record_chain name)tail rows),s)=(Some(panSem.Return ret),t)) in Run.
unfold record_chain in Run;destruct(returning_sequence (local_table_constructor _ _) _ _ _ _ eq_refl Run) as(after & C & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(u & Write & More).
destruct(record_constructor_call s after hp _ _ _ M Ptr Low Limit Al Ok C) as(T & (hi & Created) & Old).
assert(Ga:FLOOKUP(globals after)name=Some(ValWord base)).
{ rewrite(run_keeps_key name field_constructors (record_constructors_closed name Name)
(local_table_constructor(record_key_size row)(record_half row),s)(proj1 M) eq_refl _ _ C);exact G. }
destruct(table_field_store after u base name hp hi width row Ga T (Width row(or_introl eq_refl)) Room Created Write)
as(Stored & Globals & Loc & Other).
destruct Created as(H & Align & Limit2 & _).
destruct(IH u hi Checked (mapped_preserved _ _ _ _ Write(mapped_preserved _ _ _ _ C M))
ltac:(rewrite Globals;exact Ga) ltac:(unfold heap_ptr_at in *;rewrite Globals;exact H)
Align ltac:(lia) ltac:(lia) ltac:(lia) More) as(mid & stop & Post & Mm & Dom & Gm & Tail).
exists mid,stop;split.
+ apply(prepend_stored_table s u mid base hp hi stop width row rows Width Fresh Room Stored Dom);[|exact Post].
intros a B X;rewrite Other by exact X;exact(Old a B).
+ split;[exact Mm|split;[rewrite Dom,(proj1(evaluate_invariants _ _ _ _ Write)),(proj1(evaluate_invariants _ _ _ _ C));reflexivity|auto]].
Qed.
End Qz6b4.

Module Qz6b5.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz685 Qz69e Qz682.
Import Qz6af Qzdb Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz5d1 Qz357 Qz131 Qz6b2 Qz6b3 Qz6b4 Qz657 Qz72.
Definition block_rows:list record_table:=[
Build_record_table 8 20 24 128;Build_record_table 16 20 24 128;Build_record_table 24 52 56 128;
Build_record_table 32 20 24 32;Build_record_table 40 52 56 32;Build_record_table 48 32 32 32].
Definition account_index_table:=Build_record_table 72 20 24 128.
Definition set_zero_field off:prog 64:=panLang.Store(global_field(strlit "bs")(n2w off))(panLang.Const(n2w 0)).
Definition allocated_global key e:prog 64:=panLang.Call(Some(Some(Global,strlit key),None))(strlit "alloc")[e].
Definition journal_tail:prog 64:=
Seq(allocated_global "sk_buf" (panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "journal_cap")(panLang.Const(n2w 524288)))
(Seq(allocated_global "journal" (Panop Mul[Var Global(strlit "journal_cap");panLang.Const(n2w 32)]))
(Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))
(Seq(Assign Global(strlit "ts")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))))))).
Definition block_extra:=Seq(set_zero_field 56)(Seq(set_zero_field 64)(record_chain(strlit "bs")account_index_table journal_tail)).
Example block_initializer_shape:block_state_fields=Seq(panLang.Store(global_field(strlit "bs")(n2w 0))(Var Global(strlit "ws")))
(fold_right(record_chain(strlit "bs"))block_extra block_rows).
Proof. reflexivity. Qed.
Example block_rows_checked:plan_fields_ok 80 block_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma protected_global_step {F} p q:
falls_through p=true ->arena_check allocator_only p=true ->arena_check table_floor_env p=true ->
keeps_key(strlit "bs")field_constructors p=true ->@allocated_cell_safe F p ->
@record_tail_contract F(strlit "bs")80 [] q ->@record_tail_contract F(strlit "bs")80 [](Seq p q).
Proof.
intros Fall Align Floor Stable Keep IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(returning_sequence p q s t ret Fall Run) as(mid & Head & Tail).
destruct(table_run_floor s mid p None (w2n hp) Floor M ltac:(exists hp;split;[exact Ptr|lia]) Head (or_introl eq_refl)) as(h & H & B & End).
destruct(credit_check_sound _ unrelated_heap_alignment _ allocator_aligned_heap p Align s mid None M (ex_intro _ hp (conj Ptr Al)) Head Logic.I) as(h2 & P & Ah).
rewrite H in P;injection P as <-.
destruct(IH mid t base h ret (mapped_preserved _ _ _ _ Head M)
ltac:(rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (p,s)(proj1 M)Stable _ _ Head);exact G) H Ah ltac:(lia) ltac:(lia) End Tail) as(stop & P & A & E & _ & Frame).
exists stop;split;[exact P|split;[exact A|split;[lia|split;[change(w2n hp<=w2n stop);lia|]]]].
intros a Bound X;rewrite Frame by(first[lia|exact X]);apply(Keep s mid a M);[exists hp;split;[exact Ptr|lia]|exact Head].
Qed.
Theorem journal_tail_checked {F}:@record_tail_contract F(strlit "bs")80 [] journal_tail.
Proof.
unfold journal_tail,allocated_global;repeat first[apply protected_global_step;[reflexivity|reflexivity|reflexivity|reflexivity|first[apply assigned_global_memory|apply allocated_call_safe;now right]|]].
intros s t base hp ret M G Ptr Al Low Room Limit Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;injection Run as _ <-.
exists hp;split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]].
Qed.
End Qz6b5.

Module Qz6b6.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Section FixedBuffer.
Variable key:mlstring.
Variable bytes:N.
Hypothesis sized:bytes<=scratchStart.
Definition buffer_alloc:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w bytes)].
Definition buffer_alloc_mark(p:prog 64):=match p with
|Call(Some(Some(Global,k),None)) f [Const n]=>bool_decide(k=key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w bytes)
|_=>false end.
Lemma buffer_alloc_selected:buffer_alloc_mark buffer_alloc=true.
Proof. unfold buffer_alloc_mark,buffer_alloc;repeat rewrite Bool.andb_true_iff;repeat split;apply bool_decide_spec;reflexivity. Qed.
Definition foreign_buffer_update(p:prog 64):=negb(compound_cmd p)&&negb(keeps_key key(fun _=>true)p)&&negb(buffer_alloc_mark p).
Hypothesis buffer_only_update:forallb(excluded_entry foreign_buffer_update(fun _=>true))(functions guestAst)=true.
Hypothesis buffer_alloc_heap_observer:forallb(excluded_entry buffer_alloc_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry buffer_alloc_mark init_only)(functions guestAst)=true.
Hypothesis buffer_alloc_callees:forallb(entry_ok key writer_family)(functions guestAst)=true.
Lemma buffer_alloc_exact p:buffer_alloc_mark p=true ->p=buffer_alloc.
Proof.
intro Q;unfold buffer_alloc_mark in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q;
destruct Q as((K & Fn) & N);apply bool_decide_spec in K,Fn,N;subst;reflexivity.
Qed.
Definition buffer_range (gs:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP gs key=Some(ValWord w) /\w2n w+bytes<=scratchStart.
Lemma buffer_alloc_post {F}(s:state 64 F):code s=guest_table -> heap_in_range s ->global_post buffer_range 0 buffer_alloc s.
Proof.
intros C (hp & Hp & Lo & Fit & Align) r t Run Ok Low (old & Old & OldRange).
unfold buffer_alloc in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]) as[[p [ls rt]]|] eqn:L;[|injection Run as <- <-;contradiction].
destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s))) as[res fin] eqn:Body.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(G:FLOOKUP(globals fin)key=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(run_keeps_key _ _ buffer_alloc_callees (body,entry) C ltac:(apply(lookup_guest_entry _ _ _ _ _ _ buffer_alloc_callees alloc_lookup_fields);reflexivity) _ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as <- <-;contradiction || (exists old;split;assumption)].
destruct(negb _) in Run;[injection Run as <- <-;contradiction|];destruct(is_valid_value _ _ _ _) in Run;[injection Run as <- <-|injection Run as <- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(heap_alloc_return entry fin (n2w bytes) v C eq_refl Body) as(ptr & Start & Space & End & -> & _) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr)) in Start;rewrite Hp in Start;injection Start as <-.
exists hp;split;[cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|].
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(unfold scratchStart in sized;change(dimword 64) with 18446744073709551616;lia);change(w2n heap_limit) with scratchStart in End;lia.
Qed.
Theorem reached_buffer_range {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
buffer_range(globals start) ->forall p s,reached Qz1d.entry_call start p s ->buffer_range(globals s).
Proof.
intros M Base Initial;apply(global_at_sites [key] buffer_range).
- intros g h Same (w & W & Bound);exists w;rewrite(Same _ (or_introl eq_refl));auto.
- exact(proj1 M).
- intros p s At Simple;pose proof(excluded_reach foreign_buffer_update(fun _=>true)buffer_only_update Qz1d.entry_call start p s (proj1 M) eq_refl At) as Good.
unfold foreign_buffer_update in Good;rewrite Simple in Good;cbn [negb andb] in Good.
destruct(keeps_key key(fun _=>true)p)eqn:Safe;[left;intros k [<-|[]];exact Safe|right].
assert(Mark:buffer_alloc_mark p=true) by(destruct(buffer_alloc_mark p);[reflexivity|discriminate Good]).
apply buffer_alloc_exact in Mark;subst p;apply buffer_alloc_post;[exact(path_code _ _ (proj1 M) _ _ At)|].
exact(source_selected_heap buffer_alloc_mark (proj1 buffer_alloc_heap_observer)(proj2 buffer_alloc_heap_observer)
eq_refl eq_refl eq_refl start s buffer_alloc M Base buffer_alloc_selected At).
- exact Initial.
Qed.
Hypothesis starts_zero:declared_literal key(n2w 0)false guestAst=true.
Lemma initialized_buffer_range {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->buffer_range(globals t).
Proof. intro D;exists(n2w 0);split;[apply(declared_literal_sound key _ guestAst s t false);[discriminate|exact D|exact starts_zero]|change(0+bytes<=scratchStart);exact sized]. Qed.

End FixedBuffer.
End Qz6b6.

Module Qz6b7.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b6.
Definition sk_key:=strlit "sk_buf".
Definition sk_alloc:=buffer_alloc sk_key 64.
Definition sk_alloc_mark:=buffer_alloc_mark sk_key 64.
Definition foreign_sk_update:=foreign_buffer_update sk_key 64.
Example sk_only_update:forallb(excluded_entry foreign_sk_update(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sk_alloc_heap_observer:forallb(excluded_entry sk_alloc_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry sk_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example sk_alloc_callees:forallb(entry_ok sk_key writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Definition sk_range:=buffer_range sk_key 64.


Theorem reached_storage_key_range {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
sk_range(globals start) ->forall p s,reached Qz1d.entry_call start p s ->sk_range(globals s).
Proof. apply(reached_buffer_range sk_key 64 ltac:(change(64<=2952790016);lia) sk_only_update sk_alloc_heap_observer sk_alloc_callees). Qed.
Lemma initialized_sk_range {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->sk_range(globals t).
Proof. apply(initialized_buffer_range sk_key 64 ltac:(change(64<=2952790016);lia) eq_refl). Qed.
End Qz6b7.

Module Qz6b8.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz2b7 Qz2b8 Qz14f Qz7e Qz431.
Import Qz5e4.
Import Qz5e5 Qz17e Qz7f Qz15f Qz93.
Import extra.
Lemma memcpy_call_writes {F}(s:state 64 F) de se le dst size addr:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s le=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=w2n addr ->all_writes_safe addr (copy_call de se le)s.
Proof.
intros C D Len Fit Cap q t R;destruct(reach_first _ _ _ _ R) as[(<- & <-)|(b & u & Edge & Inside)];[exact Logic.I|].
unfold copy_call in Edge;inversion Edge;subst.
match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Tick) end.
cbn [OPT_MMAP] in Args;rewrite D,Len in Args;destruct(eval s se)as[v|] in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inside with reached _ ?en _ _=>pose proof(memcpy_reached_writes en dst size addr eq_refl eq_refl Fit Cap) as(Word & Byte) end.
destruct q;cbn [single_write_safe];try exact Logic.I;[intros dst0 v0;apply(Word _ _ _ dst0 v0 Inside)|intros dst0;apply(Byte _ _ _ dst0 Inside)].
Qed.
Theorem storage_key_reached_writes {F}(s:state 64 F) buf addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n addr ->table_writes_separate (function_body guestFn_sk_make)s addr.
Proof.
intros C Buf Cap;assert(Fit:w2n buf+20<dimword 64) by(pose proof(w2n_lt addr);lia).
apply writes_safe_separate;change(all_writes_safe addr(Seq storage_key_copy1(Seq storage_key_copy2 storage_key_return))s).
apply safe_write_seq;[exact(memcpy_call_writes s (Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)) buf 20 addr C Buf eq_refl ltac:(vm_compute;reflexivity) ltac:(lia))|].
intros u One;pose proof(Qz93.globals_check_sound _ copy_globals_env storage_key_copy1 eq_refl _ _ _ C One) as G.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ One) C).
apply safe_write_seq;[|intros v Two;apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad]].
apply(memcpy_call_writes u _ _ _ (buf+n2w 20)%w 32 addr Cu);[apply gas_address_eval;rewrite G;exact Buf|reflexivity|vm_compute;reflexivity|rewrite frame_slot_offset by lia;lia].
Qed.
End Qz6b8.

Module Qz6b9.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz2b7 Qz2b8 Qz14f Qz7e Qz431.
Import Qz5e4 Qz3e.
Import list.
Definition field_source {F}(s:state 64 F) src key:=eval s(Var src key).
Definition field_words {F} (width:varkind->varname->option N)(s:state 64 F):=forall src key count v,
width src key=Some count ->field_source s src key=Some v ->list.LENGTH(flatten v)=count.
Lemma misses_packed_words (words:list(word_lab 64)) dst addr:
w2n dst+8*list.LENGTH words<=w2n addr ->misses_words addr dst words.
Proof.
revert dst;induction words as[|w tail IH];intros dst Bound;[exact Logic.I|].
cbn [list.LENGTH] in Bound;split;[intro Eq;subst;lia|].
apply IH;change byte.bytes_in_word with (n2w 8:word 64).
rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
Qed.
Fixpoint packed_fields (base:varname) (size:N) (width:varkind->varname->option N)(p:prog 64):bool:=
match p with
|Seq(Store(Op Add[Var Local k;Const off])(Var src key))tail=>
bool_decide(k=base) &&(match width src key with Some count=>w2n off+8*count<=?size|None=>false end)&&packed_fields base size width tail
|panLang.Return _=>true|_=>false end.
Lemma packed_fields_separate {F} base size width p:
packed_fields base size width p=true ->forall(s:state 64 F) ptr addr,
has_word s base ptr ->field_words width s ->w2n ptr+size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction p;intro Check;try discriminate Check;intros s ptr addr Ptr Fields Bound.
2:{ apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad]. }
cbn [packed_fields] in Check;repeat match type of Check with context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Check|fail 1] end.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Eq & Fit) & Tail);apply bool_decide_spec in Eq;subst.
lazymatch type of Fit with context[match ?lookup with _=>_ end]=>destruct lookup as[count|] eqn:Width in Fit;[|discriminate Fit] end.
apply N.leb_le in Fit;apply safe_write_seq.
- apply safe_simple_write;[|intros q t Bad;inversion Bad].
intros dst val D V;match type of D with eval _ (Op Add[_;Const ?i])=_=>change(eval s(increment base i)=Some(ValWord dst)) in D;rewrite(increment_eval _ _ _ _ Ptr) in D;injection D as <-;
rewrite <-(n2w_w2n i) end.
apply misses_packed_words;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);rewrite(Fields _ _ _ val Width V);lia.
- intros u E;destruct(store_keeps_bindings _ _ _ _ E) as(L & G).
apply(IHp2 Tail u ptr addr);[unfold has_word;rewrite L;exact Ptr| |exact Bound].
intros source name count' value W;unfold field_source;destruct source;cbn [eval];rewrite L || rewrite G;exact(Fields _ _ _ value W).
Qed.
End Qz6b9.

Module Qz6ba.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b9 Qz5e4 Qz2f0 Qz1a2 Qz4ab Qz1a3 Qz4c8.
Import list.
Import extra.
Definition acct_fields:=(match function_body guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>Skip end).
Definition acct_width (src:varkind)(key:varname):option N:=match src with
|Local=>if decide(key=strlit "balance")then Some 4 else if bool_decide(key=strlit "nonce")||bool_decide(key=strlit "code_hash") then Some 1 else None
|Global=>if decide(key=strlit "empty_trie_root")then Some 1 else None end.
Example account_fields_fit:packed_fields(strlit "a")56 acct_width acct_fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition acct_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 56)|_=>false end.
Example account_alloc_writers:forallb(excluded_entry acct_alloc_mark writer_family)(functions guestAst)=true /\forallb(excluded_entry acct_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition acct_decl_params:=[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)].
Example account_declaration:FLOOKUP guest_table(strlit "acct_new")=Some(acct_decl_params,(function_body guestFn_acct_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma account_inputs {F}(s:state 64 F) args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "acct_new")args=Some(p,(ls,rt)) ->
exists (nonce balance hash:panSem.v 64),FLOOKUP ls(strlit "nonce")=Some nonce /\FLOOKUP ls(strlit "balance")=Some balance /\FLOOKUP ls(strlit "code_hash")=Some hash /\
shape_of nonce=One /\shape_of balance=Comb[One;One;One;One] /\shape_of hash=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,account_declaration in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv [acct_decl_params] in Shapes;repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
do 3 eexists;repeat split;reflexivity || symmetry;assumption.
Qed.
Local Opaque acct_fields function_body guest_table evaluate.
Theorem account_constructor_writes {F}(start s:state 64 F) site args p ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->global_word start(strlit "empty_trie_root") ->
reached Qz1d.entry_call start site s ->calls_here site(strlit "acct_new")args ->
Qz7e.entry_call s(strlit "acct_new")args p ls rt ->scratchStart<=w2n addr ->
table_writes_separate p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Trie At Here Enter Floor;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C account_declaration L) as ->.
destruct(account_inputs _ _ _ _ _ C L) as(nonce & balance & hash & N & B & H & Sn & Sb & Sh).
set(en:=set_locals ls(dec_clock s));assert(Site:reached Qz1d.entry_call start(function_body guestFn_acct_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(source_selected_heap acct_alloc_mark (proj1 account_alloc_writers)(proj2 account_alloc_writers) eq_refl eq_refl eq_refl start en (function_body guestFn_acct_new) M Base eq_refl Site)as(hp & Hp & Lo & Hi & Align).
pose proof(reached_global_word _ _ _ _ _ Site Trie) as TE.
apply writes_safe_separate;intros q t Path.
assert(Form:function_body guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]acct_fields) by reflexivity.
rewrite Form in Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(b & u & Edge & More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(av & AA & LL & _);injection AA as <- end.
all:unfold lookup_code in LL;rewrite C in LL || change(code en) with (code s) in LL;try rewrite C in LL;rewrite alloc_lookup_fields in LL;destruct(_ && _)%bool in LL;[injection LL as <- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed (function_body guestFn_alloc) st q t C ltac:(vm_compute;reflexivity) More) as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(heap_alloc_return st z (n2w 56) v C eq_refl E) as(ptr & Old & Room & End & Ret & _) end.
subst val.
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return _),?z) |- _=>pose proof(global_word_after _ st _ _ (strlit "empty_trie_root") TE E) as(zero & Z) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Hi);change(w2n(n2w 56:word 64)) with 56 in Room;change(w2n heap_limit) with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>eapply(packed_fields_separate _ _ _ _ account_fields_fit st hp addr) end;[reflexivity| |lia|exact More].
intros src key count val Width Read;unfold acct_width in Width;unfold field_source in Read.
destruct src.
+ cbn [eval set_var set_locals locals] in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(key=strlit "balance"))as[->|Diff].
* injection Width as <-;change(FLOOKUP ls(strlit "balance")=Some val) in Read;rewrite B in Read;injection Read as <-.
rewrite length_flatten_eq_size_of_shape,Sb;[reflexivity|rewrite Sb;reflexivity].
* destruct(_ || _)%bool eqn:Name in Width;[injection Width as <-|discriminate Width].
apply Bool.orb_true_iff in Name as[K|K];apply bool_decide_spec in K;subst key;
[change(FLOOKUP ls(strlit "nonce")=Some val) in Read;rewrite N in Read;injection Read as <-;destruct(shaped_one _ Sn) as(w & ->)
|change(FLOOKUP ls(strlit "code_hash")=Some val) in Read;rewrite H in Read;injection Read as <-;destruct(shaped_one _ Sh) as(w & ->)];reflexivity.
+ destruct(decide(key=strlit "empty_trie_root")) as[->|Diff];[injection Width as <-|discriminate Width].
cbn [eval set_var set_locals globals] in Read;rewrite Z in Read;injection Read as <-;reflexivity.
Qed.
End Qz6ba.

Module Qz6bb.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Definition account_remaining f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Lemma account_data_split f:account_writer f=true ->f=strlit "acct_new" \/ f=strlit "sk_make" \/ account_remaining f=true.
Proof.
unfold account_writer;rewrite existsb_exists;intros(g & In & Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto;right;right;reflexivity.
Qed.
End Qz6bb.

Module Qz6bc.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz54c.
Import Qz54e Qz54f Qz159 Qz3e.
Import Qz550 Qz50 Qz54b Qz551.
Import byte alignment.
Import Qz552 Qza4.
Lemma scalar_byte_store {F} (s t:state 64 F) dst rhs a w:
eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
loaded_byte t a=Some(w2w w) /\forall other,other<>a ->loaded_byte t other=loaded_byte s other.
Proof.
intros D V Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite D,V in Run.
cbn [ValWord] in Run;unfold mem_store_byte in Run;destruct(memory s(byte_align a)) as [old] eqn:Old.
destruct(classical_dec(pred_set.IN (byte_align a)(memaddrs s))) as [Dom|];[|discriminate Run].
injection Run as <-;unfold loaded_byte,mem_load_byte;cbn [memory set_memory be memaddrs];split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [|Bad];[|contradiction];destruct(classical_dec _) as [|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Same|];[|reflexivity];rewrite <-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply distinct_lane;congruence]]|reflexivity].
Qed.
Definition small_byte_at {F} (s:state 64 F)(addr:word64):=exists w,loaded_byte s addr=Some w /\w2n w<16.
Lemma small_store {F} (s t:state 64 F) dst rhs a w:
eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte dst rhs,s)=(None,t) ->
small_byte_at t a /\forall b,b<>a ->small_byte_at s b ->small_byte_at t b.
Proof.
intros D V Size W;destruct(scalar_byte_store s t dst rhs a w D V W) as (Here & Keep);split.
- exists(w2w w);split;[exact Here|unfold w2w;rewrite w2n_n2w,N.mod_small;[exact Size|change(w2n w<256);lia]].
- intros b Diff (u & B & Small);exists u;rewrite Keep by exact Diff;auto.
Qed.
Lemma small_nibble_index {F} (s:state 64 F) addr:small_byte_at s addr ->
exists i,i<16 /\eval s(LoadByte(panLang.Const addr))=Some(ValWord(n2w i)).
Proof.
intros(w & Read & Small);exists(w2n w);split;[exact Small|cbn [eval ValWord];fold(loaded_byte s addr);rewrite Read;reflexivity].
Qed.
End Qz6bc.

Module Qz6bd.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz54c.
Import Qz54e Qz54f Qz159 Qz3e.
Import Qz550 Qz50 Qz54b Qz551.
Import byte alignment.
Import wordLang.
Import Qz6bc Qza4.
Definition nibble_op hi (w:word 64):=if hi:bool then wordLang.word_sh ast.Lsr w 4 else wordLang.word_op asm.And[w;n2w 15].
Definition nibble_test hi i:=match nibble_op hi(n2w(N.of_nat i)) with Some w=>w2n w<?16|None=>false end.
Example nibble_values_checked:forallb(nibble_test true)(List.seq 0 256) && forallb(nibble_test false)(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nibble_op_small hi w:w2n w<256 ->exists n,nibble_op hi w=Some n /\w2n n<16.
Proof.
intro Small;destruct(proj1(andb_true_iff _ _)nibble_values_checked) as [H L].
assert(Table:forallb(nibble_test hi)(List.seq 0 256)=true) by(destruct hi;assumption).
rewrite forallb_forall in Table;specialize(Table (N.to_nat(w2n w)) ltac:(apply in_seq;lia)).
unfold nibble_test in Table;rewrite N2Nat.id,n2w_w2n in Table;destruct(nibble_op hi w) as [v|];[exists v;split;[reflexivity|apply N.ltb_lt,Table]|discriminate].
Qed.
Definition nibble_expr hi k:panLang.exp 64:=if hi:bool then panLang.Shift ast.Lsr(panLang.Var Local k)(panLang.Const(n2w 4)) else panLang.Op asm.And[panLang.Var Local k;panLang.Const(n2w 15)].
Lemma byte_yields_nibble {F} (s:state 64 F) k w hi:has_word s k w ->w2n w<256 ->
exists n,eval s(nibble_expr hi k)=Some(ValWord n) /\w2n n<16.
Proof.
intros K Small;destruct(nibble_op_small hi w Small) as(n & Calc & B);exists n;split;[|exact B].
destruct hi;cbn [nibble_expr eval extra.OPT_MMAP];rewrite K;
[change(option_map ValWord (nibble_op true w)=Some(ValWord n))|change(option_map ValWord (nibble_op false w)=Some(ValWord n))];rewrite Calc;reflexivity.
Qed.
Lemma loaded_value_small {F} (s:state 64 F) e v:eval s(panLang.LoadByte e)=Some v ->exists w,v=ValWord w /\w2n w<256.
Proof.
cbn [eval];destruct(eval s e) as [[[a]| | ]|];try discriminate;lazymatch goal with |-context[match ?opt with Some _=>_ | None=>_ end]=>destruct opt as [b|] end;try discriminate.
intros [= <-];exists(w2w b);split;[reflexivity|unfold w2w;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt b) as Bound;change(w2n b<256) in Bound;[exact Bound|change(w2n b<18446744073709551616);lia]].
Qed.
End Qz6bd.

Module Qz6be.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz54c.
Import Qz54e Qz54f Qz159 Qz3e.
Import Qz550 Qz50 Qz54b Qz551.
Import byte alignment.
Import Qz60 Qza3 Qz6bd Qz6bc Qza4 Qz384 Qz46 Qz1b.
Definition nibble_prefix {F} (s:state 64 F) dst count:=forall j,j<count ->small_byte_at s(dst+n2w j)%w.
Lemma append_nibble {F} (s t:state 64 F) dst j a rhs w:
nibble_prefix s dst j ->j<dimword 64 ->eval s a=Some(ValWord(dst+n2w j)%w) ->eval s rhs=Some(ValWord w) ->
w2n w<16 ->evaluate(StoreByte a rhs,s)=(None,t) ->nibble_prefix t dst (j+1).
Proof.
intros Old Room A V B W;destruct(small_store s t a rhs _ w A V B W) as (New & Keep).
intros i I;destruct(N.eq_dec i j) as [->|Diff];[exact New|apply Keep].
- intro E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n) in E;rewrite !w2n_n2w,!N.mod_small in E by lia;lia.
- apply Old;lia.
Qed.
Inductive nibble_pairs d:N->prog 64->Prop:=
|pairs_end:nibble_pairs d(2*d)(Assign Local(strlit "i")(increment(strlit "i")(n2w d)))
|pairs_next off key src p:key<>strlit "out" ->key<>strlit "i" ->off+2<=2*d ->nibble_pairs d(off+2)p ->
nibble_pairs d off(Dec key One(LoadByte src)(Seq(StoreByte(nibble_address off)(nibble_expr true key))
(Seq(StoreByte(nibble_address(off+1))(nibble_expr false key))p))).
Lemma guest_nibble_pairs:nibble_pairs 4 0 nibble_four_body /\nibble_pairs 1 0 nibble_one_body.
Proof. split;repeat first[apply pairs_end|eapply pairs_next;[discriminate|discriminate|lia|]]. Qed.
Lemma nibble_pairs_sound {F} d off p:nibble_pairs d off p ->forall (s t:state 64 F) dst x,
has_word s(strlit "out")dst ->has_word s(strlit "i")(n2w x) ->
2*(x+d)<=dimword 64 ->nibble_prefix s dst(2*x+off) ->evaluate(p,s)=(None,t) ->nibble_prefix t dst(2*(x+d)).
Proof.
induction 1 as [|off key src p Dk Ik Limit Pair IH];intros s t dst x D X Room Prefix Run.
- destruct(assignment_state _ _ _ _ Run) as (w & _ & ->);replace (2*(x+d)) with (2*x+2*d) by lia;exact Prefix.
- destruct(normal_decl _ _ _ _ _ _ Run) as (v & z & Read & Steps & ->).
destruct(loaded_value_small s src v Read) as (w & -> & Small).
set(entry:=set_var key(ValWord w)s) in Steps.
assert(Keys:has_word entry key w /\has_word entry(strlit "out")dst /\has_word entry(strlit "i")(n2w x)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & O & I);destruct(seq_done _ _ _ _ Steps) as (u & A & Tail).
destruct(seq_done _ _ _ _ Tail) as (y & B & End).
destruct(byte_yields_nibble entry key w true K Small) as (hi & Hi & HSmall).
pose proof(append_nibble entry u dst (2*x+off) _ _ hi Prefix ltac:(lia) (nibble_address_eval entry dst x off O I) Hi HSmall A) as P1.
pose proof(store_byte_locals _ _ _ _ A) as L1;pose proof(store_byte_locals _ _ _ _ B) as L2.
assert(Keys:has_word u key w /\has_word u(strlit "out")dst /\has_word u(strlit "i")(n2w x)) by(unfold has_word;rewrite L1;auto).
destruct Keys as (Ku & Ou & Iu);destruct(byte_yields_nibble u key w false Ku Small) as (lo & Lo & LSmall).
replace (2*x+off+1) with (2*x+(off+1)) in P1 by lia.
pose proof(append_nibble u y dst (2*x+(off+1)) _ _ lo P1 ltac:(lia) (nibble_address_eval u dst x (off+1) Ou Iu) Lo LSmall B) as P2.
replace(2*x+(off+1)+1) with (2*x+(off+2)) in P2 by lia.
apply(IH y z dst x);[unfold has_word;rewrite L2;exact Ou|unfold has_word;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
End Qz6be.

Module Qz6bf.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz2b7 Qz2b8 Qz14f Qz7e Qz431.
Import Qz5e4.
Import Qz2e Qza3 Qz31 Qza4 Qz6be.
Lemma reached_nibble_chunk {F} d p:nibble_chunk d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "out")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Fit Room Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad].
- intros q t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(b & u & Step & More)];[exact Logic.I|].
inversion Step;subst;lazymatch type of More with reached _ ?st _ _=>eapply(IHnibble_chunk st dst x size addr) end;try eassumption;
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- pose proof(nibble_address_eval s dst x k D X) as A.
assert(B:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|intros q t Bad;inversion Bad].
intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(2*x+k))%w/8*8) in Eq;lia.
+ intros t Put;pose proof(proj1(byte_write_range _ _ _ _ _ _ _ A B Put)) as L.
apply(IHnibble_chunk t dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.
Lemma reached_nibble_loop {F} dst size addr full d p:
nibble_chunk d p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->
forall x(s:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size -> has_word s(strlit "out")dst ->
all_writes_safe addr (While(chunk_guard(strlit "i")(strlit "n")d full)p)s.
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond x;remember(size-x) as rem;revert x Heqrem.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(reached_nibble_chunk d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(byte_assign_exit p Ordinary (dec_clock s) _ _ B) as Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(nested_stride_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;rewrite word_add_n2w in NI.
pose proof(nested_stride_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.

Theorem nibble_reached_writes {F}(s:state 64 F) dst n addr:
has_word s(strlit "out")dst ->has_word s(strlit "n") n ->w2n n+4<dimword 64 ->
w2n dst+2*w2n n<=w2n addr ->table_writes_separate(function_body guestFn_key_to_nibbles)s addr.
Proof.
intros D Nw Fits Beyond;pose proof(w2n_lt addr) as Max;apply writes_safe_separate;intros q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;match goal with H:eval s(Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(DS:has_word en(strlit "out")dst) by(unfold has_word,en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor en(strlit "i")(strlit "n")0(w2n n)) by(unfold cursor,has_word,en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
eapply safe_write_seq;[| |exact More].
- exact(reached_nibble_loop dst(w2n n)addr true 4 nibble_four_body (proj1 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits ltac:(lia) Beyond 0 en ltac:(lia) Cur DS).
- intros mid Wide;destruct(nibble_loop_writes true 4 nibble_four_body (w2n n)dst (proj1 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits ltac:(lia) 0 en mid ltac:(lia) Cur DS Wide) as(x & Bound & C & DM & _).
apply safe_write_seq.
+ apply(reached_nibble_loop dst(w2n n)addr false 1 nibble_one_body (proj2 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) ltac:(lia) Beyond x mid Bound C DM).
+ intros z End;apply safe_simple_write;[exact Logic.I|intros cmd u Bad;inversion Bad].
Qed.
End Qz6bf.

Module Qz6c0.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b6.
Import Qz6bf Qz4c8.
Import SourceSemantics.
Definition nibble_buffer:=strlit "mpt_nib_scratch".
Example nibble_global_sources:
forallb(excluded_entry (foreign_buffer_update nibble_buffer 64)(fun _=>true))(functions guestAst)=true /\
(forallb(excluded_entry (buffer_alloc_mark nibble_buffer 64)writer_family)(functions guestAst)=true /\
forallb(excluded_entry (buffer_alloc_mark nibble_buffer 64)init_only)(functions guestAst)=true) /\
forallb(entry_ok nibble_buffer writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition trie_key_args:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global nibble_buffer].
Definition invalid_key_copy(p:prog 64):=match p with Call _ f args|DecCall _ _ f args _=>
bool_decide(f=strlit "key_to_nibbles") &&negb(match args with [Var Local key;Const n;Var Global buf]=>
bool_decide(key=strlit "key_hash32") &&bool_decide(n=n2w 32)&&bool_decide(buf=nibble_buffer)|_=>false end)|_=>false end.
Example dispatch_key_arguments:forallb(excluded_entry invalid_key_copy dispatch_member)(functions guestAst)=true /\
excludes_site invalid_key_copy dispatch_member dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_key_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached dispatch_body en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy dispatch_member (proj1 dispatch_key_arguments)
_ _ _ _ C (proj2 dispatch_key_arguments) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qz22.
Local Opaque guestAst.
Theorem initialized_nibble_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start dispatch_body en ->
reached dispatch_body en site s ->calls_here site(strlit "key_to_nibbles")args ->
Qz7e.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here (vs & A & L & Tick) Floor.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(declaration_domain guestAst _ s0 D). }
destruct nibble_global_sources as(Only & Observe & Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(reached_key_args en s site args (path_code _ _ (proj1 M) _ _ Root) At Here)as ->.
assert(Small:64<=scratchStart) by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D) as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start M (declaration_base _ _ _ D) Init site s All) as(buf & Buf & End).
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ All),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qz6c0.

Module Qz6c1.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ad Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Definition nested_prepare f:=checked_preparation_members f &&negb(bool_decide(f=strlit "depth0_prepare")).
Example nested_reservoir_exclusion:forallb(excluded_entry reservoir_store nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition after_message_read:=match depth_prepare with Seq _ (Dec _ _ _ b)=>b|_=>Skip end.
Definition depth_message_decl:=Dec(strlit "msg") One (frame_slot 112) after_message_read.
Example depth_message_origin:depth_prepare=Seq Skip depth_message_decl.
Proof. reflexivity. Qed.
Example reservoir_message_scope:scoped_slot (strlit "msg") reservoir_store nested_prepare after_message_read=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque after_message_read.
Lemma reservoir_message_read {F}(en s:state 64 F) ev msg:code en=guest_table ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
reached depth_prepare en save_reservoir s ->has_word s(strlit "msg")msg.
Proof.
intros C E D Cell At;rewrite depth_message_origin in At.
destruct(reach_first _ _ _ _ At) as[(Bad & _)|(a & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Rest) as[(Bad & _)|(other & mid & Edge' & _)];[discriminate Bad|inversion Edge'].
- match goal with R:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
destruct(reach_first _ _ _ _ Rest) as[(Bad & _)|(b & v & Step & Tail)];[discriminate Bad|].
unfold depth_message_decl in Step;inversion Step;subst.
pose proof(frame_slot_read en ev 112 msg E D Cell) as Read.
match goal with R:eval en _=Some _ |- _=>rewrite Read in R;injection R as <- end.
unfold has_word;rewrite(scoped_slot_sound (strlit "msg") reservoir_store nested_prepare nested_reservoir_exclusion
after_message_read reservoir_message_scope (set_var(strlit "msg")(ValWord msg)en) s save_reservoir C Tail eq_refl).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem published_message_misses_reservoir_tag {F}(en:state 64 F) ev rec msg:
mapped en ->singleton_root en ev rec ->handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->
(rec+n2w 16)%w<>(msg+n2w 48)%w ->reservoir_tag_separate en ev rec.
Proof.
intros M Root (_ & Cells) V Away s local At _ L.
assert(D:memaddrs en(ev+n2w 112)%w) by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(reservoir_message_read en s ev msg (proj1 M)(proj1 Root) D V At) as Local.
unfold has_word in L,Local;rewrite Local in L;injection L as <-;exact Away.
Qed.
End Qz6c1.

Module Qz6c2.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c1 Qz2f4.
Definition dispatch_mark (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "prepare_dispatch")|_=>false end.
Example inside_depth_excludes_dispatch:forallb(excluded_entry dispatch_mark nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Paths.
Context {F:Type}(en:state 64 F)(addr:word 64).
Definition dispatch_prefix_frame p:=forall s t, reached depth_prepare en p s ->
evaluate(p,s)=(None,t) ->memory t addr=memory s addr.
Fixpoint dispatch_path(p:prog 64):Prop:=
if excludes_site dispatch_mark nested_prepare p then True else match p with
|Dec _ _ _ b=>dispatch_path b
|Seq a b=>dispatch_path a /\dispatch_path b /\
(excludes_site dispatch_mark nested_prepare b=false ->dispatch_prefix_frame a)
|Call(Some(None,None)) f _=>nested_prepare f=true
|_=>False end.
Local Opaque guest_table evaluate.
Lemma dispatch_path_sound p:dispatch_path p ->forall s site t,code s=guest_table ->
reached depth_prepare en p s ->reached p s site t ->dispatch_mark site=true ->memory t addr=memory s addr.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn [dispatch_path] in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];
try contradiction;
destruct(reach_first _ _ _ _ R)as[(_ & ->)|(x & u & E & Tail)];try reflexivity;
pose proof(child_code _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L & Right & Fr);inversion E;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with |- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check) as Off end.
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Definition depth_authorizations:=match depth_prepare with Seq _ (Dec _ _ _ (Dec _ _ _ (Seq a _)))=>a|_=>Skip end.
Lemma skip_prefix:dispatch_prefix_frame Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. Qed.
Lemma installed_dispatch_path:dispatch_prefix_frame depth_authorizations ->dispatch_path depth_prepare.
Proof.
intro Auth;change (True /\ (True /\ (True /\ ((nested_prepare (strlit "prepare_dispatch")=true) /\ True /\ (true=false ->dispatch_prefix_frame (Call (Some (None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->dispatch_prefix_frame Skip)) /\ (false=false ->dispatch_prefix_frame depth_authorizations)) /\ (false=false ->dispatch_prefix_frame Skip)).
repeat split;intros;try discriminate;try exact Auth;apply skip_prefix.
Qed.
End Paths.

Theorem original_dispatch_message {F}(en s:state 64 F) ev msg site args:
code en=guest_table ->gas_cell en ev 112=panSem.Word msg ->
dispatch_prefix_frame en (ev+n2w 112)%w depth_authorizations ->
reached depth_prepare en site s ->calls_here site(strlit "prepare_dispatch")args ->
gas_cell s ev 112=panSem.Word msg.
Proof.
intros C Init Auth At Here;assert(Mark:dispatch_mark site=true).
{ destruct site;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];reflexivity. }
unfold gas_cell;rewrite(dispatch_path_sound en _ depth_prepare (installed_dispatch_path en _ Auth)
en site s C (reached_root _ _) At Mark);exact Init.
Qed.
End Qz6c2.

Module Qz6c3.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c1.
Definition authorization_call f:=bool_decide(f=strlit "set_delegation")||bool_decide(f=strlit "frame_state_gas_used").
Example authorization_plan:invariant_check direct_prepare authorization_call depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_keeps_active:keeps_key(strlit "ev")leaves_active depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_message_cell {F}(en:state 64 F) ev msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n ev ->
(forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz7e.entry_call s(strlit "set_delegation")args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w) ->
dispatch_prefix_frame en (ev+n2w 112)%w depth_authorizations.
Proof.
intros M Ev Cells Value Ext Floor Delegate initial final At Run.
set(addr:=(ev+n2w 112)%w). set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en (ev+n2w 112)%w) by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:preserves_phrase depth_prepare en P depth_authorizations).
{ refine(invariant_check_sound depth_prepare en P Same direct_prepare authorization_call _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold direct_prepare in Q;apply orb_true_iff in Q as[Pure|Q].
+ exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) p Pure s t r (path_code _ _ (proj1 M) _ _ Visit) E) Prior).
+ pose proof(path_mapped _ _ _ _ M Visit) as Ms.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) depth_keeps_active Visit)) as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)) by exact(eq_trans Global Ev).
destruct(prepare_store_exact p Q) as[Eq|[Eq|Eq]];subst p;pose proof(normal_store_flow _ _ _ _ _ E Flow) as ->;unfold P in *.
* rewrite(store_above _ _ _ _ _ (w2n ev+200) Ms (gas_address_eval s _ ev 200 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|unfold addr;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia].
* rewrite(store_above _ _ _ _ _ (w2n ev+192) Ms (gas_address_eval s _ ev 192 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|unfold addr;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia].
* pose proof(reservoir_message_read en s ev msg (proj1 M) Ev Dom Value Visit)as Local.
destruct(gas_cell s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w) by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg (n2w 48) Local) (frame_slot_read s ev 72 w Active D W) E)as(_ & _ & Keep).
rewrite Keep;[exact Prior|intro Eq;apply(f_equal w2n) in Eq;unfold addr in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);unfold scratchStart in Ext;change(dimword 64) with 18446744073709551616 in *;lia);lia].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold authorization_call in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;
pose proof(path_code _ _ (proj1 M) _ _ Visit) as C;pose proof Enter as(vs & _ & L & _).
+ assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(function_body guestFn_set_delegation,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
set(st:=set_locals ls(dec_clock s)) in *;unfold P in *;rewrite(run_memory_cell _ st addr C (Delegate _ _ _ _ _ _ Visit Here Enter) (_,st) (reached_root _ _) ltac:(vm_compute;reflexivity) r t E);exact Prior.
+ assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) (function_body guestFn_frame_state_gas_used) eq_refl (set_locals ls(dec_clock s)) t r C E) Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
End Qz6c3.

Module Qz6c4.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Definition deleg_body:=function_body guestFn_set_delegation.
Definition code_key:=strlit "code".
Definition code_addr (i:N):exp 64:=if i=?0 then Var Local code_key else increment code_key(n2w i).
Definition prefix_byte i n:prog 64:=StoreByte(code_addr i)(Const(n2w n)).
Definition copy_args:list(exp 64):=[code_addr 3;panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)].
Definition code_copy:prog 64:=Call(Some(None,None))(strlit "memcpy")copy_args.
Definition publish_code:prog 64:=Call(Some(None,None))(strlit "set_code")[Var Local(strlit "authority");Var Local code_key;Const(n2w 23)].
Definition copy_tail:=Seq code_copy publish_code.
Definition third_tail:=Seq(prefix_byte 2 0)copy_tail.
Definition second_tail:=Seq(prefix_byte 1 1)third_tail.
Definition first_tail:=Seq(prefix_byte 0 239)second_tail.
Definition code_alloc:=DecCall code_key One(strlit "alloc")[Const(n2w 24)]first_tail.
Definition alloc_code_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=code_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition code_addr_mark i(e:exp 64):=match e with
|Var Local k=>bool_decide(k=code_key)&&(i=?0)
|Op Add [Var Local k;Const w]=>bool_decide(k=code_key)&&bool_decide(w=n2w i)
|_=>false end.
Definition byte_mark i n(p:prog 64):=match p with StoreByte e(Const v)=>code_addr_mark i e&&bool_decide(v=n2w n)|_=>false end.
Definition copy_mark(p:prog 64):=match p with Call _ f [e;_;Const n]=>bool_decide(f=strlit "memcpy")&&code_addr_mark 3 e&&bool_decide(n=n2w 20)|_=>false end.
Definition seq_mark(m:prog 64->bool)(p:prog 64):=match p with Seq a _=>m a|_=>false end.
Example allocation_sources:
forallb(excluded_entry alloc_code_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry alloc_code_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example header_parents:
sole_parent(seq_mark(byte_mark 0 239))code_alloc /\sole_parent(seq_mark(byte_mark 1 1))first_tail /\
sole_parent(seq_mark(byte_mark 2 0))second_tail /\sole_parent(seq_mark copy_mark)third_tail /\
sole_parent(byte_mark 0 239)first_tail /\sole_parent(byte_mark 1 1)second_tail /\
sole_parent(byte_mark 2 0)third_tail /\sole_parent copy_mark copy_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition code_buffer {F}(s:state 64 F):=exists dst,has_word s code_key dst /\w2n dst+24<=scratchStart.
Lemma allocated_code_range {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start first_tail s ->code_buffer s.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 header_parents) C At eq_refl) as(en & Alloc & Step).
pose proof(source_selected_heap alloc_code_mark (proj1 allocation_sources)(proj2 allocation_sources)
eq_refl eq_refl eq_refl start en code_alloc M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold code_alloc in Step;inversion Step;subst;
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 24) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64)) with 24 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.

Import Qz31.
Section Header.
Context {F:Type}(start:state 64 F).
Definition reached_buffer p:=forall s,reached Qz1d.entry_call start p s ->code_buffer s.
Context(C:code start=guest_table).
Lemma right_buffer m a b:sole_parent m (Seq a b) ->m b=true ->a<>b ->
nested_stride code_key a=Some 0 ->reached_buffer(Seq a b) ->reached_buffer b.
Proof.
intros Parents Mark Ne Fr Buf s At;destruct(recover_sole_parent _ _ _ _ _ Parents C At Mark)as(en & Visit & Edge).
destruct(Buf en Visit)as(dst & D & End);inversion Edge;subst;try congruence.
exists dst;split;[|exact End].
match goal with H:evaluate(_,_)=(None,_) |- _=>pose proof(nested_stride_sound _ _ _ Fr en _ D) as Keep;rewrite H,(proj1 WORD_ADD_0) in Keep;exact Keep end.
Qed.
Lemma left_buffer m a b:sole_parent m (Seq a b) ->m a=true ->a<>b ->
reached_buffer(Seq a b) ->reached_buffer a.
Proof.
intros Parents Mark Ne Buf s At;destruct(recover_sole_parent _ _ _ _ _ Parents C At Mark)as(en & Visit & Edge).
inversion Edge;subst;[exact(Buf _ Visit)|congruence].
Qed.
Lemma reached_header_buffers:mapped start ->base_addr start=n2w sourceBase ->
reached_buffer(prefix_byte 0 239) /\reached_buffer(prefix_byte 1 1) /\reached_buffer(prefix_byte 2 0) /\reached_buffer code_copy.
Proof.
intros M Base;destruct header_parents as(P0 & P1 & P2 & P3 & A & B & D & E).
assert(First:reached_buffer first_tail) by(intros s R;exact(allocated_code_range start s M Base R)).
assert(Second:reached_buffer second_tail) by(exact(right_buffer _ _ _ P1 eq_refl ltac:(discriminate) eq_refl First)).
assert(Third:reached_buffer third_tail) by(exact(right_buffer _ _ _ P2 eq_refl ltac:(discriminate) eq_refl Second)).
assert(Copy:reached_buffer copy_tail) by(exact(right_buffer _ _ _ P3 eq_refl ltac:(discriminate) eq_refl Third)).
repeat split;first[exact(left_buffer _ _ _ A eq_refl ltac:(discriminate) First)|
exact(left_buffer _ _ _ B eq_refl ltac:(discriminate) Second)|
exact(left_buffer _ _ _ D eq_refl ltac:(discriminate) Third)|
exact(left_buffer _ _ _ E eq_refl ltac:(discriminate) Copy)].
Qed.
End Header.
End Qz6c4.

Module Qz6c5.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz6c4.
Definition header_byte a v:=byte_mark 0 239(StoreByte a v)||byte_mark 1 1(StoreByte a v)||byte_mark 2 0(StoreByte a v).
Lemma marked_left_source {F} mark a b(start s:state 64 F) p:
sole_parent mark (Seq a b) -> mark b=false ->code start=guest_table ->
reached Qz1d.entry_call start p s ->mark p=true ->p=a.
Proof.
intros Parent Off C At On;destruct(recover_sole_parent _ _ _ _ _ Parent C At On)as(en & Visit & Edge).
inversion Edge;subst;congruence.
Qed.
Lemma reached_header_address {F}(start s:state 64 F) a e dst addr: mapped start ->
base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->
reached Qz1d.entry_call start(StoreByte a e)s ->header_byte a e=true ->
eval s a=Some(ValWord dst) ->addr<>byte_align dst.
Proof.
intros M Base Floor At Mark Dest.
destruct(reached_header_buffers start (proj1 M) M Base)as(First & Second & Third & Copy).
destruct header_parents as(_ & _ & _ & _ & A & B & D & _).
unfold header_byte in Mark;repeat rewrite Bool.orb_true_iff in Mark;destruct Mark as[[H|H]|H].
all:first[pose proof(marked_left_source _ _ _ _ _ _ A eq_refl (proj1 M) At H) as Eq|
pose proof(marked_left_source _ _ _ _ _ _ B eq_refl (proj1 M) At H) as Eq|
pose proof(marked_left_source _ _ _ _ _ _ D eq_refl (proj1 M) At H) as Eq].
all:rewrite Eq in At;injection Eq as -> ->;
first[destruct(First s At)as[buf [Ptr Bound]]|destruct(Second s At)as[buf [Ptr Bound]]|destruct(Third s At)as[buf [Ptr Bound]]].
- change(FLOOKUP(locals s)code_key=Some(ValWord dst)) in Dest;unfold has_word in Ptr;rewrite Ptr in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n buf/8*8)in Eq;lia.
- change(eval s(increment code_key(n2w 1))=Some(ValWord dst))in Dest;
rewrite(increment_eval s _ buf _ Ptr) in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 1)%w/8*8)in Eq;
rewrite frame_slot_offset in Eq by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
- change(eval s(increment code_key(n2w 2))=Some(ValWord dst))in Dest;
rewrite(increment_eval s _ buf _ Ptr) in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 2)%w/8*8)in Eq;
rewrite frame_slot_offset in Eq by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma reached_code_copy {F}(start s:state 64 F) site args b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->
reached Qz1d.entry_call start site s ->copy_mark site=true ->calls_here site(strlit "memcpy")args ->
Qz7e.entry_call s(strlit "memcpy")args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Floor At Mark Here(vs & Args & L & Tick).
destruct header_parents as(_ & _ & _ & _ & _ & _ & _ & Parent).
pose proof(marked_left_source _ _ _ _ _ _ Parent eq_refl (proj1 M) At Mark) as ->.
destruct Here as(_ & <-);destruct(reached_header_buffers start (proj1 M) M Base)as(_ & _ & _ & Copy).
destruct(Copy s At)as(buf & Ptr & Bound).
change(extra.OPT_MMAP(eval s)[increment code_key(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval s _ buf _ Ptr) in Args;destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(memcpy_reached_writes _ (buf+n2w 3)%w 20 addr);try reflexivity;
rewrite frame_slot_offset by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
End Qz6c5.

Module Qz6c6.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c4 Qz6c5.
Lemma separated_fee_writes {F}(s:state 64 F) f args b ls rt ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall i,List.In i [64;72;184;192] -> addr<>(ev+n2w i)%w) ->fee_entry f=true ->
Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Away Fee Enter;assert(Member:fee_member f=true) by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(excluded_body foreign_fee_store fee_member fee_store_table s f args b ls rt C Enter Member) as Region.
assert(NoChange:keeps_key(strlit "ev")leaves_active b=true).
{ apply(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ C Enter).
unfold fee_entry in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s)) in *;split.
- intros a e q dst v At D V;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Check.
change(negb(fee_store_ok a e)=false) in Check;apply Bool.negb_false_iff in Check.
destruct(actual_fee_store a e Check) as(i & I & -> & Sc);destruct(scalar_rhs_value _ _ _ Sc V) as(w & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C NoChange At)) as G.
rewrite(gas_address_eval q _ ev i (eq_trans G Ev)) in D;injection D as <-;split;[|exact Logic.I].
exact(Away i I).
- intros a e q dst At;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Bad;discriminate Bad.
Qed.

Definition delegation_data f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_new";"htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Definition delegation_cut f:= fee_entry f||bool_decide(f=strlit "acct_new")||bool_decide(f=strlit "sk_make")||delegation_data f.
Definition delegation_calls p f:=if bool_decide(f=strlit "memcpy") then copy_mark p else bounded_writers delegation_cut 12 f.
Example delegation_cut_checked:site_writer_check(fun _ _=>false)header_byte delegation_calls deleg_body=true.
Proof. vm_compute;reflexivity. Qed.
Example delegation_keeps_active:keeps_key(strlit "ev")leaves_active deleg_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_data_footprint input ctxt s0 k en ev addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n addr ->(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall site s f args b ls rt,reached deleg_body en site s ->calls_here site f args ->
delegation_data f=true ->Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr) ->
table_writes_separate deleg_body en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
apply(site_writer_footprint(fun _ _=>false)header_byte delegation_calls deleg_body en addr delegation_cut_checked).
- intros site s f args b ls rt At Here Good Enter;unfold delegation_calls in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+ apply bool_decide_spec in Eq;subst f;exact(reached_code_copy start s site args b ls rt addr M Base Floor (reached_trans _ _ _ _ _ _ Root At) Good Here Enter).
+ refine(bounded_writers_sound delegation_cut deleg_body en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Entry.
pose proof(reached_trans _ _ _ _ _ _ Root Visit) as All.
unfold delegation_cut in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
* pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C delegation_keeps_active Visit))as G.
exact(separated_fee_writes u g xs q loc sh ev addr (path_code _ _ C _ _ Visit) (eq_trans G Ev) Away Fee Entry).
* apply bool_decide_spec in Acct;subst g.
assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u p xs q loc sh addr M Base G All Call Entry Floor).
* apply bool_decide_spec in Sk;subst g.
destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) p u All)as(buf & Buf & End).
destruct Entry as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
* exact(Data _ _ _ _ _ _ _ Visit Call Other Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(reached_header_address start st a e dst addr M Base Floor
(reached_trans _ _ _ _ _ _ Root Visit) Mark Dest).
Qed.
End Qz6c6.

Module Qz6c7.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b9 Qz5e4 Qz2f0 Qz1a2 Qz4ab Qz1a3 Qz4c8.
Import list.
Import extra.
Import Qz4bf Qz4c5 Qz4c0 Qz4c4 Qz4c7.
Definition table_fields:=match function_body guestFn_htab_new with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition header_key:=strlit "t".
Definition table_header_mark(p:prog 64):=match p with Store (Op Add [Var Local k;Const off]) _=>bool_decide(k=header_key)&&(w2n off<=?80)|_=>false end.
Definition table_field_env:lexical_env:=(FEMPTY |+ (strlit "key_len",One)) |+ (strlit "cap",One).
Example table_field_checks:
forallb(excluded_entry table_header_mark dispatch_reader)(functions guestAst)=true /\
scoped_slot header_key table_header_mark dispatch_reader table_fields=true /\
scalar_store_scope table_header_mark dispatch_reader table_field_env table_fields=true /\
direct_writer_check(fun a e=>table_header_mark(Store a e))(fun _ _=>false)dispatch_reader table_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_offset a e:table_header_mark(Store a e)=true ->exists i,w2n i<=80 /\a=increment header_key i.
Proof. intro Q;unfold table_header_mark in Q;solve_mark_match Q;apply andb_true_iff in Q as(K & B);apply bool_decide_spec in K;subst;apply N.leb_le in B;eauto. Qed.
Lemma table_field_writes {F}(s:state 64 F)t addr:
code s=guest_table ->has_word s header_key t ->lexical_state table_field_env s ->w2n t+88<=w2n addr ->
table_writes_separate table_fields s addr.
Proof.
intros C Ptr Lex End;destruct table_field_checks as(Closed & Scope & Shapes & Direct).
apply(direct_writer_footprint _ _ _ _ _ _ Direct).
- intros p u f xs b ls rt At Here Read Enter.
pose proof(path_code _ _ C _ _ At) as Cu.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed u f xs b ls rt Cu Enter Read) as Z.
split;intros a e st dst;[intros v Visit|intro Visit];pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock u)) _ st Cu Z Visit) as Bad;discriminate Bad.
- intros a e u dst v At Mark D V.
destruct(scoped_stores_scalar _ _ Closed _ _ Shapes s u a e C Lex At Mark v V)as(w & ->).
pose proof(scoped_slot_sound header_key _ _ Closed table_fields Scope s u _ C At Mark)as Same.
destruct(field_offset _ _ Mark)as(i & B & ->);rewrite(increment_eval u _ t _ (eq_trans Same Ptr))in D;injection D as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite <-(n2w_w2n i),frame_slot_offset in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a e st dst At Bad;discriminate Bad.
Qed.
Definition table_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=header_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 88)|_=>false end.
Example table_alloc_sources:forallb(excluded_entry table_alloc_mark writer_family)(functions guestAst)=true /\forallb(excluded_entry table_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition table_params:=[(strlit "key_len",One);(strlit "cap",One)].
Example table_decl:FLOOKUP guest_table(strlit "htab_new")=Some(table_params,(function_body guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_inputs {F}(s:state 64 F)args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->exists (l c:panSem.v 64), FLOOKUP ls(strlit "key_len")=Some l /\ FLOOKUP ls(strlit "cap")=Some c /\shape_of l=One /\shape_of c=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,table_decl in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv [table_params] in Shapes;repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
do 2 eexists;repeat split;reflexivity || symmetry;assumption.
Qed.
Lemma table_input_shapes {F}(s:state 64 F)args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->lexical_state table_field_env (set_locals ls s).
Proof.
intros C L;destruct(table_inputs s args ls rt p C L) as(l & c & Len & Cap & Sl & Sc).
intros key sh;unfold table_field_env;rewrite !FLOOKUP_UPDATE;
destruct(decide(key=strlit "cap"))as[->|N];[|destruct(decide(key=strlit "key_len"))as[->|N2]];intro E.
- injection E as <-;unfold slot_shape;change(option_map (@shape_of 64) (FLOOKUP ls(strlit "cap"))=Some One);rewrite Cap;cbn;congruence.
- injection E as <-;unfold slot_shape;change(option_map (@shape_of 64) (FLOOKUP ls(strlit "key_len"))=Some One);rewrite Len;cbn;congruence.
- rewrite FLOOKUP_EMPTY in E;repeat match type of E with context[if ?x then _ else _]=>destruct x end;congruence.
Qed.
Local Opaque table_fields function_body guest_table evaluate.
Theorem heap_table_constructor_writes {F}(start s:state 64 F) site args p ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start site s ->calls_here site(strlit "htab_new")args ->
Qz7e.entry_call s(strlit "htab_new")args p ls rt ->scratchStart<=w2n addr ->
table_writes_separate p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At Here Enter Floor;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C table_decl L) as ->.
pose proof(table_input_shapes _ _ _ _ _ C L) as Lex.
set(en:=set_locals ls(dec_clock s));assert(Site:reached Qz1d.entry_call start(function_body guestFn_htab_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(source_selected_heap table_alloc_mark (proj1 table_alloc_sources)(proj2 table_alloc_sources) eq_refl eq_refl eq_refl start en (function_body guestFn_htab_new) M Base eq_refl Site)as(hp & Hp & Lo & Hi & Align).
apply writes_safe_separate;intros q t Path.
assert(Form:function_body guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]table_fields) by reflexivity.
rewrite Form in Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(b & u & Edge & More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(av & AA & LL & _);injection AA as <- end.
all:unfold lookup_code in LL;rewrite C in LL || change(code en) with (code s) in LL;try rewrite C in LL;rewrite alloc_lookup_fields in LL;destruct(_ && _)%bool in LL;[injection LL as <- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed (function_body guestFn_alloc) st q t C ltac:(vm_compute;reflexivity) More) as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(heap_alloc_return st z (n2w 88) v C eq_refl E) as(ptr & Old & Room & End & Ret & _) end.
subst val.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Hi);change(w2n(n2w 88:word 64)) with 88 in Room;change(w2n heap_limit) with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>assert(Fields:table_writes_separate table_fields st addr) end.
{ lazymatch goal with |-table_writes_separate _ ?st _=>apply(table_field_writes st hp addr) end;
[exact(child_code _ en _ _ C Edge)|reflexivity| |lia].
intros key sh Known;assert(Ne:key<>strlit "t") by(intro Eq;subst key;discriminate Known).
unfold slot_shape;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key sh Known). }
destruct Fields as(W & B);destruct q;try exact Logic.I;
[intros dst v;exact(W _ _ _ dst v More)|intro dst;exact(B _ _ _ dst More)].
Qed.
End Qz6c7.

Module Qz6c8.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b6.
Import Qz6bf Qz4c8.
Import SourceSemantics.
Import Qz6c0 Qz6c4 Qz6c1.
Example delegation_key_arguments:forallb(excluded_entry invalid_key_copy nested_prepare)(functions guestAst)=true /\
excludes_site invalid_key_copy nested_prepare deleg_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma delegation_key_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached deleg_body en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy nested_prepare (proj1 delegation_key_arguments)
_ _ _ _ C (proj2 delegation_key_arguments) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qz22.
Local Opaque guestAst.
Theorem delegation_nibble_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start deleg_body en ->
reached deleg_body en site s ->calls_here site(strlit "key_to_nibbles")args ->
Qz7e.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here (vs & A & L & Tick) Floor.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(declaration_domain guestAst _ s0 D). }
destruct nibble_global_sources as(Only & Observe & Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(delegation_key_args en s site args (path_code _ _ (proj1 M) _ _ Root) At Here)as ->.
assert(Small:64<=scratchStart) by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D) as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start M (declaration_base _ _ _ D) Init site s All) as(buf & Buf & End).
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ All),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qz6c8.

Module Qz6c9.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Definition delegation_unproved f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256"]).


Lemma delegation_cases f:delegation_data f=true ->
f=strlit "htab_new" \/f=strlit "key_to_nibbles" \/delegation_unproved f=true.
Proof.
unfold delegation_data;rewrite existsb_exists;intros(g & In & Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Theorem initialized_delegation_words input ctxt s0 k en ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 -> let start:=set_clock k s0 in
reached Qz1d.entry_call start depth_prepare en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->gas_cell en ev 112=panSem.Word msg ->
(forall entry, reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->
Qz7e.entry_call s f args b ls rt -> forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
table_writes_separate b(set_locals ls(dec_clock s))addr) ->
(forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz7e.entry_call s(strlit "set_delegation")args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w /\
(singleton_root s ev rec ->table_writes_separate b(set_locals ls(dec_clock s))(rec+n2w 16)%w)).
Proof.
intros D start Depth Root Gap Cells Floor Ext Value Delegate.
intros site s args b ls rt At Here Enter.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Depth) as C.
pose proof(path_code _ _ C _ _ At) as Cs.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One))) by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L) as ->.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Body:reached depth_prepare en deleg_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as BodyAt.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
assert(W:forall addr, addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->table_writes_separate deleg_body entry addr).
{ intros addr Choice;assert(FloorA:scratchStart<=w2n addr).
{ destruct Choice as[Eq|Eq];rewrite Eq;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
apply(delegation_data_footprint input ctxt s0 k entry ev addr D BodyAt (eq_trans G (proj1 Root)) FloorA).
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Choice as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia.
- intros p u f xs q loc sh Visit Call Class H;pose proof(reached_trans _ _ _ _ _ _ BodyAt Visit)as All.
destruct(delegation_cases f Class)as[Eq|[Eq|Other]];[subst f|subst f|exact(Delegate _ Body _ _ _ _ _ _ _ Visit Call Other H addr Choice)].
+ exact(heap_table_constructor_writes start u p xs q loc sh addr M (declaration_base _ _ _ D) All Call H FloorA).
+ exact(delegation_nibble_writes input ctxt s0 k entry p u xs q loc sh addr D BodyAt Visit Call H FloorA). }
split;[apply W;left;reflexivity|intro _Root;apply W;right;reflexivity].
Qed.
End Qz6c9.

Module Qz6ca.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5e2 Qz6c5 Qz46a.
Definition account_hash_args:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition account_hash:=Call(Some(None,None))(strlit "keccak256")account_hash_args.
Definition hash_site(p:prog 64):=match p with Call(Some(None,None)) f [Var Local a;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256")&&bool_decide(a=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(h=strlit "h")|_=>false end.
Definition hash_tail:=match function_body guestFn_ws_account_leaf with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ b))=>b|_=>Skip end.
Definition hash_seq:=Seq account_hash hash_tail.
Definition hash_bind:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]hash_seq.
Definition hash_seq_mark(p:prog 64):=match p with Seq a _=>hash_site a|_=>false end.
Definition hash_bind_mark(p:prog 64):=match p with DecCall _ _ _ _ b=>hash_seq_mark b|_=>false end.
Example hash_sources:sole_parent hash_site hash_seq /\sole_parent hash_seq_mark hash_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_sources:forallb(excluded_entry hash_bind_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry hash_bind_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition other_dispatch_hash(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256")&&negb(hash_site p)|_=>false end.
Example only_dispatch_hash:forallb(excluded_entry other_dispatch_hash dispatch_member)(functions guestAst)=true /\
excludes_site other_dispatch_hash dispatch_member dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma dispatch_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached dispatch_body en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_dispatch_hash) _ _ _ _ C (proj2 only_dispatch_hash) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Local Opaque hash_tail.
Lemma account_hash_destination {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start account_hash s ->exists dst,has_word s(strlit "h")dst /\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 hash_sources) C At eq_refl)as(mid & Visit & Edge).
change(child_run (Seq account_hash hash_tail) mid account_hash s) in Edge;inversion Edge;subst.
destruct(recover_sole_parent _ _ _ _ _ (proj2 hash_sources) C Visit eq_refl)as(en & Alloc & Step).
pose proof(source_selected_heap hash_bind_mark (proj1 hash_alloc_sources) (proj2 hash_alloc_sources)
eq_refl eq_refl eq_refl start en hash_bind M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold hash_bind in Step;inversion Step;subst;
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 32) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64)) with 32 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.
Example early_hash_exclusion:forallb(excluded_entry hash_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_hash {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site hash_site early_calls a=true ->hash_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_account_hash_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
hash_site p=true ->reached Qz1d.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_hash first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_hash sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_hash sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Import Qz6a3 Qz6a2 Qz3fa Qz3fc Qz39b.
End Qz6ca.

Module Qz6cb.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5e2 Qz6c5 Qz46a.
Import Qz6ca Qz6a3 Qz6a2 Qz3fa Qz3fc Qz39b Qz7 Qz484 Qz481 Qz482 Qz45b.
Import list.
Import extra.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem dispatch_hash_invocation_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start dispatch_body en ->
reached dispatch_body en p s ->calls_here p(strlit "keccak256")args ->Qz7e.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(dispatch_hash_site en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(account_hash_destination start s M Base All)as(out & Out & Fit).
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End Qz6cb.

Module Qz6cc.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6cb Qz5e7.
Section Calls.
Variables (semantic spatial:funname->bool) (write_depth:nat).
Fixpoint call_frame_check(n:nat)(f:funname):bool:=
if semantic f then true else if bounded_writers spatial write_depth f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(call_frame_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64)(C:code start=guest_table).
Variable initial:word_lab 64.
Definition tracked_word(s:state 64 F):=memory s addr=initial.
Hypothesis Semantic:forall site f args,semantic f=true ->calls_here site f args ->
preserves_invocation root start tracked_word site f args.
Hypothesis Spatial:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->spatial f=true ->
Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Local Opaque guest_table guestAst evaluate.
Lemma tracked_word_frame (s t:state 64 F):memory_globals t=memory_globals s ->tracked_word s ->tracked_word t.
Proof. intros Eq;unfold tracked_word;rewrite(f_equal fst Eq:memory t=memory s);auto. Qed.
Theorem checked_call_frame fuel:forall p f args,call_frame_check fuel f=true ->calls_here p f args ->
preserves_invocation root start tracked_word p f args.
Proof.
induction fuel as[|fuel IH];intros p f args Good Here;cbn [call_frame_check] in Good.
all:destruct(semantic f)eqn:Sem.
1,3:exact(Semantic p f args Sem Here).
all:destruct(bounded_writers spatial write_depth f)eqn:W.
2:discriminate Good.
all:intros s b ls rt r t At Prior Enter E Flow;pose proof(path_code _ _ C _ _ At)as Cs.
1,2:pose proof(bounded_writers_sound spatial root start addr C Spatial write_depth p s f args b ls rt At Here W Enter)as Foot;
unfold tracked_word in *;rewrite(run_memory_cell _ (set_locals ls(dec_clock s))addr Cs Foot (_,_) (reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Cs Enter) r t E);exact Prior.
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good].
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Body:preserves_phrase root start tracked_word body).
{ refine(invariant_check_sound root start tracked_word tracked_word_frame pure_statement (call_frame_check fuel) _ IH body Good).
intros q Pure u o z Site In Run _;apply(tracked_word_frame u z);[|exact In].
exact(arithmetic_read_only_sound _ (@no_reads_sound F) q Pure u z o (path_code _ _ C _ _ Site) Run). }
apply(Body _ _ _ Inside Prior E).
destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Calls.
End Qz6cc.

Module Qz6cd.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Definition hash_frame_callee f:=bool_decide(f=strlit "keccak256").
Definition semantic_query f:=hash_frame_callee f ||bool_decide(f=strlit "decode_account_from_leaf").
End Qz6cd.

Module Qz6ce.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Definition semantic_dispatch_leaf(p:prog 64):=
pure_statement p ||dispatch_copy_mark p || match p with Store a e=>dispatch_direct a e|_=>false end.
Definition query_name f:=existsb(fun g=>bool_decide(f=g))account_queries.
Definition semantic_dispatch_callee f:= dispatch_reader f ||fee_entry f ||bool_decide(f=strlit "compute_jumpdests") ||query_name f.
Example semantic_dispatch_check:invariant_check semantic_dispatch_leaf semantic_dispatch_callee dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma below_dispatch_offsets ev addr:
handler_frame_cells ev ->w2n addr<w2n ev ->
forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w.
Proof.
intros Cells Below i Small _ Eq;apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia.
Qed.
Lemma direct_separated_dispatch_cell {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(dispatch_message_store_separate en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Away;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.


Theorem separated_dispatch_from_account_frames input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
(forall p args,calls_here p(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p f args) ->
evaluate(dispatch_body,en)=(r,t) ->finish_or_error r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@tracked_word F addr(memory en addr))end.
assert(Keep:preserves_phrase dispatch_body en P dispatch_body).
{ refine(invariant_check_sound _ _ P (tracked_word_frame addr(memory en addr)) semantic_dispatch_leaf semantic_dispatch_callee _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold semantic_dispatch_leaf in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ C _ _ Visit) E) Val).
+ apply dispatch_copy_exact in Copy;subst p.
refine(preserves_plain_call dispatch_body en P (tracked_word_frame addr(memory en addr)) None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(dispatch_copy_separates_scratch start u b ls rt addr M
(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root At) Enter Floor)as Foot.
pose proof(path_code _ _ C _ _ At)as Cu;unfold P,tracked_word in *;
rewrite(run_memory_cell b (set_locals ls(dec_clock u))addr Cu Foot (_,_) (reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Cu Enter) rr v Body);exact Prior.
+ destruct p;try discriminate Direct;unfold P,tracked_word in *;
rewrite(direct_separated_dispatch_cell en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor Away Visit Direct E);exact Val.
- intros p f args H Here;unfold semantic_dispatch_callee in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:table_writes_separate b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock s)) _ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply Away;lia. }
pose proof(separated_fee_writes s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+ unfold query_name in Query;apply existsb_exists in Query as(g & In & Eq);apply bool_decide_spec in Eq;subst g;
exact(Data p f args In Here). }
apply(Keep _ r _ (reached_root _ _) eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
Theorem dispatch_from_account_frames input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->w2n addr<w2n ev ->
(forall p args,calls_here p(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p f args) ->
evaluate(dispatch_body,en)=(r,t) ->finish_or_error r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Below Bitmap Data Run Flow.
exact(separated_dispatch_from_account_frames input ctxt s0 k en ev msg addr r t
D Root Ev Cells Value Ext Floor(below_dispatch_offsets ev addr Cells Below)Bitmap Data Run Flow).
Qed.
End Qz6ce.

Module Qz6cf.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz2ac Qz63 Qz484 Qz482 Qz481.


Example bitmap_no_error:evm_safe_callee 6(strlit "compute_jumpdests")=true.
Proof. vm_compute;reflexivity. Qed.
End Qz6cf.

Module Qz6d0.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ad Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qz4bd Qz4bc.
Definition depth_tag_actions {F}(en:state 64 F) ev rec:=forall p f args,
depth_helper f=true ->calls_here p f args ->
preserves_invocation depth_prepare en (fun s=>root_credit s ev rec word_root_cap)p f args.


Theorem depth_actions_keep_tag {F}(en t:state 64 F) ev rec rv:mapped en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->reservoir_tag_separate en ev rec ->depth_tag_actions en ev rec ->
evaluate(depth_prepare,en)=(Some(panSem.Return rv),t) ->singleton_root t ev rec.
Proof.
intros M Root Gap Cells Reservoir Calls Run.
set(P:=fun s:state 64 F=>root_credit s ev rec word_root_cap).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P (fun s t Eq=>root_credit_frame s t ev rec word_root_cap Eq)
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p H;unfold direct_prepare in H;apply orb_true_iff in H as[Pure|H];[exact(pure_funding_phrase _ _ _ _ _ _ (proj1 M) Pure)|].
apply prepare_store_exact in H;intros s r z At Fund E Flow;apply single_root_credit;apply single_root_credit in Fund.
pose proof(path_mapped _ _ _ _ M At) as Ms.
destruct H as[H|[H|H]];subst p;pose proof(normal_store_flow _ _ _ _ _ E Flow) as ->.
+ exact(frame_store_keeps_tag 200 _ s z ev rec Ms Fund Gap Cells ltac:(lia) E).
+ exact(frame_store_keeps_tag 192 _ s z ev rec Ms Fund Gap Cells ltac:(lia) E).
+ exact(reservoir_keeps_tag en s z ev rec Ms Fund Cells Reservoir At E).
- intros p f args H Here;apply orb_true_iff in H as[Helper|Reader].
+ exact(Calls p f args Helper Here).
+ apply bool_decide_spec in Reader;subst f;intros s b ls rt r z At Fund (vs & _ & L & _) E Flow.
pose proof(path_code _ _ (proj1 M) _ _ At) as C.
assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn L) as ->.
set(st:=set_locals ls(dec_clock s)) in *.
exact(root_credit_frame st z ev rec word_root_cap
(arithmetic_read_only_sound _ (@no_reads_sound F) (function_body guestFn_frame_state_gas_used) eq_refl st z r C E) (root_credit_frame s st ev rec word_root_cap eq_refl Fund)). }
apply single_root_credit;exact(Plan en _ t (reached_root _ _) (proj1(single_root_credit en ev rec) Root) Run Logic.I).
Qed.
Lemma normal_prepare_actions {F}(u s:state 64 F) ev rec:mapped u ->singleton_root u ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->
(forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
reservoir_tag_separate en ev rec /\ depth_tag_actions en ev rec) ->
evaluate(preparation,u)=(None,s) ->singleton_root s ev rec.
Proof.
intros M Root Gap Cells Sites Run;pose proof(proj1 M) as Cu.
destruct(Qz10.source_work_total statement_steps preparation u) as(j & W).
destruct(normal_preparation_mapped_trace u s j Cu Run W) as[(Eq & _)|(en & z & value & i & Ce & Mu & Call & Work & Mt & Cost & _ & Edge)].
- exact(singleton_root_frame u s ev rec Eq Root).
- destruct(Sites en Edge Mu) as(Reservoir & Calls).
exact(singleton_root_frame z s ev rec Mt (depth_actions_keep_tag en z ev rec value
(path_mapped _ _ _ _ M Edge) (singleton_root_frame u en ev rec Mu Root) Gap Cells Reservoir Calls Call)).
Qed.
End Qz6d0.

Module Qz6d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz63 Qz150 Qz4c Qz49 Qz4a ProtectedGlobal Qz4ac Qz1 Qz7f Qz4d Qz29a Qza8 Qz4d4 Qz1a2 Qz17 Qz3 Qze5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition record_is_cursor {F}(s:state 64 F):=
FLOOKUP(globals s)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "scratch_ptr").
Lemma installed_record_cursor {F}(s t:state 64 F) rec ret:
has_word s(strlit "rec")rec ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord rec) ->
evaluate(install_continuation,s)=(Some(panSem.Return ret),t) ->record_is_cursor t.
Proof.
intros R G E;unfold install_continuation,frame_open_tail in E.
unfold has_word in R.
do 4 (let u:=fresh "u" in destruct(return_after_store _ _ _ _ _ _ E) as(u & Store & Tail);
destruct(store_keeps_bindings _ _ _ _ Store) as(L & Gl);
rewrite <-L in R;rewrite <-Gl in G;clear E Store L Gl;rename Tail into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval _ _)as[v|]in E;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>apply(set_frame_global _ _ _ st _ _ _ R)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate].
destruct(_<=?_)in E;[|discriminate];injection E as _ <-.
unfold record_is_cursor;cbn[globals empty_locals set_locals set_var set_kvar set_global set_globals];rewrite !FLOOKUP_UPDATE;cbn;congruence.
Qed.
Definition ordered_record_globals (gs:fmap mlstring(panSem.v 64)):=
exists rec,FLOOKUP gs(strlit "cur_cont")=Some(ValWord rec) /\scratch_order (w2n rec) gs.
Theorem frame_open_record_order {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->record_is_cursor t /\ ordered_record_globals(globals t).
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & z & P & B & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ B)as(vs & pc & ls & sh & val & u & last & _ & _ & New & Tail & ->).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) C).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & b & loc & shape & rv & a & final & Args & L & Alloc & Body & ->).
injection Args as <-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,scratch_lookup_sized in L;
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
assert(Ca:code a=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(scratch_sized_return (n2w 104) alloc_entry _ _ Cu eq_refl Alloc)as(old & fp & _ & Fp & Below & _ & -> & _ & Gl).
set(rec:=scratch_base(n2w 104)old)in *.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:has_word entry(strlit "rec")rec)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ entry final _ Body)as(vv & pp & ll & ss & value & cleared & _ & Lookup & Zero & Finish).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (Ca:code entry=guest_table) memzero_lookup_region Lookup)as ->.
pose proof(memzero_keeps_globals (set_locals ll(dec_clock entry)) cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:record_is_cursor final)by exact(installed_record_cursor mid final rec ret R Ps Finish).
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero) Ca).
assert(Kept:forall k,k=strlit "scratch_ptr" \/ k=strlit "frame_mem_ptr" ->
FLOOKUP(globals final)k=FLOOKUP(globals mid)k).
{ intros k [->| ->];refine(globals_check_sound _ _ (routine_keeps_global_sound _ 0) install_continuation _ mid final _ Cm Finish);vm_compute;reflexivity. }
split;[exact Cursor|];exists rec;split;[rewrite Cursor,(Kept _ (or_introl eq_refl));exact Ps|].
change(scratch_order(w2n rec)(globals final));exists fp,rec;rewrite(Kept _ (or_intror eq_refl)),(Kept _ (or_introl eq_refl));split.
- change(FLOOKUP(globals cleared)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite G;change(FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gl,FLOOKUP_UPDATE;exact Fp.
- split;[exact Ps|lia].
Qed.
End Qz6d1.

Module Qz6d2.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz7e Qz46c Qz38f Qz2c9 Qz2a3 Qz349 Qz5f2 Qz46b Qz320.

Definition child_release_mark p:=
match preceding_pair p with Some child_pair=>true|_=>false end.
Definition child_revert_branch:=match prep_handler with
|Seq (If _ yes _) _=>yes
|_=>Skip
end.
Definition child_revert_if:=match prep_handler with Seq test _=>test|_=>Skip end.
Definition child_branch_mark:=immediate_mark child_release_mark.
Definition child_if_mark:=immediate_mark child_branch_mark.
Definition child_handler_mark:=immediate_mark child_if_mark.
Definition child_catch_mark:=immediate_mark child_handler_mark.
Definition child_error_mark:=immediate_mark child_catch_mark.
Definition child_reservoir_mark:=immediate_mark child_error_mark.
Definition child_arm_mark:=immediate_mark child_reservoir_mark.
Definition child_preparation_mark:=immediate_mark child_arm_mark.

Example checked_child_restore_parents:
sole_parent child_release_mark child_revert_branch /\
sole_parent child_branch_mark child_revert_if /\
sole_parent child_if_mark prep_handler /\
sole_parent child_handler_mark catch_prepare /\
sole_parent child_catch_mark error_binding /\
sole_parent child_error_mark reservoir_binding /\
sole_parent child_reservoir_mark snapshot_arm /\
sole_parent child_arm_mark preparation /\
sole_parent child_preparation_mark after_open_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz6d2.

Module Qz6d3.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz514 Qz1b Qza1.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Lemma assigned_call_clock {F} key f args (s t:state 64 F):
evaluate(Call(Some(Some(Local,key),None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem creation_frame_exit {F} (s t:state 64 F) out frame:
code s=guest_table ->has_word s(strlit "out")out ->evaluate(create_branch,s)=(None,t) ->
has_word t(strlit "frame")frame ->
exists entry mid,reached create_branch s (function_body guestFn_process_create_message) entry /\
evaluate(function_body guestFn_process_create_message,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word t(strlit "out")out /\memory t=memory mid.
Proof.
intros C O E Fm;rewrite creation_shape in E;pose proof E as Orig.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & rt & v & z & u & Args & Look & Body & Tail & ->).
set(after:=set_var (strlit "dep") v(set_locals(locals s)z)) in *.
assert(Entry:Qz7e.entry_call s(strlit "account_deployable")deploy_arguments b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|intro Z;rewrite evaluate_eqn in Orig;cbn [evaluate_body] in Orig;rewrite Args,Look,Z in Orig;discriminate]]. }
assert(Shapes:shape_of v=One /\shape_of v=rt).
{ rewrite evaluate_eqn in Orig;cbn [evaluate_body] in Orig;rewrite Args,Look in Orig;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Body in Orig;destruct(_ && _)%bool eqn:V;[|discriminate];apply Bool.andb_true_iff in V as (A & B);apply bool_decide_spec in A,B;auto. }
destruct(seq_done _ _ _ _ Tail) as (a & Cond & Call).
assert(Eq:a=after).
{ rewrite evaluate_eqn in Cond;cbn [evaluate_body] in Cond;destruct(eval after collision_guard) as [[[w]| |]|];try discriminate Cond.
destruct(negb(bool_decide(w=n2w 0)));[exfalso;exact(ends_path_sound collision_stores eq_refl _ _ Cond)|].
rewrite evaluate_eqn in Cond;injection Cond;auto. }
subst a;destruct(assignment_call _ _ _ _ _ Call) as (vals & p & binds & sh & ret & m & A & L & Run & ->).
assert(Ca:code after=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C)).
assert(D:FLOOKUP guest_table(strlit "process_create_message")=Some([(strlit "msg",One)],(function_body guestFn_process_create_message,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ca D L) as ->.
unfold has_word,leave_local in Fm;cbn [set_locals locals] in Fm;rewrite FLOOKUP_pan_res_var_thm in Fm;cbn [set_var set_locals locals] in Fm;rewrite FLOOKUP_UPDATE in Fm;injection Fm as ->.
exists(set_locals binds(dec_clock after)),m;split.
- rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Body|exact(proj1 Shapes)|exact(proj2 Shapes)]]|apply seq_right_run;exact Cond]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(assigned_call_clock _ _ _ _ _ Call).
- split;[exact Run|split;[|reflexivity]]. apply leave_word;[discriminate|].
unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
Qed.
End Qz6d3.

Module Qz6d4.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Theorem ordinary_route_marks {F} (s t:state 64 F) rv :
code s=guest_table ->eval s route_guard=Some(ValWord(n2w 0)) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->
exists entry mid out frame,has_word s(strlit "out")out /\reached route_site s process_body entry /\
evaluate(process_body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,gas_cell mid frame 208=panSem.Word scratch ->
gas_cell mid frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->output_marks t out scratch rv.
Proof.
intros C Guard E;rewrite(proj2 wrapper_route) in E.
set(sel:=If route_guard create_branch process_call).
assert(Route:evaluate(sel,s)=evaluate(process_call,s)) by (unfold sel;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(process_call,s)) as [[r|] u] eqn:Call.
{ injection E as -> ->;exfalso;exact(Qz131.falls_through_sound process_call eq_refl _ _ _ Call). }
destruct(assignment_call _ _ _ _ _ Call) as (vs & p & ls & rt & ret & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look) as ->.
assert(Clock:clock s<>0) by (intro Z;unfold process_call in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s)) in *;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid)) in *.
destruct(result_pointers post t rv E) as (out & frame & Out & Frame).
assert(Ret:ret=ValWord frame) by (unfold post,has_word in Frame;cbn [set_var set_locals locals] in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached route_site s process_body entry).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ process_body ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
intros scratch saved S A Sep Align Safe.
exact(completed_message_marks post t out frame scratch saved rv (eq_trans(evaluate_code_invariant _ _ _ _ Exec) C) Out Frame S A Sep Align Safe E).
Qed.
End Qz6d4.

Module Qz6d5.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz6d4 Qz5d5 Qz1d Qz4b Qz46.
Import SourceSemantics.
Import HostMemory.
Lemma separate_message_fields (out frame:word 64) :
w2n out+96<=w2n heap_limit ->w2n heap_limit<=w2n frame ->w2n frame+280<=dimword 64 ->
forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w.
Proof.
intros Out Low End i j I J E;pose proof(w2n_lt heap_limit);apply(f_equal w2n) in E.
cbn [List.In] in I;rewrite !frame_slot_offset in E by lia;lia.
Qed.
End Qz6d5.

Module Qz6d6.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz514 Qz1b Qza1.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import Qz6d3 Qz6d5 Qz6d4 Qz4b.
Definition completed_frame_path {F} (s t:state 64 F) out ret body:=
exists entry mid frame,reached route_site s body entry /\evaluate(body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,w2n heap_limit<=w2n frame ->w2n frame+280<=dimword 64 ->
gas_cell mid frame 208=panSem.Word scratch ->gas_cell mid frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->output_marks t out scratch ret.
End Qz6d6.

Module Qz6d7.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz4b9 Qz196 Qze5.
Import Qz4d0 Qz6d6.
Definition frame_open_body:=function_body guestFn_frame_open.
Example process_open_site:prefix_target(child_binding(strlit "frame_open"))[] process_body=
Some(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]process_child_tail).
Proof. reflexivity. Qed.
Example open_decl:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(frame_open_body,One)).
Proof. vm_compute;reflexivity. Qed.
Example process_decl:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition child_suffix {F} root (start s t:state 64 F) tail ret:=
exists body_start last,reached root start tail body_start /\memory body_start=memory s /\
evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Definition frame_open_origin {F} root (start mid:state 64 F) frame:=
exists entry opened,reached root start frame_open_body entry /\
evaluate(frame_open_body,entry)=(Some(panSem.Return(ValWord frame)),opened) /\
child_suffix root start opened mid process_child_tail (ValWord frame).
Lemma process_open_origin {F} root (start s t:state 64 F) frame:
code start=guest_table ->reached root start process_body s ->evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->
frame_open_origin root start t frame.
Proof.
intros C Site Run;destruct(message_child_origin root start s t _ _ _ _ _ _ _ (eq_trans(reached_code _ _ _ _ Site) C) Site process_open_site open_decl (proj2 child_return_checks) Run)
as (child & entry & mid & b & z & Ret & Visit & Body & At & M & Q & T);injection Ret as <-.
exists entry,mid;split;[exact Visit|split;[exact Body|exists b,z;auto]].
Qed.
Theorem created_open_origin {F} root (start s t:state 64 F) frame:
code start=guest_table ->reached root start creation_body s ->evaluate(creation_body,s)=(Some(panSem.Return(ValWord frame)),t) ->
exists mid,frame_open_origin root start mid frame /\child_suffix root start mid t creation_child_tail (ValWord frame).
Proof.
intros C Site Run;destruct(message_child_origin root start s t _ _ _ _ _ _ _ (eq_trans(reached_code _ _ _ _ Site) C) Site creation_child_site process_decl creation_returns_child Run)
as (child & entry & mid & b & z & Ret & Visit & Body & At & M & Q & T);injection Ret as <-.
exists mid;split;[exact(process_open_origin root start entry mid frame C Visit Body)|exists b,z;auto].
Qed.
End Qz6d7.

Module Qz6d8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz1d Qz38f Qz6d1 Qz34f Qz46c Qz320 Qz6d2 Qz19d Qz31f Qz46b Qz2f4 Qz2c9 Qz2a3 Qz1a2 Qz6d7.
Definition depth_entry_mark(p:prog 64):=match p with
| Seq Skip (Dec k One _ (Dec l One _ _))=>bool_decide(k=strlit "msg") && bool_decide(l=strlit "te")
| _=>false end.
Definition depth_named(f:funname):=bool_decide(f=strlit "depth0_prepare").
Definition invokes_depth(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>depth_named f|_=>false end.
Example depth_origins:origins_checked depth_entry_mark no_origin depth_named /\
guest_sites invokes_depth Qz1d.entry_call=[catch_prepare].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Lemma snapshot_globals {F}(s t:state 64 F) v:evaluate(snapshot_body,s)=(Some(panSem.Return v),t) ->globals t=globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem reached_depth_record_order {F}(start en:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start depth_prepare en ->record_is_cursor en /\ ordered_record_globals(globals en).
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start en depth_prepare C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:invokes_depth p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(reached_selected _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(recover_sole_parent _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(recover_sole_parent _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(recover_sole_parent _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
destruct(recover_sole_parent _ _ _ _ _ G C P8 eq_refl)as(u9 & P9 & X9).
destruct preparation_origins as(_ & Prep & Cont).
destruct(recover_sole_parent _ _ _ _ _ Prep C P9 eq_refl)as(u10 & P10 & X10).
destruct(recover_sole_parent _ _ _ _ _ Cont C P10 eq_refl)as(u11 & P11 & X11).
assert(G5:globals s=globals u5)by(unfold error_binding in X5;inversion X5;subst;reflexivity).
assert(G6:globals u5=globals u6)by(unfold reservoir_binding in X6;inversion X6;subst;reflexivity).
assert(G7:globals u6=globals u7).
{ pose proof(path_code _ _ C _ _ P7) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
unfold snapshot_arm in X7;inversion X7;subst;
match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(snapshot_globals _ _ _ H)end. }
assert(G8:globals u7=globals u8)by(inversion X8;subst;reflexivity).
assert(G9:globals u8=globals u9)by(inversion X9;subst;reflexivity).
assert(G10:globals u9=globals u10).
{ unfold root_open_cont in X10;inversion X10;subst;match goal with H:evaluate(Skip,_)=(None,_)|-_=>
rewrite evaluate_eqn in H;injection H as <-;reflexivity end. }
change(record_is_cursor s /\ ordered_record_globals(globals s));unfold record_is_cursor;rewrite G5,G6,G7,G8,G9,G10.
pose proof(path_code _ _ C _ _ P11)as Cu.
unfold root_open in X11;inversion X11;subst;
match goal with En:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu open_decl L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>exact(frame_open_record_order st t v Cu H)end.
Qed.
End Qz6d8.

Module Qz6d9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7e Qz31f Qz2f4 Qz4c1 Qz38f Qz444 Qz447.
Open Scope N_scope.
Definition nonlocal_release f (args:list(exp 64)):=
bool_decide(f=strlit "scratch_release") && negb(reads_local_mark args).
Definition depth_unsafe_release(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _ =>nonlocal_release f args ||bool_decide(f=strlit "frame_mem_release" \/ f=strlit "mem_init")
|_=>false end.
Example depth_release_check:
forallb(excluded_entry depth_unsafe_release checked_preparation_members)(functions guestAst)=true /\
excludes_site depth_unsafe_release checked_preparation_members depth_prepare=true /\check_live false depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_release_arg {F}(en s:state 64 F) p args:code en=guest_table ->reached depth_prepare en p s ->
calls_here p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros C At Here;destruct depth_release_check as(Table & Body & _).
pose proof(excluded_reach _ _ Table _ en _ _ C Body At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change((true && negb(reads_local_mark args)) || false=false)in Good;
destruct args as[|x [|y tail]];try discriminate Good;destruct x;try discriminate Good;
match goal with k:varkind|-_=>destruct k end;try discriminate Good;
unfold reads_local_mark in Good;destruct(bool_decide _)eqn:Eq in Good;try discriminate Good;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
End Qz6d9.

Module Qz6da.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz31f Qz19d Qz31a Qz440 Qz43e Qz6d9 Qz4c1 Qz38f Qz2f6 ProtectedGlobal Qz31d Qz4ac Qz1 Qz4a Qz8c Qz2f9 Qz444 Qz447 Qz351 Qz2f4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition frame_reset_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _ =>
bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_alloc" \/ f=strlit "frame_mem_release")|_=>false end.
Example no_frame_reset:forallb(excluded_entry frame_reset_site checked_preparation_members)(functions guestAst)=true /\
excludes_site frame_reset_site checked_preparation_members depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition cursor_keys:=map strlit ["frame_mem_ptr";"scratch_ptr"].
Lemma scratch_order_agrees cap g h:(forall k,List.In k cursor_keys ->FLOOKUP h k=FLOOKUP g k) ->
scratch_order cap g ->scratch_order cap h.
Proof. intros Eq (fp & sp & Fp & Sp & O);exists fp,sp;rewrite !Eq by(cbn[cursor_keys List.map List.In];auto);auto. Qed.
Definition before_depth_marks {F}(en:state 64 F) cap lower:=forall st shape tail,
reached depth_prepare en(DecCall mark_key shape(strlit "scratch_mark")[] tail)st ->
lower<clock st ->scratch_order cap(globals st).
Lemma depth_writer_order {F}(en:state 64 F) cap lower p s q u:code en=guest_table ->
before_depth_marks en cap lower ->reached depth_prepare en p s ->enters_arena_writer p s q u ->
global_post(scratch_order cap)lower q u.
Proof.
intros C Prior Site (f & args & ls & sh & In & Here & Enter & ->) r t Run Ok Low Ord.
pose proof(path_code _ _ C _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold all_writer_exits in Ex;rewrite D in Ex;pose proof(writer_exit_sound _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(scratch_order_agrees cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold exception_fields in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k arena_fields)by(right;exact K).
exact(before_exception_sound 8 k _ (All k A) (set_locals ls(dec_clock s)) t tag x Cs Run). }
assert(No:f<>strlit "mem_init" /\ f<>strlit "frame_mem_alloc" /\ f<>strlit "frame_mem_release").
{ destruct no_frame_reset as(Table & Root);pose proof(excluded_reach _ _ Table _ en _ _ C Root Site)as Clean.
clear - Here Clean. destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[frame_reset_site]in Clean;
assert(Bad:~(f=strlit "mem_init" \/ f=strlit "frame_mem_alloc" \/ f=strlit "frame_mem_release"))by
(intro Yes;apply (proj2(bool_decide_spec _))in Yes;congruence);tauto. }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try solve[exfalso;destruct No as(A & B & D0);first[exact(A eq_refl)|exact(B eq_refl)|exact(D0 eq_refl)]].
1,2:apply(scratch_order_agrees cap(globals s));try exact Ord;
intros k [<-|[<-|[]]];refine (routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look (set_locals ls(dec_clock s)) t _ Cs Run);vm_compute;reflexivity.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look)as(n & _ & N & ->).
destruct(scratch_sized_return n (set_locals ls(dec_clock s)) t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
destruct Ord as(fp & sp & Fg & Sg & O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as <-;rewrite Fg in Fp;injection Fp as <-;specialize(Room(proj1 O)).
exists fp,(scratch_base n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ Qz8c.release_lookup Look)as(w & -> & W & ->).
pose proof(reached_release_arg en s p args C Site Here)as ->.
destruct(released_checkpoint depth_prepare en s p _ ls sh w C (proj2(proj2 depth_release_check)) Site Here Enter W)
as(st & shape & tail & Mark & Earlier & Frame & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp & sp & Fg & Sg & O);rewrite Sg in Saved;injection Saved as <-.
destruct(release_result _ _ _ s t sp v Look Run)as(G & _).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)frame_ptr_key=Some(ValWord fp));rewrite Frame;exact Fg|auto].
Qed.
End Qz6da.

Module Qz6db.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2b8 Qz5 Qz7e Qz19d Qz1a3 Qz31c Qz43e Qz440 Qz6da Qz4ac Qz2f6 Qz38f Qz2f4 Qz43b Qz441 Qz31f Qz444.
Open Scope N_scope.
Definition depth_observer(p:prog 64):=match p with
|DecCall _ _ f _ _|Call _ f _=>existsb(fun g=>bool_decide(f=g))(map strlit ["scratch_mark";"compute_jumpdests";"decode_account_from_leaf"])
|_=>false end.
Example depth_observer_excluded:forallb(excluded_entry depth_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_locally_safe:directly_safe depth_prepare.
Proof. intros k [<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Section Within.
Context {F:Type}(en:state 64 F)(cap lower:N).
Hypothesis Code:code en=guest_table.
Hypothesis Prior:before_depth_marks en cap lower.
Lemma depth_post x:reached depth_prepare en(fst x)(snd x) ->directly_safe(fst x) ->global_post(scratch_order cap)lower(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(global_step_post arena_fields(scratch_order cap) _ lower p s (path_code _ _ Code _ _ Site) Safe _).
- intros g h Eq;apply scratch_order_agrees;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Safe)as[Child|Writer].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Child).
+ exact(depth_writer_order en cap lower _ _ _ _ Code Prior Site Writer).
Qed.
Lemma depth_child_post p s q u:reached depth_prepare en p s ->directly_safe p ->child_run p s q u ->global_post(scratch_order cap)lower q u.
Proof.
intros Site Safe Edge;destruct(arena_child_class p s q u Edge(path_code _ _ Code _ _ Site)Safe)as[Child|W].
- exact(depth_post(q,u)(reached_child _ _ _ _ _ _ Site Edge) Child).
- exact(depth_writer_order en cap lower _ _ _ _ Code Prior Site W).
Qed.
Lemma depth_child_order p s q u:reached depth_prepare en p s ->directly_safe p ->
scratch_order cap(globals s) ->child_run p s q u ->lower<=clock u ->scratch_order cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(depth_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as[->| ->];exact I) Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem depth_timed_observer: scratch_order cap(globals en) ->forall p s,reached depth_prepare en p s ->
depth_observer p=true ->lower<=clock s ->scratch_order cap(globals s).
Proof.
intros Init p s Path Mark Low.
assert(Track:(directly_safe p /\(lower<=clock s ->scratch_order cap(globals s))) \/excludes_site depth_observer arena_family p=true).
{ clear Mark Low;induction Path.
- left;split;[exact depth_locally_safe|auto].
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|intro L;apply(depth_child_order _ _ _ _ Path Safe (Range ltac:(pose proof(child_clock_bound _ _ _ _ H);lia)) H L)].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body depth_observer arena_family depth_observer_excluded _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step depth_observer arena_family depth_observer_excluded _ _ _ _ C H Closed). }
destruct Track as[(_ & V)|X];[exact(V Low)|].
pose proof(excluded_reach _ _ depth_observer_excluded p s p s(path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Within.
Theorem depth_reached_order {F}(en s:state 64 F) cap p:code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en p s ->depth_observer p=true ->scratch_order cap(globals s).
Proof.
intros C Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(depth_timed_observer en cap(clock s) C _ Init p s At Seen (N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st) _ st _ Visit eq_refl eq_refl).
pose proof(path_clock_bound _ _ _ _ Visit);lia.
Qed.
End Qz6db.

Module Qz6dc.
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
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31e.
Import Qz43e Qz31f Qz31d Qz43f Qz5f Qz1ad Qz2f9 Qz2f6.
Import Qz440 Qz43b Qz441.
Import Qz2f4.
Local Opaque guest_table guestAst evaluate.
Import Qz443 Qz349 Qz347.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:releases_from root start lower.
Lemma pre_release_writer_post p s q u:reached root start p s ->enters_arena_writer p s q u ->
global_post arena_globals (lower-1) q u.
Proof.
intros Site (f & args & ls & sh & In & Here & Enter & ->) r t E Ok Low Arena.
pose proof(path_code _ _ Code _ _ Site) as C;destruct Enter as (vs & A & L & Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f) in X;[|exact In];unfold all_writer_exits in X;rewrite D in X.
pose proof(writer_exit_sound _ false X _ _ _ E) as Exit.
pose proof(evaluate_clock _ _ _ _ E) as TimeAfter;change(clock t<=clock s-1) in TimeAfter.
refine(primitive_resume_arenas f vs body ls sh (dec_clock s)t r In Lookup C (eq_trans(path_base_address _ _ _ _ Site) Base) Arena
(Release p s f args body ls sh Site Here (ex_intro _ vs(conj A(conj L Time))) ltac:(lia) Arena) E _).
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.
Theorem pre_release_arena_post x:reached root start (fst x)(snd x) ->directly_safe(fst x) ->global_post arena_globals (lower-1)(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ Code _ _ Site) as C.
apply(global_step_post arena_fields arena_globals same_arena_globals (lower-1) p s C Normal).
intros q u Edge;destruct(arena_child_class p s q u Edge C Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(pre_release_writer_post _ _ _ _ Site W).
Qed.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower-1<=clock s ->guest_arenas s).
Let Closed p:=excludes_site heap_observer arena_family p=true.
Lemma pre_release_child_post p s q u:reached root start p s ->directly_safe p ->child_run p s q u ->
global_post arena_globals (lower-1) q u.
Proof.
intros Site Pure Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(pre_release_arena_post root start lower Code Base Releases (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(pre_release_writer_post root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma pre_release_child_range p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower-1<=clock u ->guest_arenas u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(pre_release_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.

End Reach.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(excluded_entry observer arena_family)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower-1<=clock s ->guest_arenas s).
Let Closed p:=excludes_site observer arena_family p=true.
Theorem observed_pre_release_range:guest_arenas start ->directly_safe root ->
forall p s,reached root start p s ->observer p=true ->lower-1<=clock s ->guest_arenas s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(arena_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(pre_release_child_range root start lower Code Base Releases _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observer arena_family Excluded _ _ _ _ _ _ C Enter (arena_writer_allowed f W)).
+ right;exact(exclusion_step observer arena_family Excluded _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observer arena_family Excluded p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Observed.








Local Opaque guestAst guest_table evaluate.
End Qz6dc.

Module Qz6dd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1a3 Qz5 Qz6db Qz6da Qz6d9 Qz6dc Qz443 Qz43d Qz7e Qz31f Qz19d Qz31c Qz1d Qz1 Qz17 Qz5f Qz2f9 Qz38f Qz447 Qz444 Qz4c1 Qz2f4 Qz4c2 Qz72.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem depth_observed_arenas {F}(start en s:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start depth_prepare en ->guest_arenas en ->
reached depth_prepare en p s ->depth_observer p=true ->guest_arenas s.
Proof.
intros M B Root Init At Seen;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
remember(clock en-clock s)as n eqn:N;revert s p At Seen N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(observed_pre_release_range depth_observer depth_observer_excluded depth_prepare en (clock s+1) C
(eq_trans(path_base_address _ _ _ _ Root) B) _ Init depth_locally_safe p s At Seen ltac:(lia)).
intros q u f args b ls sh Visit Here Enter Later Arena hp fp sp w Ptr Word;split.
- intros ->;refine(source_release_marks start M B q u args b ls sh w (reached_trans _ _ _ _ _ _ Root Visit) _ (N.le_0_l _) Enter Word);destruct q;exact Here.
- split;intros ->.
+ destruct no_frame_reset as(Table & H);pose proof(excluded_reach _ _ Table _ en _ _ C H Visit)as Bad.
clear -Here Bad;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ pose proof(reached_release_arg en u q args C Visit Here) as ->.
refine(lexical_release_order depth_prepare en u q b ls sh w hp fp sp C (proj2(proj2 depth_release_check)) Visit Here Enter Word Ptr _).
intros st shape tail Mark Earlier;refine(IH(clock en-clock st) _ st _ Mark eq_refl eq_refl).
pose proof(path_clock_bound _ _ _ _ Mark);lia.
Qed.
End Qz6dd.

Module Qz6de.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6cc Qz6d8 Qz6d1 Qz6db Qz6dd Qz4ac Qz5f.
Import Qz4ff Qz2ac Qz484 Qz482 Qz481.
Definition dispatch_order {F}(en:state 64 F)(addr:word 64):=forall p s,reached dispatch_body en p s ->
depth_observer p=true ->scratch_order(w2n addr)(globals s) /\ guest_arenas s.
Lemma observe_call p f args:calls_here p f args ->(f=strlit "compute_jumpdests" \/ f=strlit "decode_account_from_leaf") ->
depth_observer p=true.
Proof. intros Here N;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];destruct N as[->| ->];reflexivity. Qed.
Lemma bitmap_order_frames_cell {F}(en:state 64 F)addr initial:mapped en ->dispatch_order en addr ->
forall site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr initial) site(strlit "compute_jumpdests")args.
Proof.
intros Map Ord site args Here s b ls rt r t At Prior Enter Run Flow.
pose proof(path_mapped _ en _ _ Map At)as M.
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock s)) t x (proj1 M) Run). }
destruct(bitmap_call_length s t args b ls rt v M Enter Run)as(len & -> & Len & Fit).
destruct(Ord _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))as[(fp & sp & Fp & Sp & Range) _].
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock s)) t len fp sp v (proj1 M) Len Fit Fp Sp (proj1 Range) Run)
as(bm & _ & _ & Ext & _ & Keep).
unfold tracked_word in *;rewrite Keep;[exact Prior|right;lia].
Qed.
End Qz6de.

Module Qz6df.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz302 Qz7e Qz7b Qz17 Qz10 Qzc Qz2 Qz27c Qz301 Qzba Qz296 Qz7d Qz1a3.




Definition row_cost parts price cap:=statement_steps(sort_loop parts)+(statement_steps(sort_loop parts)+price)*cap.












Definition sort_leaf:=normal_quote bal_fixed.
















Lemma reached_bal_fixed {F} root (start:state 64 F):reached_env root start bal_fixed.
Proof. intros f ps p sh n D P;apply everywhere_reached;exact(bal_fixed_sound _ _ _ _ _ D P). Qed.
End Qz6df.

Module Qz6e0.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Definition sorted_bal_price:=132929320797970262577678941402512095582802719571570566222120353650213929670336130.
End Qz6e0.

Module Qz6e1.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz288 Qz13f Qzcf Qzce Qz7d Qzb Qzd6 Qzc Qz7b Qz72 Qz3 Qz5.
Open Scope N_scope.
Import Qzbe Qz7c.
Import panSem.
Import Qz294 Qz289 Qz7e.
Definition incorporation_calls (builder merge:N) f :=
if decide (f=strlit "update_builder_from_tx") then Some builder else
if decide (f=strlit "merge_tx_into_block") then Some merge else None.
Definition incorporation_quote a b := normal_quote (incorporation_calls a b) (function_body guestFn_incorporate_tx_into_block).
Definition incorporation_work := 6+builder_work+block_merge_work.
Example checked_incorporation_quote : incorporation_quote builder_work block_merge_work=Some incorporation_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table builder_work block_merge_work.
End Qz6e1.

Module Qz6e2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qz5f Qzd2 Qz7d.
Import Qzd3.
Import Ast.
Import Qzd4 Qz72 Qzcf Qzce.
Import Qz1ab Qz5d Qzbc.
Local Opaque guest_table.
Import Qz1ac Qz1b1.
Import Qz1b2.
Import Qz1b3.
Import Qz410 Qz28c Qz6e1 Qz1c8 Qz28a Qz1a2 Qz1c7 Qz249 Qz7e Qz19b Qzf Qz1a3.






Lemma loop_enters_children {F} root (start s u:state 64 F):
reached root start tx_loop s -> enters_loop tx_guard s=true -> evaluate(tx_iteration,dec_clock s)=(None,u) ->
reached root start tx_iteration (dec_clock s) /\ reached root start tx_loop u.
Proof.
intros R G B;unfold enters_loop in G;destruct (eval s tx_guard) as [[[w]|xs|name xs]|] eqn:E;try discriminate.
apply Bool.andb_true_iff in G as [W C];apply Bool.negb_true_iff in W,C.
assert (NZ:w<>n2w 0) by (intro Z;assert (K:bool_decide(w=n2w 0)=true) by (apply bool_decide_spec;exact Z);congruence).
apply N.eqb_neq in C;split;eapply reached_child;[exact R|eapply while_body_run;eassumption|exact R|eapply while_next_run;[exact E|exact NZ|exact C|exact B|auto]].
Qed.
End Qz6e2.

Module Qz6e3.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Definition message_allowance:N:=10^84.






Import Qz1a3 Qz277 Qz7d Qzf Qz7f Qz6e2.
Definition funded_tx_price:=1000112028846695001929367370082075473716311182235668055207327392641676291952559524081.


Local Opaque funded_tx_price full_incorporation_work message_allowance helper_lookup sender_table hash_precompile_table.
End Qz6e3.

Module Qz6e4.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Definition root_startup:N:=124210561694904738394287987533624904424673504085473053728019226858.
Definition driver_allowance:N:=10^83.
Definition message_seed_at (driver:N):=depth_table |+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",root_startup) |+ (strlit "run_frames",driver).
Definition message_helpers:=List.map strlit ["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"sk_make";"destroy_storage";"mark_account_created";"set_code";"create_finish";"process_message";"process_create_message";"process_message_call"].
Definition message_table_at driver:=fold_left add_counted_call message_helpers (message_seed_at driver).


Import Qzd6 Qzb Qz72 Qzbe Qz7d Qz263 Qz336 Qz300 Qz328 Qz5f Qz1 Qz7b.
Import alignment.


Example startup_budget_checked:entry_quote bounded_inverse_dispatch=Some root_startup.
Proof. vm_compute;reflexivity. Qed.


Definition message_price:=100000000000006633708566941265225960334252841913512099404139368265464129407674541329.


Local Opaque depth_table root_startup driver_allowance guest_table function_body.
End Qz6e4.

Module Qz6e5.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import Qz6e4 Qz1c5 Qz1c6 Qz16a Qz16b Qz7b Qz72 Qz263 Qz7d Qz239 Qzc Qzb.
Definition frame_helpers:=List.map strlit [
"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";
"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";
"op_create2";"op_staticcall";"op_dispatch";"rollback_child_access";"finish_child";"frame_epilogue"].












Local Opaque depth_table root_startup guest_table function_body witness_decode_work truncate_cost.
End Qz6e5.

Module Qz6e6.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15f Qz63 Qza6 Qz5f Qz131 Qz37b Qz93 Qz17e Qz17 Qz37e.
Import Qz37c Qz61 Qz4c.
Import Qza1 Qz199.
Import Qza0 Qz4b Qz8b.
Import Parameters.
Import alist.
Import Qz37f Qz380 Qz381 Qz46 Qza1 Qz63 Qz3c.
Import Qz382.
Import Qz7e Qz1 Qz2 Qz3e Qz4d Qz60 Qz1b Qz385.
Import Qz386 Qz51 Qz52 Qzdb Qz387.
Import Qz388 Qz389 Qzca.
Import Qz38a Qz19d.
Import Qz7a Qz78 Qz1d9 Qz7b Qz32 Qz30f Qz304 Qz301 Qz17 Qzc Qzb Qz303.
Import Qz38b Qzba Qzce Qz7d Qz313 Qz263 Qz72 Qzbe Qz277 Qz77.
Definition loop_extra p ticks cap :=(4+segment_price p ticks)*cap.








Definition packed_delete_cost:=635392250123051364570218746521627260942264.
Definition bounded_fill_cost:=1759453929110314608297175695559076690031691968793.




Local Opaque trie_ops_table segment_price guest_table evaluate.








Definition packed_set_cost:=4621034552770935630870110555890394588754577.
Definition packed_root_cost:=1759453929110314609384625226431293441707975661135.
End Qz6e6.

Module Qz6e7.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Section Prices.
Variables message_price transaction_price:N.
Definition outside_at_price:=remaining_prices message_price full_incorporation_work sorted_bal_price layout_root_work.







Local Opaque sorted_bal_price guest_table.


End Prices.
End Qz6e7.

Module Qz6e8.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import Qz6e4 Qz1c5 Qz1c6 Qz16a Qz16b Qz7b Qz72 Qz263 Qz7d Qzc Qzb.
Import Qz6e5 Qz1ab Qz2c1 Qz6e3 Qz239.
Definition decoder_frame_seed decoder:=(depth_table |+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",root_startup))
|+ (strlit "decode_witness_to_mpt",decoder) |+ (strlit "htab_truncate",8+truncate_cost (2^64)).
Definition decoder_frame_table decoder:=fold_left add_counted_call frame_helpers (decoder_frame_seed decoder).
Definition decoder_frame_quote decoder:=normal_quote(normal_lookup(decoder_frame_table decoder)) frame_iteration.
Definition ordered_row:=119469884980701789605477632950083535237207400645992190756097592688675.
Example ordered_row_checked:decoder_frame_quote public_decoder_work=Some ordered_row.
Proof. vm_compute;reflexivity. Qed.
Local Opaque depth_table root_startup guest_table function_body witness_decode_work truncate_cost.
End Qz6e8.

Module Qz6e9.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz17 Qzb Qz5 Qz3 Qzd2 Qze8 Qz18b Qz1cb.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qz1ce Qza Qzc Qz9 Qz1cc Qzd3 Qza1 Qz4 Qzfe.
Local Opaque guest_table evaluate.
Lemma host_decode_decl:FLOOKUP guest_table(strlit "decode_host_input")=Some([], (function_body guestFn_decode_host_input,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma oversized_input_call_stops input (s t:state 64 HostMemory):
mapped s ->oversized_host input s ->evaluate(input_call,s)<>(None,t).
Proof.
intros M Big E;unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- unfold lookup_code in L;rewrite host_decode_decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
eapply(oversized_decode_no_return input (set_locals ls(dec_clock s)));[exact M|exact Big|exact B].
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_ && _)%bool;[|discriminate].
eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Definition oversized_main_suffix_price:=1+(statement_steps input_call+(oversized_host_price+failed_output_price)+0).
Lemma oversized_main_suffix_work input (s:state 64 HostMemory) tail:
mapped s ->oversized_host input s -> work_at s (Seq input_call tail) oversized_main_suffix_price.
Proof.
intros M Big;apply seq_after_work.
- apply handled_call_work;[exact M| |exact failed_output_work].
intros ps p ret ls Fn;rewrite host_decode_decl in Fn;injection Fn as _ <- _.
exact(oversized_decode_host_work input (set_locals ls(dec_clock s)) M Big).
- intros mid E;exact(False_rect _ (oversized_input_call_stops input s mid M Big E)).
Qed.
End Qz6e9.

Module Qz6ea.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz17 Qz5f Qz71.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition host_effect {F} (initial:ffi.ffi_state F) p := forall (s t:state 64 F) r,mapped s -> panSem.ffi s=initial ->
evaluate(p,s)=(r,t) -> successful r -> panSem.ffi t=initial.
Definition host_call_effect {F} (initial:ffi.ffi_state F) f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 F) v,mapped s -> panSem.ffi s=initial -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> panSem.ffi t=initial.
Definition host_env {F} initial allow := forall f,allow f=true -> @host_call_effect F initial f.
Import finite_map.
Import string.

Definition inert_primitive (p:prog 64) := match p with
| Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint host_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>host_check allow a && host_check allow b
| Dec _ _ _ b|While _ b=>host_check allow b
| DecCall _ _ f _ b=>allow f && host_check allow b
| panLang.Call (Some(None,None)) f _|panLang.Call None f _=>allow f
| panLang.Call (Some(Some(k,key),None)) f _=>allow f
| _=>inert_primitive p end.
Lemma inert_host {F} initial p : inert_primitive p=true -> @host_effect F initial p.
Proof.
destruct p;cbn [inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve [injection E as <- <-;exact A]|

match type of E with context [match ?x with _=>_ end]=>destruct x end].
all: injection E as <- <-;destruct v;exact A.
Qed.

Lemma while_host {F} initial g b : @host_effect F initial b -> @host_effect F initial (While g b).
Proof.
intros P s;remember (clock s) as fuel eqn:K;revert s K;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (bool_decide _);[injection E as <- <-;exact A|].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as Le;cbn [dec_clock clock set_clock] in Le.
destruct o as [exit|];[destruct exit|];try solve [injection E as <- <-;eapply (P (dec_clock s) _ _ M A B);exact Ok || exact I];try solve [injection E as <- <-;contradiction].
all: exact (IH (clock u) ltac:(lia) u eq_refl t r (mapped_preserved _ _ _ _ B M) (P (dec_clock s) _ _ M A B I) E Ok).
Qed.

Lemma host_check_sound {F} initial allow : @host_env F initial allow -> forall p,host_check allow p=true -> @host_effect F initial p.
Proof.
intros Env p;induction p;cbn [host_check];try apply inert_host;try apply IHp;try (intros Check;apply while_host,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact (IHp Check u0 _ _ M A B Ok) end.
- apply Bool.andb_true_iff in Check as [CL CR];destruct (evaluate(p1,st)) as [[r1|] u] eqn:B;[injection E as <- <-;exact (IHp1 CL _ _ _ M A B Ok)|].
exact (IHp2 CR _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 CL _ _ _ M A B I) E Ok).
- apply Bool.andb_true_iff in Check as [CL CR];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 CL _ _ _ M A E Ok)|exact (IHp2 CR _ _ _ M A E Ok)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as [[[[kind key]|] [handler|]]|];try destruct handler as [tag [slot handler]];cbn [inert_primitive] in Check;try discriminate Check.
all: destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Import finite_map.
Import string.
Definition add_host_routine (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if host_check allow p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_host_env {F} initial allow f : @host_env F initial allow -> @host_env F initial (add_host_routine allow f).
Proof.
intros Env;unfold add_host_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (host_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (host_check_sound initial allow Env body Check st t _ M A Run I) end.
Qed.
End Qz6ea.

Module Qz6eb.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz6ea Qz72 Qz45 Qz1ce Qza Qz3 Qz5.
Open Scope N_scope.
Definition startup_host_allow:=fold_left add_host_routine startup_helpers (fun f=>bool_decide(f=strlit "trap_with")).
Lemma startup_host_sound {F} initial:@host_env F initial startup_host_allow.
Proof.
apply(fold_property add_host_routine (@host_env F initial) (extend_host_env initial)).
intros f T;apply bool_decide_spec in T;subst f;intros vs p ls sh L s t v M H R.
unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exfalso;exact(trap_excludes_return _ _ _ R).
Qed.
Fixpoint prefix_host_check fuel (p:prog 64):=match fuel,p with
|S n,Seq a b=>host_check startup_host_allow a && prefix_host_check n b
|_,_=>true end.
Example startup_host_checked:prefix_host_check 14 (function_body guestFn_main)=true.
Proof. vm_compute;reflexivity. Qed.
Example clear_host_checked:host_check startup_host_allow clear_z32=true.
Proof. vm_compute;reflexivity. Qed.
End Qz6eb.

Module Qz6ec.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz17 Qzb Qz5 Qz3 Qzd2 Qze8 Qz18b Qz1cb.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qz1ce Qza Qzc Qz9 Qz1cc Qzd3 Qza1 Qz4 Qzfe.
Local Opaque guest_table evaluate.
Import Qz6e9 Qz6eb Qz6ea Qz1db Qz171 Qz1ce Qz7d Qzce Qz7b Qz71 Qz17 Qz7 Qzbc Qzd4 Qz1bb Qz14d Qz14c Qze8 Qz63 Qz14b Qz170.
Lemma same_oversize input (s t:state 64 HostMemory):oversized_host input s ->
panSem.ffi t=panSem.ffi s ->sh_memaddrs t=sh_memaddrs s ->oversized_host input t.
Proof. intros (O & H & D & B) E S;unfold oversized_host;rewrite E,S;auto. Qed.
Definition oversized_at input p n:=forall s,mapped s ->oversized_host input s ->work_at s p n.
Lemma host_prefix_work input fuel p tail a b:
prefix_host_check fuel p=true ->fine_prefix fuel (normal_lookup entry_prices) p=(Some a,tail) ->
oversized_at input tail b ->oversized_at input p (a+b).
Proof.
revert p tail a b;induction fuel as [|n IH];intros p tail a b Safe Q Right.
- injection Q as <- <-;exact Right.
- destruct p;try(injection Q as <- <-;exact Right).
cbn [prefix_host_check] in Safe;apply Bool.andb_true_iff in Safe as [Left Rest].
cbn [fine_prefix] in Q;destruct(fine_prefix n (normal_lookup entry_prices) p2) as [[v|] q] eqn:T;
destruct(normal_quote (normal_lookup entry_prices) p1) as [w|] eqn:V;try discriminate Q;injection Q as <- <-.
change(oversized_at input (Seq p1 p2) (1+(w+v)+b)).
replace(1+(w+v)+b) with (1+(w+(v+b))) by lia.
intros s M Big;apply seq_after_work.
+ intros r t k;exact(normal_quote_sound _ entry_prices_sound _ _ V s r t k M).
+ intros u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
apply(IH _ _ _ _ Rest T Right u (mapped_preserved _ _ _ _ E M)).
apply(same_oversize _ s u Big);[exact(host_check_sound _ _ (startup_host_sound (panSem.ffi s)) p1 Left s u None M eq_refl E I)|exact Sh].
Qed.
Lemma oversized_alloc_prefix input key args tail n:
oversized_at input tail n -> oversized_at input (DecCall key One (strlit "alloc") args tail)
(statement_steps(DecCall key One (strlit "alloc") args tail)+(84+n)).
Proof.
intros Tail s M H;apply declaration_call_work_at with (post:=oversized_host input);[exact M| |].
- intros ps p ret ls D;rewrite alloc_lookup_fields in D;injection D as <- <- <-;split.
+ intros r t k;exact(normal_quote_sound _ trap_price_sound (function_body guestFn_alloc) 84 eq_refl (set_locals ls(dec_clock s)) r t k M).
+ intros v u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
apply(same_oversize input s u H);[exact(alloc_return_ffi (set_locals ls(dec_clock s)) u v (proj1 M) E)|exact Sh].
- intros u ls Mu Hu;exact(Tail (set_locals ls u) Mu Hu).
Qed.
Lemma oversized_local_prefix input key tail n:
oversized_at input tail n ->oversized_at input (Dec key One (panLang.Const(words.n2w 0)) tail) (2+n).
Proof. intros Tail s M H r t k E G W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E G W);intros v _ u o j;exact(Tail (set_var key v s) M H o u j). Qed.
Lemma full_oversized_main input:oversized_at input (function_body guestFn_main) (startup_fine_price+1845).
Proof.
apply(host_prefix_work input 14 _ _ _ _ startup_host_checked checked_startup_prefix).
change(oversized_at input main_work (2+(84+(2+(84+(1+(299+(2+(2+oversized_main_suffix_price))))))))).
unfold main_work;apply oversized_alloc_prefix,oversized_alloc_prefix.
intros s M Big;apply(seq_after_work _ _ _ 299 (2+(2+oversized_main_suffix_price))).
- exact(clear_call_steps s (local_arg "z32") (panLang.Const(words.n2w 32)) 32 M eq_refl ltac:(vm_compute;reflexivity)).
- intros u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
pose proof(same_oversize input s u Big (host_check_sound _ _ (startup_host_sound (panSem.ffi s)) _ clear_host_checked s u None M eq_refl E I) Sh) as Hu.
exact(oversized_local_prefix input _ _ _ (oversized_local_prefix input _ _ _ (fun st Map B=>oversized_main_suffix_work input st after_decode Map B)) u (mapped_preserved _ _ _ _ E M) Hu).
Qed.
End Qz6ec.

Module Qz6ed.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz17 Qzb Qz5 Qz3 Qzd2 Qze8 Qz18b Qz1cb.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qz1ce Qza Qzc Qz9 Qz1cc Qzd3 Qza1 Qz4 Qzfe.
Local Opaque guest_table evaluate.
Import Qz6e9 Qz6eb Qz6ea Qz1db Qz171 Qz1ce Qz7d Qzce Qz7b Qz71 Qz17 Qz7 Qzbc Qzd4 Qz1bb Qz14d Qz14c Qze8 Qz63 Qz14b Qz170.
Import Qz6ec Qz230 Qz1d Qz1df Qz11 Qz10 Qz22.
Definition oversized_entry_price:=1+(startup_fine_price+1845).
Lemma entry_ffi_decls {F} ds (s t:state 64 F):
evaluate_decls s ds=Some t ->panSem.ffi t=panSem.ffi s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Import list.
Local Opaque main_body guestAst startup_fine_price.
Lemma oversized_entry_work input (s:state 64 HostMemory):mapped s ->oversized_host input s ->
Qzd2.work_at s Qz1d.entry_call oversized_entry_price.
Proof.
intros M Big r t k E Good W;unfold Qz1d.entry_call in E,W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;cbn [extra.OPT_MMAP] in W.
unfold lookup_code in E,W;rewrite (proj1 M),entry_declaration in E,W.
cbn [LENGTH MAP ZIP List.map] in E,W.
lazymatch type of W with context[if ?test then Some (main_body,_) else None]=>destruct test eqn:Valid end;[|injection W as <-;change(1<=1+(startup_fine_price+1845));lia].
destruct(clock s=?0);[injection W as <-;change(1<=1+(startup_fine_price+1845));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(main_body,?st)]=>set(callee:=st) in * end.
destruct(evaluate(main_body,callee)) as [res u] eqn:Run.
destruct(source_work_total statement_steps main_body callee) as [j J];rewrite J in W.
assert(NT:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
pose proof(full_oversized_main input callee M Big res u j Run NT J) as B.
destruct res as [exit|];[destruct exit|];injection W as <-;change(1+(j+0)<=1+(startup_fine_price+1845));lia.
Qed.
Theorem oversized_input_work input out:1073741808<guest_input_length input ->
input_work_budget input out oversized_entry_price.
Proof.
intros Big ctxt s0 k res t j C D E O W.
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(entry_ffi_decls _ _ _ D) as Ffi.
assert(H:oversized_host input (set_clock k s0)).
{ unfold oversized_host;change(panSem.ffi(set_clock k s0)) with (panSem.ffi s0);rewrite Ffi;repeat split;[exact(entry_shared_decls _ _ _ D)|exact Big]. }
exact(oversized_entry_work input _ M H res t j E ltac:(intros ->;exact O) W).
Qed.
End Qz6ed.

Module Qz6ee.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz27c Qzc Qz10 Qz1a2.
Definition transaction_count_cap:N:=18446744073709551615.
Definition counted_rows processing:=(row_fixed+processing)*transaction_count_cap.
End Qz6ee.

Module Qz6ef.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz302 Qz2 Qz27c.
Section MergeCursors.
Variables (i j:mlstring).
Definition cursor_slots {F} (s:state 64 F) a b:=has_word s i a /\ has_word s j b.
Definition advances_one {F} p:=forall (s t:state 64 F) a b,cursor_slots s a b ->evaluate(p,s)=(None,t) ->
cursor_slots t (a+n2w 1)%w b \/ cursor_slots t a (b+n2w 1)%w.
Lemma fixed_strides {F} p x y (s t:state 64 F) a b:
framed_stride i p=Some x ->framed_stride j p=Some y ->cursor_slots s a b ->evaluate(p,s)=(None,t) ->
cursor_slots t (a+n2w x)%w (b+n2w y)%w.
Proof.
intros X Y (A & B) E;pose proof(framed_stride_sound i p x X s a A) as I;
pose proof(framed_stride_sound j p y Y s b B) as J;rewrite E in I,J;split;assumption.
Qed.
Lemma advance_fixed {F} p:(framed_stride i p=Some 1 /\ framed_stride j p=Some 0) \/
(framed_stride i p=Some 0 /\ framed_stride j p=Some 1) ->@advances_one F p.
Proof.
intros [(X & Y)|(X & Y)] s t a b Slots E;
pose proof(fixed_strides p _ _ s t a b X Y Slots E) as D;rewrite(proj1 WORD_ADD_0) in D;auto.
Qed.
Lemma advance_choice {F} g p q:@advances_one F p ->@advances_one F q ->@advances_one F (If g p q).
Proof.
intros P Q s t a b Slots E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma advance_framed_tail {F} p q:@advances_one F p ->framed_stride i q=Some 0 ->framed_stride j q=Some 0 ->
@advances_one F (Seq p q).
Proof.
intros P X Y s t a b Slots E;destruct(seq_done _ _ _ _ E) as (u & Head & Tail).
destruct(P _ _ _ _ Slots Head) as [Step|Step];
pose proof(fixed_strides q 0 0 u t _ _ X Y Step Tail) as D;rewrite !(proj1 WORD_ADD_0) in D;auto.
Qed.
Lemma slots_enter {F} (s t:state 64 F) k v a b:k<>i ->k<>j ->cursor_slots s a b ->
cursor_slots(set_var k v(set_locals(locals s)t)) a b.
Proof.
intros I J (A & B);unfold cursor_slots,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Lemma slots_leave {F} (s t:state 64 F) k a b:k<>i ->k<>j ->cursor_slots t a b ->cursor_slots(leave_local s t k) a b.
Proof. intros I J (A & B);split;apply leave_word;assumption. Qed.
Lemma advance_decl {F} k sh e p:k<>i ->k<>j ->@advances_one F p ->@advances_one F(Dec k sh e p).
Proof.
intros I J P s t a b Slots E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & V & Tail & ->).
assert(Inside:cursor_slots (set_var k v s) a b) by exact(slots_enter s s k v a b I J Slots).
destruct(P _ _ _ _ Inside Tail);[left|right];apply slots_leave;assumption.
Qed.
Lemma advance_binding {F} k sh fn args p:k<>i ->k<>j ->@advances_one F p ->@advances_one F(DecCall k sh fn args p).
Proof.
intros I J P s t a b Slots E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & _ & _ & _ & Tail & ->).
destruct(P _ _ _ _ (slots_enter s z k val a b I J Slots) Tail);[left|right];apply slots_leave;assumption.
Qed.
End MergeCursors.
Theorem merge_advances {F}:@advances_one (strlit "i")(strlit "j") F (snd merge_parts).
Proof.
do 2 (apply advance_decl;[discriminate|discriminate|]).
apply advance_binding;[discriminate|discriminate|].
apply advance_framed_tail;[|reflexivity|reflexivity].
apply advance_choice;apply advance_fixed;[left|right];split;reflexivity.
Qed.
End Qz6ef.

Module Qz6f0.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz302 Qz2 Qz27c.
Import Qz6ef Qzba Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Definition signed_local a b:exp 64:=Cmp Less (Var Local(strlit a))(Var Local(strlit b)).
Definition test_nonzero (e:exp 64):=Cmp NotEqual (Const(n2w 0)) e.
Definition both_taken (p q:exp 64):=Op And [test_nonzero p;test_nonzero q].
Lemma both_taken_sound {F} (s:state 64 F) p q w:
eval s(both_taken p q)=Some(ValWord w) ->w<>n2w 0 ->
exists a b,eval s p=Some(ValWord a) /\ eval s q=Some(ValWord b) /\ a<>n2w 0 /\ b<>n2w 0.
Proof.
cbn [both_taken test_nonzero eval extra.OPT_MMAP].
destruct(eval s p) as [[[a]| | ]|] eqn:P;try discriminate.
destruct(eval s q) as [[[b]| | ]|] eqn:Q;try discriminate.
intros E W;exists a,b;split;[reflexivity|split;[reflexivity|]].
split;intro Z;subst;apply W;clear W.
- cbn [ValWord word_cmp] in E;change (bool_decide(n2w 0=n2w 0:>word 64)) with true in E.
destruct(bool_decide(n2w 0=b)) in E;change (Some(ValWord(n2w 0))=Some(ValWord w)) in E;injection E as <-;reflexivity.
- cbn [ValWord word_cmp] in E;change (bool_decide(n2w 0=n2w 0:>word 64)) with true in E.
destruct(bool_decide(n2w 0=a)) in E;change (Some(ValWord(n2w 0))=Some(ValWord w)) in E;injection E as <-;reflexivity.
Qed.
Definition signed_cursor_sum {F} (s:state 64 F):=
ordered_index signed_index s (strlit "i")+ordered_index signed_index s (strlit "j").
Definition merge_limit:=2*(dimword 64-1).
Lemma merge_guard_slots {F} (s:state 64 F) w:eval s (fst merge_parts)=Some(ValWord w) ->w<>n2w 0 ->
exists a b,cursor_slots (strlit "i")(strlit "j") s a b /\ signed_index a<dimword 64-1 /\ signed_index b<dimword 64-1.
Proof.
intros G Nz;destruct(both_taken_sound s (signed_local "i" "mid")(signed_local "j" "right") w G Nz)
as (x & y & X & Y & Nx & Ny).
destruct(signed_guard_taken _ _ _ _ X Nx) as (a & A & I).
destruct(signed_guard_taken _ _ _ _ Y Ny) as (b & B & J).
exists a,b;exact(conj(conj A B)(conj I J)).
Qed.

Lemma signed_cursor_values {F} (s:state 64 F) a b:cursor_slots(strlit "i")(strlit "j") s a b ->
signed_cursor_sum s=signed_index a+signed_index b.
Proof.
intros(A & B);unfold signed_cursor_sum;rewrite(ordered_index_word _ _ _ _ A),(ordered_index_word _ _ _ _ B);reflexivity.
Qed.
Theorem merge_loop_work {F} root (start:state 64 F) price:
reached_budget root start (snd merge_parts) price ->
reached_budget root start (sort_loop merge_parts) (row_cost merge_parts price merge_limit).
Proof.
intros Cost s r t k Site M E Good W;set(rank:=fun st:state 64 F=>merge_limit-signed_cursor_sum st).
eapply N.le_trans with (m:=row_cost merge_parts price (rank s));[|unfold row_cost,rank;nia].
eapply(ranked_fine_work statement_steps (fst merge_parts)(snd merge_parts)
(fun st n=>reached root start (sort_loop merge_parts) st /\ mapped st /\ n=rank st) price);
[|exact(conj Site(conj M eq_refl))|exact E|exact Good|exact W].
intros st n v res u (Here & Map & ->) G NZ Fuel B Nt.
destruct(merge_guard_slots st v G NZ) as (a & b & Slots & I & J).
assert(Room:signed_cursor_sum st<merge_limit) by(rewrite(signed_cursor_values _ _ _ Slots);unfold merge_limit;lia).
split.
- intros h H;refine(Cost (dec_clock st) res u h _ Map B Nt H);eapply reached_child;[exact Here|eapply while_body_run;eauto;lia].
- destruct res as [exit|];[destruct exit|];try solve[unfold rank;lia|exfalso;exact(no_continue_checked (snd merge_parts) eq_refl _ _ B)].
pose proof(merge_advances (dec_clock st) u a b Slots B) as Step.
assert(Grow:signed_cursor_sum u=signed_cursor_sum st+1).
{ rewrite(signed_cursor_values _ _ _ Slots);destruct Step as [Step|Step];rewrite(signed_cursor_values _ _ _ Step).
- rewrite(signed_index_step a 1 (dimword 64-1) I ltac:(vm_compute;reflexivity));lia.
- rewrite(signed_index_step b 1 (dimword 64-1) J ltac:(vm_compute;reflexivity));lia. }
exists(rank u);split;[unfold rank;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact NZ|lia|exact B|auto]]|].
exact(conj(mapped_preserved _ _ _ _ B Map) eq_refl).
Qed.
End Qz6f0.

Module Qz6f1.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz302 Qz2 Qz27c.
Import Qz6ef Qzba Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Import Qz6f0 Qz296 Qzce Qz7d Qzd2 Qz78.
Definition pass_loop_price g p:=match sort_leaf p with
|Some k=>match g with Cmp Less _ _=>framed_iteration g p k
|_=>Some((statement_steps(While g p)+k)*merge_limit) end
|None=>None end.
Definition merge_pass_quote:=normal_quote_using pass_loop_price bal_fixed (snd left_parts).
Lemma leaf_budget {F} root (start:state 64 F) p n:sort_leaf p=Some n ->reached_budget root start p n.
Proof. intro C;exact(reached_quote_sound root start _ _ (reached_bal_fixed _ _) p n (default_loops _) C). Qed.
Local Opaque bal_fixed sort_leaf.
Lemma copy_signed_row {F} root (start:state 64 F) parts:
(parts=copy_i_parts \/ parts=copy_j_parts) ->
forall e,pass_loop_price(fst parts)(snd parts)=Some e ->
reached_budget root start (sort_loop parts)(statement_steps(sort_loop parts)+e).
Proof.
intros [Ei|Ej] e Q;subst parts;unfold pass_loop_price in Q;
destruct(sort_leaf _) as [n|] eqn:C;[|discriminate| |discriminate].
all:lazymatch type of C with sort_leaf (snd ?parts)=Some ?num => eapply (framed_iteration_price (reached root start) (fst parts)(snd parts) num e) end;[intros;eapply reached_child;eassumption|exact Q|];
exact(leaf_budget root start _ _ C).
Qed.
Lemma merge_signed_row {F} root (start:state 64 F):forall e,pass_loop_price (fst merge_parts)(snd merge_parts)=Some e ->
reached_budget root start (sort_loop merge_parts)(statement_steps(sort_loop merge_parts)+e).
Proof.
intros e Q;unfold pass_loop_price in Q;destruct(sort_leaf(snd merge_parts)) as [n|] eqn:C;[|discriminate].
change(Some((statement_steps(sort_loop merge_parts)+n)*merge_limit)=Some e) in Q;injection Q as <-.
apply merge_loop_work;exact(leaf_budget root start _ _ C).
Qed.
Theorem merge_pass_sound {F} n:merge_pass_quote=Some n ->
@fine_budget F statement_steps (snd left_parts) n.
Proof.
intros Q s r t k M;refine(reached_quote_with_loops (snd left_parts) s _ _ (reached_bal_fixed _ _) _ _ _ Q _ r t k (reached_root _ _) M).
cbn [snd left_parts loop_parts width_parts outer_loops List.nth function_body guestFn_sort_elems body reached_loops List.app].
repeat split;try exact I.
- exact(merge_signed_row (snd left_parts) s).
- exact(copy_signed_row (snd left_parts) s copy_i_parts (or_introl eq_refl)).
- exact(copy_signed_row (snd left_parts) s copy_j_parts (or_intror eq_refl)).
Qed.
Definition merge_pass_price:=21778071765242379273892757087213689503233.
Example merge_pass_checked:merge_pass_quote=Some merge_pass_price.
Proof. vm_compute;reflexivity. Qed.
End Qz6f1.

Module Qz6f2.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz2 Qz27c.
Import Qz6ef Qzba Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Import Qz302.
Lemma small_signed_lt {F} (s:state 64 F) k1 k2 (x y v:word 64):
has_word s k1 x ->has_word s k2 y ->w2n x<INT_MIN 64 ->w2n y<INT_MIN 64 ->
eval s(Cmp Less (Var Local k1)(Var Local k2))=Some(ValWord v) ->v<>n2w 0 ->w2n x<w2n y.
Proof.
intros X Y S T E Nz;cbn [eval] in E;rewrite X,Y in E;cbn [ValWord word_cmp] in E.
rewrite word_lt_Zs in E;unfold Zs in E;destruct(N.leb_spec (INT_MIN 64)(w2n x));[lia|];
destruct(N.leb_spec (INT_MIN 64)(w2n y));[lia|];destruct(Z.ltb_spec (Z.of_N(w2n x))(Z.of_N(w2n y)));[lia|].
injection E as <-;contradiction.
Qed.
End Qz6f2.

Module Qz6f3.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz2 Qz27c.
Import Qz6ef Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Import Qz302.
Import Qz301 Qzba Qz6f1 Qz6f2 Qzbc Qzd2 Qzfe Qz296 Qz7d.
Import Qz11.
Definition swap_work:=match sort_leaf swap_tail with Some cost=>cost|None=>0 end.
Example swap_checked:sort_leaf swap_tail=Some swap_work.
Proof. vm_compute;reflexivity. Qed.
End Qz6f3.

Module Qz6f4.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz2 Qz27c.
Import Qz6ef Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Import Qz302.
Import Qz301 Qzba Qz6f1 Qz6f2 Qzbc Qzd2 Qzfe Qz296 Qz7d.
Import Qz11.
Import Qz6f3 Qz1cc.
Definition sort_fn:=function_body guestFn_sort_elems.
Definition sort_remainder:=match sort_fn with Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ q))))))=>q|_=>Skip end.
Definition width_tail:=Seq(sort_loop width_parts) sort_remainder.
Definition sort_n_budget {F} p cost:=forall (s:state 64 F) n,mapped s ->has_word s(strlit "n") n ->
w2n n<=4294967296 ->work_at s p cost.
Lemma input_decl {F} key sh e p price:key<>strlit "n" ->@sort_n_budget F p price ->
@sort_n_budget F (Dec key sh e p) ((1+operand_steps e)+price).
Proof.
intros Diff P s n M Nn Size r t k E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;apply(P (set_var key v s) n M);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Size].
Qed.







Definition sort_small_guard:=match sort_fn with Seq a _=>a|_=>Skip end.
Definition opt_price (o:option N):=match o with Some n=>n|None=>0 end.


Lemma sort_guard_checked:sort_leaf sort_small_guard=Some(opt_price(sort_leaf sort_small_guard)).
Proof. vm_compute;reflexivity. Qed.
End Qz6f4.

Module Qz6f5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce.
Import Qz236 Qz23b Qzbe.
Import Qz23c Qz8d Qz34 Qz72.
Import Qz23e Qz23d Qz235 Qz23f.
Import Qz1bc.
Import Qz245 Qz277.
Import Qz278 Qz265.
Import Qz27c Qz7e Qz27e Qz27f Qz6e6 Qz27a.
Definition full_root_calc u d w:=framed_quote (state_calls u d w) 3 (function_body guestFn_compute_state_root).
Lemma full_root_budget {F} root (start:state 64 F) u d w n:
reached_budget root start (function_body guestFn_mpt_set) u ->
reached_budget root start (function_body guestFn_mpt_root) d ->
reached_budget root start (function_body guestFn_mpt_from_witness) w ->
full_root_calc u d w=Some n ->reached_budget root start (function_body guestFn_compute_state_root) n.
Proof.
intros U D W Q;refine(reached_framed_quote root start (state_calls u d w) 3 _ _ _ Q).
intros f ps p sh n0 Decl;unfold state_calls;destruct(bool_decide(f=strlit "mpt_set")) eqn:S.
{ apply bool_decide_spec in S;subst;intros [= <-];use_decl Decl "mpt_set" guestFn_mpt_set [(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)] One U. }
destruct(bool_decide(f=strlit "mpt_root")) eqn:T.
{ apply bool_decide_spec in T;subst;intros [= <-];use_decl Decl "mpt_root" guestFn_mpt_root [(strlit "m",One);(strlit "out",One)] One D. }
destruct(bool_decide(f=strlit "mpt_from_witness")) eqn:E.
{ apply bool_decide_spec in E;subst;intros [= <-];use_decl Decl "mpt_from_witness" guestFn_mpt_from_witness [(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)] One W. }
intros V;apply everywhere_reached;exact(root_lookup_sound _ _ _ _ _ Decl V).
Qed.



Definition full_root_price:=29006704011031018528665040110193145794765065317987071726534049814805143798427842450804086466637041602.
End Qz6f5.

Module Qz6f6.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qz6e8 Qz6e3 Qz277 Qz6e2 Qz6e1.
Definition transaction_calls msg incorporation f:=if bool_decide(f=strlit "process_message_call") then Some msg
else if bool_decide(f=strlit "incorporate_tx_into_block") then Some incorporation
else helper_lookup sender_table hash_precompile_table f.
Definition transaction_cost msg inc:=framed_quote(transaction_calls msg inc) 2 tx_body.
Local Opaque guest_table merge_body tx_body helper_lookup sender_table hash_precompile_table function_body framed_quote.
Theorem transaction_cost_sound {F} root (start:state 64 F) msg inc price:
transaction_cost msg inc=Some price ->
reached_budget root start (function_body guestFn_process_message_call) msg ->
reached_budget root start merge_body inc ->reached_budget root start tx_body price.
Proof.
intros Q Msg Build;apply(reached_framed_quote root start (transaction_calls msg inc) 2);[|exact Q].
assert(Helpers:reached_env root start (helper_lookup sender_table hash_precompile_table)).
{ intros f ps p sh n D P;apply everywhere_reached;exact(tx_helpers_sound _ _ _ _ _ D P). }
set(merge_calls:=fun f=>if bool_decide(f=strlit "incorporate_tx_into_block") then Some inc else helper_lookup sender_table hash_precompile_table f).
assert(Merge:reached_env root start merge_calls).
{ unfold merge_calls;refine(reached_override root start _ (strlit "incorporate_tx_into_block") [] merge_body One _ Helpers _ _).
- vm_compute;reflexivity.
- intros n [= <-];exact Build. }
change(reached_env root start (fun f=>if bool_decide(f=strlit "process_message_call") then Some msg else merge_calls f)).
refine(reached_override root start _ (strlit "process_message_call") [(strlit "msg",One)] (function_body guestFn_process_message_call) One _ Merge _ _).
- vm_compute;reflexivity.
- intros n [= <-];exact Msg.
Qed.
End Qz6f6.

Module Qz6f7.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz302 Qz195.
Definition normal_finish {F} p (s:state 64 F):=exists t,evaluate(p,s)=(None,t).
Lemma enter_word_decl {F} key e body (s:state 64 F) w:eval s e=Some(ValWord w) ->
normal_finish body (set_var key (ValWord w)s) ->normal_finish (Dec key One e body) s.
Proof.
intros V (u & B);unfold normal_finish;rewrite evaluate_eqn;cbn [evaluate_body];rewrite V.
match goal with |-context[if ?c then _ else _]=>assert(C:c=true) by (apply bool_decide_spec;reflexivity);rewrite C end;unfold set_var in B;rewrite B;eexists;reflexivity.
Qed.
Lemma skip_prefix {F} p q (s:state 64 F):evaluate(p,s)=(None,s) ->normal_finish q s ->normal_finish(Seq p q)s.
Proof. intros A (u & B);exists u;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma zero_while {F} g p (s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(While g p,s)=(None,s).
Proof. intro G;rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;reflexivity. Qed.
Lemma unclamped_zero {F} key (s:state 64 F) n:
has_word s(strlit "n") n ->has_word s key(n2w 0) ->evaluate(clamp_to_n key,s)=(None,s).
Proof.
intros Nn Zero;rewrite evaluate_eqn;cbn [clamp_to_n evaluate_body eval loc];rewrite Nn,Zero;
cbn [ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64)) with 0;replace (w2n n<?0) with false by(symmetry;apply N.ltb_ge;lia).
rewrite evaluate_eqn;reflexivity.
Qed.
Lemma assign_existing {F} k e (s:state 64 F) old w:has_word s k old ->eval s e=Some(ValWord w) ->
normal_finish(Assign Local k e)s.
Proof.
intros L V;unfold normal_finish;rewrite evaluate_eqn;cbn [evaluate_body];rewrite V.
unfold is_valid_value,lookup_kvar;rewrite L;match goal with |-context[if ?c then _ else _]=>assert(C:c=true) by(apply bool_decide_spec;reflexivity);rewrite C end;eexists;reflexivity.
Qed.
Ltac zero_slot:=unfold has_word in *;cbn [locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;first [assumption|reflexivity].
Lemma copy_guard_zero {F} (s:state 64 F) i j:has_word s i (n2w 0) ->has_word s j (n2w 0) ->
eval s(Cmp Less(Var Local i)(Var Local j))=Some(ValWord(n2w 0)).
Proof. intros A B;cbn [eval];rewrite A,B;reflexivity. Qed.
Lemma merge_guard_zero {F} (s:state 64 F):has_word s(strlit "i")(n2w 0) ->has_word s(strlit "mid")(n2w 0) ->
has_word s(strlit "j")(n2w 0) ->has_word s(strlit "right")(n2w 0) ->eval s(fst merge_parts)=Some(ValWord(n2w 0)).
Proof.
intros A B C D;change(fst merge_parts) with (Op And [Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "i")(loc "mid"));Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "j")(loc "right"))]).
cbn [eval loc extra.OPT_MMAP];rewrite A,B,C,D;reflexivity.
Qed.
Lemma zero_sort_left_finishes {F} (s:state 64 F) n:has_word s(strlit "n") n ->
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "width")(n2w 0) ->normal_finish(snd left_parts)s.
Proof.
intros Nn Left Width;rewrite left_row_shape;unfold add_clamped.
Ltac add_zero:=apply(enter_word_decl _ _ _ _ (n2w 0));[cbn [eval extra.OPT_MMAP];unfold has_word in *;
cbn [locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;repeat match goal with H:FLOOKUP _ _=_ |- _=>rewrite H end;reflexivity|].
add_zero;apply skip_prefix;[eapply (unclamped_zero _ _ n);[zero_slot|zero_slot]|].
add_zero;apply skip_prefix;[eapply (unclamped_zero _ _ n);[zero_slot|zero_slot]|].
lazymatch goal with |-normal_finish _ ?st=>change (normal_finish (Dec(strlit "i") One(loc "left")(Dec(strlit "j") One(loc "mid")(Dec(strlit "k") One(loc "left")
(Seq(sort_loop merge_parts)(Seq(sort_loop copy_i_parts)(Seq(sort_loop copy_j_parts)finish_left)))))) st) end.
do 3 (apply(enter_word_decl _ _ _ _ (n2w 0));[cbn [eval loc];zero_slot|]).
apply skip_prefix;[apply zero_while;apply merge_guard_zero;zero_slot|].
do 2 (apply skip_prefix;[apply zero_while;apply copy_guard_zero;zero_slot|]).
apply(assign_existing _ _ _ (n2w 0)(n2w 0));[zero_slot|cbn [eval loc];zero_slot].
Qed.
End Qz6f7.

Module Qz6f8.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz302 Qz195.
Import Qz6f7.
Lemma clipped_zero n:clipped n (n2w 0)(n2w 0)=n2w 0.
Proof. unfold clipped;rewrite(proj1 WORD_ADD_0);change(w2n(n2w 0:word 64)) with 0;replace(w2n n<?0) with false by(symmetry;apply N.ltb_ge;lia);reflexivity. Qed.
Lemma zero_guard_value {F} (s:state 64 F) n:
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "n") n ->
eval s(fst left_parts)=Some(ValWord(if (n2w 0<n)%w then n2w 1 else n2w 0)).
Proof.
intros L Nn;change(fst left_parts) with (Cmp Less(loc "left")(loc "n"));cbn [eval loc];rewrite L,Nn;reflexivity.
Qed.
Theorem zero_width_timeout {F} (s:state 64 F) n r t:
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "width")(n2w 0) ->has_word s(strlit "n") n ->
(n2w 0<n)%w=true ->evaluate(sort_loop left_parts,s)=(r,t) ->r=Some TimeOut.
Proof.
remember(clock s) as fuel;revert s r t Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s r t -> L Width Nn Pos E;unfold sort_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(zero_guard_value s n L Nn),Pos in E;change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E.
destruct(clock s=?0) eqn:C;[injection E as <- _;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(zero_sort_left_finishes (dec_clock s) n Nn L Width) as (u & B);rewrite B in E.
pose proof(evaluate_clock _ _ _ _ B) as Fuel;change(clock u<=clock s-1) in Fuel.
apply(IH (clock u) ltac:(lia) u r t eq_refl);try assumption.
- pose proof(sort_left_step (dec_clock s) u _ _ _ L Width Nn B) as Next;rewrite !clipped_zero in Next;exact Next.
- exact(kept_word (strlit "width")(snd left_parts)(dec_clock s) u _ eq_refl B Width).
- exact(kept_word (strlit "n")(snd left_parts)(dec_clock s) u _ eq_refl B Nn).
Qed.
End Qz6f8.

Module Qz6f9.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz2 Qz27c.
Import Qz6ef Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Import Qz302.
Import Qz301 Qzba Qz6f1 Qz6f2 Qzbc Qzd2 Qzfe Qz296 Qz7d.
Import Qz6f8.
Definition halfword:N:=9223372036854775808.
Definition full_left_inputs {F} (s:state 64 F) n w l:=
has_word s(strlit "n")n /\has_word s(strlit "width")w /\has_word s(strlit "left")l /\
w2n n<halfword /\0<w2n w<=halfword /\w2n l<=w2n n.
Lemma full_left_advances {F} (s t:state 64 F) n w l bit:
full_left_inputs s n w l ->eval s(fst left_parts)=Some(ValWord bit) ->bit<>n2w 0 ->
evaluate(snd left_parts,dec_clock s)=(None,t) ->exists next,full_left_inputs t n w next /\w2n l<w2n next.
Proof.
intros(Nn & W & L & Size & Width & Range) G Nz Run.
assert(Less:w2n l<w2n n) by(apply(small_signed_lt s _ _ l n bit L Nn);try assumption;change(INT_MIN 64) with halfword;lia).
set(mid:=clipped n l w);set(next:=clipped n mid w).
assert(Mid:w2n mid=N.min(w2n n)(w2n l+w2n w)) by(apply clipped_value;unfold halfword in *;lia).
assert(Next:w2n next=N.min(w2n n)(w2n mid+w2n w)) by(apply clipped_value;unfold halfword in *;lia).
exists next;split;[|lia];unfold full_left_inputs;split;[exact(kept_word (strlit "n")(snd left_parts)(dec_clock s)t n eq_refl Run Nn)|].
split;[exact(kept_word (strlit "width")(snd left_parts)(dec_clock s)t w eq_refl Run W)|].
split;[exact(sort_left_step (dec_clock s)t l w n L W Nn Run)|lia].
Qed.
Definition full_left_work:=row_cost left_parts merge_pass_price halfword.
Lemma full_left_pass {F} (s:state 64 F) n w l:mapped s ->full_left_inputs s n w l ->
work_at s (sort_loop left_parts) full_left_work.
Proof.
intros M H r t k E NT W;set(inv:=fun (st:state 64 F) d=>mapped st /\ exists left,full_left_inputs st n w left /\ d=halfword-w2n left).
eapply N.le_trans with (m:=row_cost left_parts merge_pass_price (halfword-w2n l));[|unfold full_left_work,row_cost;nia].
eapply(ranked_fine_work statement_steps (fst left_parts)(snd left_parts) inv merge_pass_price);
[|split;[exact M|exists l;auto]|exact E|exact NT|exact W].
intros st j bit result u (Map & old & Inputs & ->) G NZ Fuel Run Good.
split.
- intros h Grade;exact(merge_pass_sound merge_pass_price merge_pass_checked (dec_clock st) result u h Map Run Good Grade).
- destruct Inputs as (Nn & Wh & L & Size & Width & Range).
assert(Less:w2n old<w2n n) by(eapply small_signed_lt;[exact L|exact Nn|change(INT_MIN 64) with halfword;lia|change(INT_MIN 64) with halfword;lia|exact G|exact NZ]).
destruct result as [exit|];[destruct exit|];try solve[lia].
+ exfalso;assert(Free:continuing_free(snd left_parts)) by(rewrite left_row_shape;unfold add_clamped;repeat first [apply decl_cont_free|apply seq_cont_free|solve[intros F0;apply while_no_continue]|solve[intros F0;apply no_continue_checked;reflexivity]]).
exact(Free F _ _ Run).
+ destruct(full_left_advances st u n w old bit ltac:(repeat first [assumption|split]) G NZ Run) as (next & Inputs & Grow).
exists(halfword-w2n next);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|exists next;auto]].
Qed.
End Qz6f9.

Module Qz6fa.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz2 Qz27c.
Import Qz6ef Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Import Qz302.
Import Qz301 Qzba Qz6f1 Qz6f2 Qzbc Qzd2 Qzfe Qz296 Qz7d.
Import Qz6f8.
Import Qz6f9 Qz6f3 Qz6f7.
Definition width_word (e:N):word 64:=n2w(2^e).
Lemma width_value e:e<=63 ->0<w2n(width_word e)<=halfword.
Proof.
intro Le;unfold width_word;rewrite w2n_n2w.
assert(B:2^e<=2^63) by(apply N.pow_le_mono_r;lia).
rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^63) with 9223372036854775808 in B;lia).
split;[apply N.neq_0_lt_0,N.pow_nonzero;discriminate|exact B].
Qed.
Lemma next_width_word e:(width_word e*n2w 2)%w=width_word (N.succ e).
Proof. unfold width_word;rewrite N.pow_succ_r' ,N.mul_comm;apply word_mul_n2w. Qed.
Definition full_width_row:=2+(1+(full_left_work+swap_work)).
Lemma power_width_work {F} (s:state 64 F) n e:mapped s ->
has_word s(strlit "width")(width_word e) ->has_word s(strlit "n")n ->w2n n<halfword ->e<=63 ->
work_at s (snd width_parts) full_width_row.
Proof.
intros M Wh Nn Size Exp;rewrite width_row_shape;intros r t k E NT W;
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W);intros v V u o h;injection V as <-.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
apply(seq_after_work st width_prefix swap_tail full_left_work swap_work).
- apply(full_left_pass st n (width_word e)(n2w 0) M);unfold full_left_inputs,has_word,st;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat first [assumption|reflexivity|apply width_value;assumption|apply N.le_0_l|split].
- intros z Run res fin cost;refine(leaf_budget swap_tail z swap_tail swap_work swap_checked z res fin cost (reached_root _ _) _);exact(mapped_preserved _ st _ _ Run M).
Qed.
Lemma width_guard_value {F} (s:state 64 F) n w:
has_word s(strlit "width")w ->has_word s(strlit "n")n ->eval s(fst width_parts)=Some(ValWord(if (w<n)%w then n2w 1 else n2w 0)).
Proof. intros W Nn;change(fst width_parts) with (Cmp Less(loc "width")(loc "n"));cbn [eval loc];rewrite W,Nn;reflexivity. Qed.
Lemma active_zero_width {F} (s t:state 64 F) n bit r:
has_word s(strlit "width")(n2w 0) ->has_word s(strlit "n")n ->
eval s(fst width_parts)=Some(ValWord bit) ->bit<>n2w 0 ->
evaluate(snd width_parts,s)=(r,t) ->r=Some TimeOut.
Proof.
intros W Nn G Nz E;rewrite(width_guard_value s n _ W Nn) in G;destruct((n2w 0<n)%w) eqn:Pos;[|injection G as <-;contradiction].
rewrite width_row_shape in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
match type of E with context[if ?c then _ else _]=>assert(C:c=true) by(apply bool_decide_spec;reflexivity);rewrite C in E end.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
change(set_locals (locals s |+ (strlit "left",ValWord(n2w 0))) s) with st in E.
destruct(evaluate(Seq width_prefix swap_tail,st)) as [res mid] eqn:Seq;injection E as <- _.
rewrite evaluate_eqn in Seq;cbn [evaluate_body] in Seq;rewrite fix_clock_evaluate in Seq.
destruct(evaluate(width_prefix,st)) as [out fin] eqn:Pass.
assert(Stop:out=Some TimeOut).
{ eapply(zero_width_timeout st n out fin);[| | |exact Pos|exact Pass];
unfold st,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
subst;injection Seq as <- _;reflexivity.
Qed.
End Qz6fa.

Module Qz6fb.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz2 Qz27c.
Import Qz6ef Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Import Qz302.
Import Qz301 Qzba Qz6f1 Qz6f2 Qzbc Qzd2 Qzfe Qz296 Qz7d.
Import Qz6f8.
Import Qz6f9 Qz6f3 Qz6f7.
Import Qz6fa Qz11.
Definition whole_width_loop:=row_cost width_parts full_width_row 65.
Theorem nonnegative_width_loop {F} (s:state 64 F) n e:mapped s ->
has_word s(strlit "n") n ->has_word s(strlit "width")(width_word e) ->w2n n<halfword ->e<=64 ->
work_at s(sort_loop width_parts) whole_width_loop.
Proof.
intros M Nn Wh Size Ex r t k E NT W.
set(inv:=fun (st:state 64 F) d=>mapped st /\ has_word st(strlit "n")n /\
exists exp,exp<=64 /\has_word st(strlit "width")(width_word exp) /\d=65-exp).
eapply N.le_trans with (m:=row_cost width_parts full_width_row (65-e));[|unfold whole_width_loop,row_cost;nia].
eapply(ranked_fine_work statement_steps (fst width_parts)(snd width_parts) inv full_width_row);
[|split;[exact M|split;[exact Nn|exists e;auto]]|exact E|exact NT|exact W].
intros st d bit res u (Map & Nslot & exp & Bound & Width & ->) G Nz Fuel Run Good.
destruct(N.eq_dec exp 64) as [->|Ne].
{ change(width_word 64) with (n2w 0:word 64) in Width.
exfalso;apply Good;exact(active_zero_width (dec_clock st) u n bit res Width Nslot G Nz Run). }
split.
- intros h Grade;exact(power_width_work (dec_clock st)n exp Map Width Nslot Size ltac:(lia) res u h Run Good Grade).
- destruct res as [exit|];[destruct exit|];try solve[lia].
+ exfalso;assert(Free:continuing_free(snd width_parts)) by(rewrite width_row_shape;repeat first [apply decl_cont_free|apply seq_cont_free|solve[intros F0;apply while_no_continue]|solve[intros F0;apply no_continue_checked;reflexivity]]).
exact(Free F _ _ Run).
+ exists(65-N.succ exp);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|]].
split;[exact(kept_word (strlit "n")(snd width_parts)(dec_clock st)u n eq_refl Run Nslot)|].
exists(N.succ exp);split;[lia|split;[rewrite <-next_width_word;exact(sort_width_step (dec_clock st) u (width_word exp) Width Run)|reflexivity]].
Qed.
Lemma large_signed_guard n:halfword<=w2n n ->((n2w 1:word 64)<n)%w=false.
Proof.
intro High;rewrite word_lt_Zs;change(Zs(n2w 1:word 64)) with 1%Z;unfold Zs.
destruct(N.leb_spec (INT_MIN 64)(w2n n)) as [On|Off];[|change(INT_MIN 64) with halfword in Off;lia].
apply Z.ltb_ge;pose proof(w2n_lt n);lia.
Qed.
Theorem initial_width_loop {F} (s:state 64 F) n:mapped s ->has_word s(strlit "n")n ->
has_word s(strlit "width")(n2w 1) ->work_at s(sort_loop width_parts)whole_width_loop.
Proof.
intros M Nn Wh;destruct(N.lt_ge_cases (w2n n) halfword) as [Small|Large].
- exact(nonnegative_width_loop s n 0 M Nn Wh Small ltac:(discriminate)).
- intros r t k E NT W;unfold sort_loop in W;rewrite source_work_unfold in W;cbn [work_layer] in W.
unfold enters_loop in W;rewrite(width_guard_value s n _ Wh Nn),(large_signed_guard n Large) in W.
change(Some(statement_steps(sort_loop width_parts)+0)=Some k) in W;injection W as <-;unfold whole_width_loop,row_cost;lia.
Qed.
End Qz6fb.

Module Qz6fc.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Import Qz2 Qz27c.
Import Qz6ef Qz6df Qz7b Qz7e Qz17 Qzc Qz10 Qz265 Qzf.
Import Qz302.
Import Qz301 Qzba Qz6f1 Qz6f2 Qzbc Qzd2 Qzfe Qz296 Qz7d.
Import Qz6f8.
Import Qz6f9 Qz6f3 Qz6f7.
Import Qz6fa Qz11.
Import Qz6fb Qz6f4 Qz1cc.
Lemma width_ready {F} (s:state 64 F):mapped s ->has_word s(strlit "width")(n2w 1) ->
work_at s(sort_loop width_parts) whole_width_loop.
Proof.
intros M Wh;destruct(FLOOKUP(locals s)(strlit "n")) as [v|] eqn:Nn;[destruct v as [a|fs|nm fs];[destruct a as [n];exact(initial_width_loop s n M Nn Wh)| |]|].
all: assert(G:eval s(fst width_parts)=None) by(change(fst width_parts) with (Cmp Less(loc "width")(loc "n"));cbn [eval loc];rewrite Wh,Nn;reflexivity).
all: intros r t k E Nt W;unfold sort_loop in W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W;rewrite G in W;change(Some(statement_steps(sort_loop width_parts)+0)=Some k) in W;injection W as <-;unfold whole_width_loop,row_cost;lia.
Qed.
Definition sort_budget {F} p k:=@fine_budget F statement_steps p k.
Lemma whole_width_start {F}:@sort_budget F (Dec(strlit "width") One(Const(n2w 1)) width_tail)
(2+(1+(whole_width_loop+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as <-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(seq_after_work st (sort_loop width_parts) sort_remainder whole_width_loop 3825909825659).
- apply width_ready;[exact M|unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget sort_remainder u sort_remainder 3825909825659 _ u out fin cost (reached_root _ _) _).
+ vm_compute;reflexivity.
+ exact(mapped_preserved _ st _ _ Run M).
Qed.
Lemma whole_decl {F} key sh e p cost:@sort_budget F p cost ->
@sort_budget F (Dec key sh e p)((1+operand_steps e)+cost).
Proof.
intros P s r t k M E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;exact(P (set_var key v s) o u h M).
Qed.
Lemma whole_bind {F} key sh f args p a b:bal_fixed f=Some a ->@sort_budget F p b ->
@sort_budget F (DecCall key sh f args p)(statement_steps(DecCall key sh f args p)+(a+b)).
Proof.
intros Price P s r t k M;apply(returned_binding_work_at _ _ _ _ _ _ _ s (fun _ _=>True) M).
- intros ps pc rt ls D entry;split;[intros rr tt kk;exact(bal_fixed_sound _ _ _ _ _ D Price entry rr tt kk M)|auto].
- intros u v Map _ rr tt kk;exact(P (set_var key v(set_locals(locals s)u)) rr tt kk Map).
Qed.
Lemma whole_prefix {F} a b k rest:sort_leaf a=Some k ->@sort_budget F b rest ->@sort_budget F (Seq a b)(1+(k+rest)).
Proof.
intros Quote P s r t h M;apply seq_after_work.
- intros rr tt kk;exact(leaf_budget a s a k Quote s rr tt kk (reached_root _ _) M).
- intros u Run rr tt kk;exact(P u rr tt kk (mapped_preserved a s u None Run M)).
Qed.
Definition whole_sort_quote:=normal_quote_using (fun (_:exp 64) (_:prog 64)=>Some((statement_steps(sort_loop width_parts)+full_width_row)*65)) bal_fixed sort_fn.
Definition whole_sort_price:=opt_price whole_sort_quote.
Lemma total_cast {F} p x y:@sort_budget F p x ->x=y ->@sort_budget F p y.
Proof. intros S <-;exact S. Qed.
Theorem whole_sort_sound {F}:@sort_budget F sort_fn whole_sort_price.
Proof.
eapply total_cast.
- unfold sort_fn,function_body;cbn [guestFn_sort_elems body].
eapply whole_prefix;[exact sort_guard_checked|].
eapply whole_bind;[exact (ltac:(vm_compute;reflexivity):bal_fixed(strlit "heap_mark")=Some 2)|].
eapply whole_bind;[exact (ltac:(vm_compute;reflexivity):bal_fixed(strlit "alloc")=Some 84)|].
do 2 eapply whole_decl;exact(@whole_width_start F).
- vm_compute;reflexivity.
Qed.
End Qz6fc.

Module Qz6fd.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import Qz3 Qz5 Qz7e Qz2a4 Qz1ab Qz277 Qz263 Qzce Qz7d Qz72 Qzd6 Qzb.
Open Scope N_scope.
Definition storage_path:=map strlit ["ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage"].
Definition storage_seed:=depth_table |+ (strlit "decode_witness_to_mpt",public_decoder_work).
Definition storage_table:=fold_left add_counted_call storage_path storage_seed.
Definition storage_price_opt:=normal_lookup storage_table(strlit "idx_start_storage").
Definition shared_index_price:=39574808182400116173612634384024733706045890666462087397481211332285.
Local Opaque guest_table depth_table public_decoder_work.
Lemma storage_path_env {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_env root s (normal_lookup storage_table).
Proof.
intro Paid;unfold storage_table;apply(fold_property add_counted_call (fun m=>reached_env root s(normal_lookup m)) (add_counted_reached root s)).
unfold storage_seed;apply(reached_put root s depth_table (strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (function_body guestFn_decode_witness_to_mpt) One public_decoder_work).
- intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q).
- vm_compute;reflexivity.
- exact Paid.
Qed.
Example shared_index_checked:storage_price_opt=Some shared_index_price.
Proof. vm_compute;reflexivity. Qed.
Lemma shared_index_budget {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_idx_start_storage) shared_index_price.
Proof.
intro H;refine(storage_path_env root s H (strlit "idx_start_storage") [(strlit "addr",One);(strlit "key",One)] _ (Comb [One;One;One;One]) _ _ shared_index_checked).
vm_compute;reflexivity.
Qed.
End Qz6fd.

Module Qz6fe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import Qz3 Qz5 Qz7e Qz2a4 Qz1ab Qz277 Qz263 Qzce Qz7d Qz72 Qzd6 Qzb.
Open Scope N_scope.
Import Qzc Qz7c Qz6fd Qz285 Qz289 Qz6e1 Qz294 Qz265 Qzbe Qz17.
Example shared_index_matches:shared_index_price=storage_index_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_lookup function_body storage_index_work builder_table builder_work block_merge_work guest_table incorporation_work.
Lemma witness_builder {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_update_builder_from_tx) builder_work.
Proof.
intro W;apply(@reached_counted_quote F root s builder_calls 2);[|exact checked_builder_work].
intros f ps p sh n D Q;unfold builder_calls in Q;destruct(decide _) as [->|Diff].
- apply (f_equal (fun x:option N=>match x with Some j=>j|None=>0 end)) in Q;cbn beta iota in Q;subst n.
assert(L:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;rewrite <-shared_index_matches;exact(shared_index_budget root s W).
- apply everywhere_reached;exact(builder_table_sound _ _ _ _ _ D Q).
Qed.
Lemma witness_incorporation {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_incorporate_tx_into_block) incorporation_work.
Proof.
intro H;apply (@reached_quote_sound F root s (loop_extra_price statement_steps) (incorporation_calls builder_work block_merge_work));[|apply default_loops|exact checked_incorporation_quote].
intros f ps p sh n L Q;unfold incorporation_calls in Q;destruct(decide _) as [->|other].
- injection Q as <-.
assert(D:FLOOKUP guest_table(strlit "update_builder_from_tx")=Some([],(function_body guestFn_update_builder_from_tx,One))) by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;exact(witness_builder root s H).
- destruct(decide _) as [->|];[injection Q as <-|discriminate].
assert(D:FLOOKUP guest_table(strlit "merge_tx_into_block")=Some([],(function_body guestFn_merge_tx_into_block,One))) by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;apply everywhere_reached,block_merge_budget.
Qed.
End Qz6fe.

Module Qz6ff.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz2f2.
Definition capped_message_price:N:=23893983868788694823764331761306225789522062703017378811469364179338659918696.


Definition capped_tx_price:N:=112052740678870718062193846407235022536971757730758224706204111040471291219442777.
End Qz6ff.
