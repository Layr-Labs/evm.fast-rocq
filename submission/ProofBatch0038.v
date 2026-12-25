From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0004 ProofBatch0007 ProofBatch0037 ProofBatch0010 ProofBatch0006 ProofBatch0011 ProofBatch0009 ProofBatch0012 ProofBatch0001 ProofBatch0005 ProofBatch0008 ProofBatch0025 ProofBatch0029 ProofBatch0024 ProofBatch0014 ProofBatch0023 ProofBatch0036 ProofBatch0028 ProofBatch0027 ProofBatch0021 ProofBatch0032 ProofBatch0022 ProofBatch0034 ProofBatch0016 ProofBatch0013 ProofBatch0031 ProofBatch0020 ProofBatch0026 ProofBatch0033 ProofBatch0035.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.

Module Qz580.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz53c Qz53b Qzfd Qz42.
Import Qz578.
Import Qz579.
Import Qz57a Qz150 Qz535 Qz549.
Import alignment.
Import Qz57b Qz57f Qz57e Qzea.
Lemma aligned_copy_operands dst src:both_aligned dst src ->aligned 3 dst /\aligned 3 src.
Proof.
unfold both_aligned;rewrite WORD_RIGHT_AND_OVER_OR;intro H;destruct(word_or_zero _ _ H) as (L & R).
assert(A:forall x:word 64,word_and x(n2w 7)=n2w 0 ->aligned 3 x).
{ intros x E;apply aligned_iff;change(w2n x mod 8=0);unfold word_and in E;
change(w2n(n2w 7:word 64)) with (N.ones 3) in E;rewrite N.land_ones in E;apply(f_equal w2n) in E;rewrite w2n_n2w in E;
change((w2n x mod 8) mod dimword 64=0) in E;rewrite N.mod_small in E;[exact E|pose proof(N.mod_lt(w2n x)8 ltac:(discriminate));change(dimword 64) with 18446744073709551616;lia]. }
split;auto.
Qed.
Theorem memcpy_contents {F} (s t:state 64 F) dst src size ret:
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "n")(n2w size) ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Qz53c.copy_prefix s t dst src size.
Proof.
intros Fit D S Sep DB SB Len Run;destruct(decide(both_aligned dst src)) as [Align|Mis].
2:{ exact(unaligned_memcpy_contents s t dst src size ret Mis ltac:(lia) D S Sep DB SB Len Run). }
destruct(aligned_copy_operands _ _ Align) as (AD & AS).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & last & [= <-] & R & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
set(loop:=fun n d=>While(chunk_guard(strlit "i")(strlit "n")d true)(word_copy_block n 0 d)).
change(evaluate(Seq(If memcpy_alignment (Seq(loop 4%nat 32)(loop 1%nat 8))panLang.Skip)memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(DE:has_word entry(strlit "dst")dst) by(apply bind_other;[discriminate|exact DB]).
assert(SE:has_word entry(strlit "src")src) by(apply bind_other;[discriminate|exact SB]).
assert(C:cursor entry(strlit "i")(strlit "n")0 size) by(split;[apply bind_same|apply bind_other;[discriminate|exact Len]]).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in R;cbn [evaluate_body] in R;
rewrite(memcpy_alignment_eval _ _ _ DE SE) in R.
assert(Z:bool_decide(both_aligned dst src)=true) by(apply bool_decide_spec;exact Align);rewrite Z in R.
cbn [ValWord] in R;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in R;cbn iota in R.
destruct(evaluate(Seq(loop 4%nat 32)(loop 1%nat 8),entry)) as [[res|] u] eqn:W.
- injection R as -> _;destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (word_copy_block 4 0 32) eq_refl) W) as (m & _ & Bad);exfalso;exact(copy_loop_no_return _ (word_copy_block 1 0 8) eq_refl _ _ _ Bad).
- destruct(seq_done _ _ _ _ W) as (v & Big & Small).
destruct(word_loop_contents s entry v dst src size 0 4 32 eq_refl ltac:(lia) AD AS Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (N.le_0_l _) C DE SE (copy_prefix_empty _ _ _) Big)
as (i & I & Bound & _ & Ci & Di & Si & Pi).
destruct(word_loop_contents s v u dst src size i 1 8 eq_refl ltac:(lia) AD AS ltac:(lia) D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl I Bound Ci Di Si Pi Small)
as (j & _ & J & _ & Cj & Dj & Sj & Pj).
exact(returning_byte_copy s u last dst src size j ret ltac:(lia) D S Sep J Cj Dj Sj Pj R).
Qed.
End Qz580.

Module Qz581.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfd Qz9d Qzc Qz10 Qz84 Qzcb Qz147 Qz152 Qz14a Qz153 Qz8c Qzd4.
Import Qz156 Qz580 Qz53c Qz535 Qz549.
Lemma copy_call_contents {F} (s t:state 64 F) de se len dst src size:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/ w2n src+size<=w2n dst) ->
evaluate(copy_call de se len,s)=(None,t) ->Qz53c.copy_prefix s t dst src size.
Proof.
intros C D S Len Fit DR SR Sep E;unfold copy_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite D,S,Len in E;cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite C,(proj2 scan_code_lookup) in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in E end.
destruct (evaluate(function_body guestFn_memcpy,entry)) as [[r|] u] eqn:R;try discriminate E;destruct r;try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(memcpy_contents entry u dst src size _ Fit DR SR Sep eq_refl eq_refl eq_refl R).
Qed.
Definition slot_address keys (idx:word 64) stride:=byte_offset keys(w2n idx*stride).
Theorem leaf_copy_contents {F} (s t:state 64 F) tab keys idx stride size key:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
memaddrs s(tab+n2w 32)%w ->gas_cell s tab 32=Word keys ->
has_word s(strlit "n")idx ->has_word s(strlit "stride")(n2w stride) ->has_word s(strlit "klen")(n2w size) ->
size+32<dimword 64 ->w2n(slot_address keys idx stride)+size<=dimword 64 ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
evaluate(leaf_copy,s)=(None,t) ->Qz53c.copy_prefix s t (slot_address keys idx stride)key size.
Proof.
intros C T K Dom H I Str L Fit DR SR Sep Run;eapply(copy_call_contents s t leaf_copy_dest (Var Local(strlit "key"))(Var Local(strlit "klen")) (slot_address keys idx stride) key size C);[|exact K|exact L|exact Fit|exact DR|exact SR|exact Sep|exact Run].
unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ T Dom H),I,Str.
change(Some(ValWord(keys+(idx*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys idx stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n idx) at 1;rewrite word_mul_n2w;reflexivity.
Qed.
End Qz581.

Module Qz582.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.




Import Qz54a Qz572 Qz577 Qz581 Qz549.
Definition routed_index {F} (s:state 64 F) tab nodes order root size current cap live tag stored:=
indexed_rollback_table s tab nodes order root(n2w size)current cap live tag /\
partitioned_keys s nodes live tag stored(n2w(size*8)) /\shared_key_prefix s nodes live tag stored(n2w(size*8)).
End Qz582.

Module Qz583.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qz18b Qz18c Qz184 Qz159 Qz3 Qzd4 Qz8c Qz1 Qz14a Qz14e Qz150 Qz67 Qz50 Qz40 Qz4d Qz152.
Open Scope N_scope.
Local Opaque evaluate.

Definition existing_value_address : exp 64 :=
Op Add [table_arg 40;Panop Mul [Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].

Lemma update_existing_header {F} (s t:state 64 F) tab nodes order cap idx value ret :
array_ranges tab nodes order cap -> w2n idx<=cap ->
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros (Low & Room & End) Id Nodes Leaf V Run.
change (evaluate(Seq (Store existing_value_address (Var Local(strlit "value")))
(panLang.Return (panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;
destruct (_<=?_) in Done;[injection Done as _ <-|discriminate Done].
assert (A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx (n2w 8)))).
{ unfold existing_value_address.
cbn [eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
assert (B:w2n tab+88<=w2n(node_field_word nodes idx (n2w 8))).
{ rewrite (bounded_node_field _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact Id|reflexivity]. } exact (proj2(header_frame_store _ _ _ _ _ _ _ A V B Write)).
Qed.
End Qz583.

Module Qz584.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz18b Qz18c Qz184 Qz159 Qz3 Qzd4 Qz8c Qz1 Qz14a Qz14e Qz150 Qz67 Qz50 Qz40 Qz4d Qz152.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz583 Qz16d Qz151.
Lemma update_existing_footprint {F} (s t:state 64 F) nodes idx value ret :
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\forall p,p<>node_field_word nodes idx(n2w 8) ->memory t p=memory s p.
Proof.
intros Nodes Leaf V Run.
change (evaluate(Seq (Store existing_value_address (Var Local(strlit "value")))
(panLang.Return (panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;
destruct (_<=?_) in Done;[injection Done as _ <-|discriminate Done].
assert (A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx (n2w 8)))).
{ unfold existing_value_address.
cbn [eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
split;[exact(proj1(evaluate_invariants _ _ _ _ Write))|exact(store_scalar_other _ _ _ _ _ _ A V Write)].
Qed.

Theorem update_existing_ordered {F} (s t:state 64 F) tab nodes order cap idx value ret bits (live:word 64->Prop) tag :
array_ranges tab nodes order cap -> w2n idx<=cap -> (forall i,live i ->w2n i<=cap) ->
tag idx=bits ->ordered_nodes s nodes bits live tag ->
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->ordered_nodes t nodes bits live tag.
Proof.
intros (Low & Room & End) Ix Bound Leaf Order Nodes Binding Value Run.
destruct(update_existing_footprint _ _ _ _ _ _ Nodes Binding Value Run) as (Dom & Mem).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by (pose proof(w2n_lt order);lia).
assert(Keep:forall i off w,live i ->off<32 ->(i<>idx \/ off<>8) ->
valid_field s nodes i off w -> valid_field t nodes i off w).
{ intros i off w Alive Small Dist [V D];unfold valid_field,node_link in *;rewrite Dom;split;[|exact D].
rewrite Mem;[exact V|]. intro Eq;apply(f_equal w2n) in Eq.
assert(O:w2n(n2w off:word 64)=off) by (rewrite w2n_n2w;apply N.mod_small;change (dimword 64) with 18446744073709551616;lia).
rewrite (bounded_node_field nodes i (n2w off) cap Fit (Bound i Alive) ltac:(rewrite O;exact Small)),
(bounded_node_field nodes idx (n2w 8) cap Fit Ix ltac:(reflexivity)),O in Eq.
change(w2n(n2w 8:word 64)) with 8 in Eq.
assert(Ei:w2n i=w2n idx) by lia. apply (f_equal (@n2w 64)) in Ei;rewrite !n2w_w2n in Ei;subst idx;destruct Dist as [Ne|Ne];[contradiction|apply Ne;lia]. }
intros i Alive;destruct(Order i Alive) as (V & Width & Edges).
split.
- apply (Keep i 24 (tag i) Alive);[reflexivity|right;discriminate|exact V].
- split;[exact Width|].
intros Internal;destruct(Edges Internal) as (l & h & VL & VH & Links).
exists l,h;split;[apply (Keep i 8 l Alive ltac:(reflexivity));[left;intro E;subst i;exact(Internal Leaf)|exact VL]|].
split;[apply (Keep i 16 h Alive ltac:(reflexivity));[right;discriminate|exact VH]|exact Links].
Qed.
End Qz584.

Module Qz585.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151.
Import Qz54c Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.




Import Qz54a Qz572 Qz577 Qz581 Qz549.
Import Qz54d Qz51e.
Section Transport.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(nodes relocated bits:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Hypothesis tree:ordered_nodes s nodes bits live tag.
Definition link_frame:=forall i (side:bool),live i ->tag i<>bits ->
node_word t relocated i(if side then 16 else 8)=node_word s nodes i(if side then 16 else 8).
Lemma internal_child_live i (side:bool):live i ->tag i<>bits ->live(node_word s nodes i(if side then 16 else 8)).
Proof.
intros L N;destruct(tree i L) as (_ & _ & Edges);destruct(Edges N) as (l & h & Lf & Hf & LL & LH & _).
destruct side;[rewrite(link_value _ _ _ _ _ (proj1 Hf))|rewrite(link_value _ _ _ _ _ (proj1 Lf))];assumption.
Qed.
Lemma transport_descendant i j:link_frame ->below t relocated tag bits i j ->live i ->
live j /\below s nodes tag bits i j.
Proof.
intros Same Path;induction Path as [v|v side c leaf Internal Edge Rest IH];intro Live.
- split;[exact Live|apply below_self].
- rewrite(Same v side Live Internal) in Edge;subst c.
destruct(IH(internal_child_live v side Live Internal)) as (End & Old).
split;[exact End|eapply below_child;[exact Internal|reflexivity|exact Old]].
Qed.
Theorem transport_key_invariants stored new_stored:link_frame ->
(forall leaf q,live leaf ->tag leaf=bits ->w2n q<w2n bits ->key_bit t(new_stored leaf)q=key_bit s(stored leaf)q) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
partitioned_keys t relocated live tag new_stored bits /\shared_key_prefix t relocated live tag new_stored bits.
Proof.
intros Same Keys Part Prefix;split.
- intros i side leaf Live Internal Leaf Path.
rewrite(Same i side Live Internal) in Path.
destruct(transport_descendant _ _ Same Path (internal_child_live i side Live Internal)) as (Valid & Old).
destruct(tree i Live) as (_ & Bound & _).
assert(Strict:w2n(tag i)<w2n bits) by(destruct(N.eq_dec(w2n(tag i))(w2n bits));[exfalso;apply Internal;apply word_eq_w2n;assumption|lia]).
rewrite(Keys leaf (tag i) Valid Leaf Strict);exact(Part i side leaf Live Internal Leaf Old).
- intros i x y Live X Y PX PY q Q.
destruct(transport_descendant _ _ Same PX Live) as (LX & AX);destruct(transport_descendant _ _ Same PY Live) as (LY & AY).
pose proof(proj1(proj2(tree i Live))) as Bound;rewrite(Keys x q LX X ltac:(lia)),(Keys y q LY Y ltac:(lia)).
exact(Prefix i x y Live X Y AX AY q Q).
Qed.
End Transport.
End Qz585.

Module Qz586.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503 Qz151 Qz506.
Import Qz52e Qz52d.
Import alignment.
Import Qz521 Qz581 Qz53c Qz535.
Theorem leaf_record_keeps_key_array {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "klen")bytes ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 24 pos ->leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
forall a,w2n tab+88<=w2n a ->w2n a<w2n nodes ->loaded_byte t a=loaded_byte s a.
Proof.
intros Layout BI BP T I K V Ns Count Ord Run a Low High.
pose proof(leaf_after_copy_other _ _ _ _ _ _ _ _ _ _ _ Layout BI BP T I K V Ns Count Ord Run) as Keep.
destruct Layout as (_ & Room & Limit);pose proof(w2n_lt order) as OF.
assert(Lane:w2n(byte_align a)=w2n a/8*8) by(unfold byte_align;rewrite w2n_align;reflexivity).
assert(Stay:memory t(byte_align a)=memory s(byte_align a)).
{ apply Keep.
- intros (off & In & Eq);cbn [List.In] in In;assert(B:w2n(n2w off:word 64)<32)
by(repeat destruct In as [<-|In];try contradiction;reflexivity).
apply(f_equal w2n) in Eq;rewrite(bounded_node_field nodes idx _ cap ltac:(lia) BI B) in Eq;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Limit BP) in Eq;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite(frame_slot_offset tab 24 ltac:(pose proof(w2n_lt a);lia)) in Eq;lia. }
destruct(evaluate_invariants _ _ _ _ Run) as (Domain & _ & Endian & _).
unfold loaded_byte,mem_load_byte;rewrite Stay,Domain,Endian;reflexivity.
Qed.
End Qz586.

Module Qz587.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503 Qz151 Qz506.
Import Qz52e Qz52d.
Import Qz53c Qz581 Qz586 Qz535.
Theorem constructed_leaf_keys {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
(forall j,j<size ->loaded_byte t(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j)) /\
(forall a,w2n keys<=w2n a ->w2n a<w2n nodes ->(forall j,j<size ->a<>byte_offset(slot_address keys idx stride)j) ->loaded_byte t a=loaded_byte s a).
Proof.
intros Code T I K SR Sep V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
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
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Addr:w2n(slot_address keys idx stride)=w2n keys+w2n idx*stride)
by(unfold slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);lia).
assert(Key2:has_word two(strlit "key")key) by(repeat(apply bind_other;[discriminate|]);exact K).
destruct(leaf_copy_contents two u tab keys idx stride size key Code T2 Key2 (proj1 Key)(proj2 Key) I2
(bind_same _ _ _) K2 Small ltac:(rewrite Addr;pose proof(w2n_lt nodes);lia) SR Sep Copy) as (Copied & Rest).
pose proof(leaf_record_keeps_key_array u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes)(Slots 24 _ ltac:(lia) Count)(Slots 48 _ ltac:(lia) Ord) Stores) as Preserve.
split.
- intros j J;set(a:=byte_offset(slot_address keys idx stride)j).
assert(Where:w2n a=w2n keys+w2n idx*stride+j) by(unfold a;rewrite byte_offset_value,Addr;pose proof(w2n_lt nodes);lia).
change(loaded_byte fin a=loaded_byte two(byte_offset key j));rewrite Preserve by lia;exact(Copied j J).
- intros a Lo Hi Outside;change(loaded_byte fin a=loaded_byte two a);rewrite Preserve by lia;exact(Rest a Outside).
Qed.
End Qz587.

Module Qz588.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503 Qz151 Qz506.
Import Qz52e Qz52d.
Import Qz53c Qz581 Qz586 Qz535.
Import Qz587 Qz549.
Lemma slot_lane_value keys idx stride j:
w2n keys+w2n idx*stride+j<dimword 64 ->
w2n(byte_offset(slot_address keys idx stride)j)=w2n keys+w2n idx*stride+j.
Proof.
intros Fit;unfold slot_address;assert(B:w2n(byte_offset keys(w2n idx*stride))=w2n keys+w2n idx*stride) by(apply byte_offset_value;lia).
rewrite byte_offset_value,B;lia.
Qed.
Theorem constructed_leaf_bits {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "key")key ->
w2n key+size<=dimword 64 ->(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->leaf_array_layout s tab idx size stride keys nodes order pos cap ->
size<=stride ->evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->
key_bit t(slot_address keys idx stride)bit=key_bit s key bit /\
forall old,old<>idx ->w2n keys+w2n old*stride+size<=w2n nodes ->
key_bit t(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit.
Proof.
intros Code T I K SR Sep V Layout Width Run bit Small.
destruct(constructed_leaf_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ Code T I K SR Sep V Layout Run) as (Copy & Other).
destruct Layout as (_ & _ & _ & Header & Room & _);pose proof(w2n_lt nodes) as End.
set(j:=w2n bit/8);assert(J:j<size) by(unfold j;apply N.div_lt_upper_bound;lia).
unfold key_bit;fold j;change (slot_address keys idx stride+n2w j)%w with (byte_offset(slot_address keys idx stride)j);rewrite(Copy j J);split;[reflexivity|].
intros old Diff OldRoom;set(a:=byte_offset(slot_address keys old stride)j).
change(loaded_byte t(slot_address keys old stride+n2w j)%w) with (loaded_byte t a);change(loaded_byte s(slot_address keys old stride+n2w j)%w) with (loaded_byte s a).
assert(A:w2n a=w2n keys+w2n old*stride+j) by(unfold a;apply slot_lane_value;lia).
rewrite Other;try lia;[reflexivity|].
intros k Bound Eq;apply(f_equal w2n) in Eq;rewrite A,slot_lane_value in Eq by lia.
assert(Ne:w2n old<>w2n idx) by(intro E;apply Diff;apply word_eq_w2n;exact E).
destruct(N.lt_ge_cases(w2n old)(w2n idx));nia.
Qed.
End Qz588.

Module Qz589.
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
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qz526 Qz521 Qz51e Qz508.
Import Qz18c Qz527 Qz584 Qz583 Qz18b Qz152.
Lemma update_existing_indexed {F} (s t:state 64 F) tab nodes order root bytes count cap live tag idx value ret :
indexed_rollback_table s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
indexed_rollback_table t tab nodes order root bytes count cap live tag.
Proof.
intros (R & Cap & Len & Count & Ns & Ord & Root & (Tree & Live & B & Parents) & Order) Li Tag T I V Run.
pose proof(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns)) as Read.
pose proof(update_existing_ordered s t tab nodes order cap idx value ret _ live tag R (B _ Li) B Tag Tree Read I V Run) as NewTree.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as (Dom & Mem).
destruct(update_existing_header s t tab nodes order cap idx value ret R (B _ Li) Read I V Run) as (_ & Header).
assert(Slot:forall off w,off<88 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w)
by(intros off w Small [D Old];split;[rewrite Dom;exact D|rewrite Header by exact Small;exact Old]).
pose proof R as (Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(A:w2n(node_field_word nodes idx(n2w 8))=w2n nodes+w2n idx*32+8)
by(exact(bounded_node_field nodes idx(n2w 8) cap Fit (B _ Li) ltac:(reflexivity))).
assert(Field:forall i off,live i ->off<32 ->off<>8 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off Valid Small Different;unfold node_word;rewrite Mem;[reflexivity|].
intro Eq;apply(f_equal w2n) in Eq.
assert(O:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia).
rewrite A,(bounded_node_field nodes i (n2w off) cap Fit (B _ Valid) ltac:(rewrite O;exact Small)),O in Eq;lia. }
split;[exact R|split;[exact Cap|]];do 5 (split;[apply Slot;[reflexivity|assumption]|]).
split.
- split;[exact NewTree|split;[exact Live|split;[exact B|]]].
intros i Valid Leaf;destruct(Parents i Valid Leaf) as (Position & Parent).
rewrite (Field i 16 Valid ltac:(reflexivity) ltac:(discriminate)),(Field i 0 Valid ltac:(reflexivity) ltac:(discriminate)).
split;[exact Position|];intro Diff;destruct(Parent Diff) as (VParent & Internal & G).
cbv zeta;rewrite (Field _ 0 VParent ltac:(reflexivity) ltac:(discriminate));auto.
- intros j Below;destruct(Order j Below) as (i & Entry & Valid);exists i;split;[|exact Valid].
rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n) in Eq.
rewrite(order_slot_unsigned order j cap OR ltac:(lia)),A in Eq;pose proof(B _ Li);lia.
Qed.
End Qz589.

Module Qz58a.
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
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qz526 Qz521 Qz51e Qz508.
Import Qz18c Qz527 Qz584 Qz583 Qz18b Qz152.
Import alignment.
Import Qz585 Qz582 Qz577 Qz572 Qz549 Qz536 Qz581 Qz53c Qz588 Qz589 Qz52c.
Theorem update_existing_routed {F} (s t:state 64 F) tab keys nodes order root size stride count cap live tag idx value ret:
let stored:=fun i=>slot_address keys i stride in
routed_index s tab nodes order root size count cap live tag stored ->
w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->
live idx ->tag idx=n2w(size*8) ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order root size count cap live tag stored.
Proof.
intros stored (Index & Part & Prefix) Low Room Size Live Leaf T I V Run.
assert(Cast:(n2w size*n2w 8)%w=(n2w(size*8):word 64)) by apply word_mul_n2w.
split;[apply(update_existing_indexed s t tab nodes order root(n2w size)count cap live tag idx value ret Index Live);[rewrite Cast;exact Leaf|exact T|exact I|exact V|exact Run]|].
destruct Index as (Ranges & Cap & Len & Count & Ns & Ord & Root & (Tree & Valid & Bounds & Parents) & Order).
rewrite Cast in Tree;pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) as Read.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as (_ & Mem).
apply(transport_key_invariants s t nodes nodes(n2w(size*8))live tag Tree stored stored);[| |exact Part|exact Prefix].
- intros i side Li Ne;unfold node_word;rewrite Mem;[reflexivity|intro Eq].
destruct(node_address_unique nodes order cap i idx (if side then 16 else 8) 8 (proj1(proj2 Ranges))
(Bounds _ Li)(Bounds _ Live) ltac:(destruct side;reflexivity) eq_refl Eq) as (ID & _);subst i;contradiction.
- intros leaf q Lf End Q;set(j:=w2n q/8);assert(J:j<size).
{ unfold j;apply N.Div0.div_lt_upper_bound;assert(B:w2n(n2w(size*8):word 64)<=size*8) by(rewrite w2n_n2w;apply N.Div0.mod_le);lia. }
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run);apply Mem.
refine(proj2(key_byte_away tab nodes order cap (byte_offset(stored leaf)j) Ranges _ _) idx 8 (Bounds _ Live) ltac:(lia)).
all:assert(Prod:w2n leaf*stride<=cap*stride) by(apply N.mul_le_mono_r;exact(Bounds _ Lf));
unfold stored;rewrite slot_lane_value by(pose proof(w2n_lt nodes);nia);nia.
Qed.
End Qz58a.

Module Qz58b.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f.
Import Qz53d Qz18a Qz151.

Import Qz540.
Import Qz18b Qz181 Qz17f Qz182 Qz34 Qz14b Qz25 Qz54 Qz42.
Import Qz548 Qz541 Qz53a Qz546.
Lemma strict_difference_continuation {F} (s t:state 64 F) tail a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->size*8<dimword 64 ->different_keys s a b size ->
evaluate(first_difference_call tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8 /\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin.
Proof.
intros M B A Len Fit D Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite B,A,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations) in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct D as (j & x & y & Small & X & Y & Diff).
destruct(first_diff_strict entry z b a j size y x val (proj1 M) eq_refl eq_refl eq_refl Small Fit Y X ltac:(congruence) Call) as (d & -> & Width).
pose proof(@read_only_observation F _ (fun w=>w) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_htab_first_diff) eq_refl entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s)) by(apply recover_clock;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite <-Eq;auto.
Qed.
End Qz58b.

Module Qz58c.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f.
Import Qz53d Qz18a Qz151.

Import Qz540.
Import Qz18b Qz181 Qz17f Qz182 Qz34 Qz14b Qz25 Qz54 Qz42.
Import Qz584 Qz583 Qz18c.
Import Qz527 Qz589.
Import Qz58b Qz548 Qz546 Qz541.
Theorem compared_access_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin,w2n d<size*8 /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M B A Len Width E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(new_key_insertion,pre)=(Some(panSem.Return ret),u)) in Tail.
assert(Key:eval pre existing_key_address=Some(ValWord a)) by(unfold pre,existing_key_address in *;cbn [eval extra.OPT_MMAP set_clock set_var set_locals locals] in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:has_word pre(strlit "key")b) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply bind_other;[discriminate|exact B]).
assert(Lp:has_word pre(strlit "klen")(n2w size)) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply bind_other;[discriminate|exact Len]).
pose proof(rejected_access_key entry z a b size M eq_refl eq_refl eq_refl Width Call) as D.
destruct(strict_difference_continuation pre u (insertion_setup insertion_allocations) a b size ret M Bp Key Lp
ltac:(destruct Width as [->| ->];reflexivity) (different_keys_frame pre entry _ _ _ eq_refl D) Tail) as (d & g & fin & Small & Run & Fr).
right;exists(clock cont),g,d,fin;auto.
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence|auto].
Qed.
End Qz58c.

Module Qz58d.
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
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.

Import Qz524 Qz18c Qz151.
Import Qz527 Qz51e.
Import Qz514.
Theorem singleton_indexed {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap ->ready_singleton s tab keys nodes order (n2w 0) (n2w 1) size stride cap ->
indexed_rollback_table s tab nodes order (n2w 1) (n2w size) (n2w 1) cap (fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Ix ((R & _ & _ & _ & _ & Len & _ & _ & Ns & Count & Ord) & _ & Root & Tree & Entry & Back).
split;[exact R|split;[exact Ix|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
- split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;exact Ix|]]].
intros i -> _;split;[unfold node_word,node_link in *;rewrite Back;apply N.le_0_l|contradiction].
- intros j Small;change(w2n j<1) in Small;assert(E:w2n j=0) by lia.
replace j with (n2w 0:word 64) by(rewrite <-(n2w_w2n j),E;reflexivity).
exists(n2w 1);auto.
Qed.
End Qz58d.

Module Qz58e.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz151 Qz152 Qz32 Qz14e Qz150 Qz2d Qz14f Qzf Qz12f Qz80 Qz0.
Import Qz180 Qzf0.

Import Qz53d.
Import Qz557.
Import Qz56f Qz570 Qz51e Qz549.
Import Qz571.
Import Qz572 Qz54d.
Lemma leaf_has_no_descendants {F} (s:state 64 F) nodes tag bits i j:
tag i=bits ->below s nodes tag bits i j ->i=j.
Proof. intros End Path;inversion Path;subst;congruence. Qed.
Theorem singleton_key_partition {F} (s:state 64 F) nodes bits root stored:
partitioned_keys s nodes (fun i=>i=root)(fun _=>bits) stored bits.
Proof. intros i side leaf _ Internal;contradiction. Qed.
End Qz58e.

Module Qz58f.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz151 Qz152 Qz32 Qz14e Qz150 Qz2d Qz14f Qzf Qz12f Qz80 Qz0.
Import Qz180 Qzf0.

Import Qz53d.
Import Qz557.
Import Qz56f Qz570 Qz51e Qz549.
Import Qz571.
Import Qz572 Qz54d.
Import Qz58e Qz577.
Theorem singleton_shared_prefix {F} (s:state 64 F) nodes bits root stored:
shared_key_prefix s nodes (fun i=>i=root)(fun _=>bits) stored bits.
Proof.
intros i x y _ _ _ X Y q _;pose proof(leaf_has_no_descendants _ _ _ _ _ _ eq_refl X);
pose proof(leaf_has_no_descendants _ _ _ _ _ _ eq_refl Y);congruence.
Qed.
End Qz58f.

Module Qz590.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.
Import Qz58c Qz589 Qz58d Qz18c Qz17f.
Import Qz582 Qz54a Qz58e Qz58f Qz572 Qz577 Qz581 Qz549.


Lemma routed_index_frame {F} (s t:state 64 F) tab nodes order root size count cap live tag stored:
state_frame t=state_frame s ->routed_index s tab nodes order root size count cap live tag stored ->
routed_index t tab nodes order root size count cap live tag stored.
Proof.
intros Frame H;change(routed_index(state_frame t)tab nodes order root size count cap live tag stored);rewrite Frame;exact H.
Qed.
End Qz590.

Module Qz591.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz151 Qz152 Qz32 Qz14e Qz150 Qz2d Qz14f Qzf Qz12f Qz80 Qz0.
Import Qz180 Qzf0.

Import Qz51a.
Import Qz549 Qz56e Qz524 Qz51e.
Import Qz56f.
Import Qz14a Qz18a Qz158 Qz8f Qz4d Qz184.
Theorem lookup_routed_result {F} (s t:state 64 F) tab bytes nodes root live tag key ret :
has_word s(strlit "key")key ->
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ lookup_path (lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=(bytes*n2w 8)%w) root i.
Proof.
intros Key T [D0 H0] [D40 H40] [D56 H56] O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read;
rewrite (header_read_at s tab 0 bytes T D0 H0) in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & mid & Read & Tail & ->).
change(eval one (table_arg 40)=Some ptr) in Read;rewrite (header_read_at one tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]) D40 H40) in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes) one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & fin & Read & Run & ->).
change(eval two (table_arg 56)=Some i) in Read;rewrite (header_read_at two tab 56 root ltac:(repeat(apply bind_other;[discriminate|]);exact T) D56 H56) in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root) two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as (u & Loop & End).
destruct(routed_walk entry u nodes (bytes*n2w 8)%w live tag key root (lookup_next s nodes key tag) O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live ltac:(repeat(apply bind_other;[discriminate|]);exact Key) eq_refl Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz591.

Module Qz592.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151.
Import Qz54c Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.




Import Qz54a Qz572 Qz577 Qz581 Qz549.
Import Qz54d Qz51e.
Import Qz585.
Definition split_key_facts {F} (s:state 64 F) nodes bits live tag stored n witness d (side:bool):=
below s nodes tag bits n witness /\tag witness=bits /\
partitioned_keys s nodes live tag stored bits /\shared_key_prefix s nodes live tag stored bits /\
forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side).
Definition staged_key_facts {F} (s:state 64 F) nodes bits live tag stored n witness d nl key side:=
split_key_facts s nodes bits live tag stored n witness d side /\key_bit s key d=Some side /\
key_bit s(stored nl)d=Some side /\forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q.
Theorem move_split_key_facts {F G} (s:state 64 F)(t:state 64 G) nodes relocated bits live tag stored copied n witness d side:
ordered_nodes s nodes bits live tag ->ordered_nodes t relocated bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t nodes relocated bits live tag ->
(forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(copied i)q=key_bit s(stored i)q) ->
split_key_facts s nodes bits live tag stored n witness d side ->
split_key_facts t relocated bits live tag copied n witness d side.
Proof.
intros Old New Sub Small Links Keys (Path & Leaf & Part & Prefix & Opp).
assert(Back:link_frame t s relocated nodes bits live tag) by(intros i b V I;symmetry;exact(Links i b V I)).
destruct(transport_descendant t s relocated nodes bits live tag New n witness Back Path Sub) as (_ & Located).
destruct(transport_key_invariants s t nodes relocated bits live tag Old stored copied Links Keys Part Prefix) as (P & C).
split;[exact Located|split;[exact Leaf|split;[exact P|split;[exact C|]]]].
intros x X Desc;destruct(transport_descendant s t nodes relocated bits live tag Old n x Links Desc Sub) as (Valid & Before).
rewrite(Keys x d Valid X Small);exact(Opp x X Before).
Qed.
End Qz592.

Module Qz593.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.

Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz16d.
Import Qz151 Qz184 Qz500.
Lemma free_arm_head {F} (s t:state 64 F) tab nodes free successor ret :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "f") free ->
leaf_table_slot s tab 40 nodes -> valid_field s nodes free 0 successor ->
evaluate(free_arm,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ gas_cell t tab 72=panSem.Word successor.
Proof.
intros C T Fv [D N] [Link Valid] E;split;[exact(globals_check_sound _ copy_globals_env free_arm eq_refl s t _ C E)|].
destruct(returned_decl _ _ _ _ _ _ _ E) as (ns & u & ReadNodes & Run & ->).
change(eval s (table_arg 40)=Some ns) in ReadNodes;rewrite (header_read_at _ _ _ _ T D N) in ReadNodes;injection ReadNodes as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & Read & Writes & ->).
change(eval one (panLang.Load One (node_field_address (strlit "f") (n2w 0)))=Some v) in Read.
rewrite (node_read one nodes free 0 (strlit "f") successor (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact Fv]) Link Valid) in Read;injection Read as <-.
set(two:=set_var (strlit "nf") (ValWord successor) one) in *.
assert(T2:has_word two (strlit "t") tab) by (repeat(apply bind_other;[discriminate|]);exact T).
destruct(return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
destruct(stored_word two z _ (Var Local(strlit "nf")) _ successor (increment_eval two _ tab (n2w 72) T2) (bind_same _ _ _) Put) as (_ & Slot & _).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval _ _) in End;try discriminate End;destruct(_<=?_) in End;[injection End as _ <-;exact Slot|discriminate End].
Qed.
Lemma allocate_free_node_head {F} (s t:state 64 F) tab nodes free successor ret :
code s=guest_table -> leaf_table_slot s tab 40 nodes -> valid_field s nodes free 0 successor ->
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 72)%w -> gas_cell s tab 72=panSem.Word free ->
free<>n2w 0 -> evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ gas_cell t tab 72=panSem.Word successor.
Proof.
intros C Ns Link T Dom Cell Nonzero Run;rewrite new_node_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (w & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Dom Cell) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord free) s) in *.
assert (Fv:has_word one (strlit "f") free) by apply bind_same.
assert (G:eval one free_node_test=Some(ValWord(n2w 1))).
{ cbn [free_node_test eval];rewrite Fv;cbn [ValWord word_cmp].
destruct(bool_decide (free=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
destruct(evaluate(free_arm,one)) as [[r|] endst] eqn:E;[injection Body as -> <-|exact(False_ind _ (free_arm_exits _ _ E))].
exact(free_arm_head one endst tab nodes free successor ret C ltac:(apply bind_other;[discriminate|exact T]) Fv Ns Link E).
Qed.
End Qz593.

Module Qz594.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz504 Qz50f.
Import Qz151 Qz593 Qz500 Qz550.
Theorem initialize_internal_effect {F} (s t:state 64 F) tab nodes idx bit ret:
has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->leaf_table_slot s tab 40 nodes ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes idx(n2w k))) /\
forall a,memory t a=initialized_word internal_fields nodes idx bit a(memory s a).
Proof.
intros T I Bit [D Ns] Tail;destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->).
change(eval s(table_arg 40)=Some v) in Get;rewrite(header_read_at _ _ _ _ T D Ns) in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Dom:forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes idx(n2w k))).
{ intros k In;exact(initialize_node_domains internal_fields stores last nodes idx bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Bit]) Init k In). }
destruct(initialize_node_contents internal_fields stores last nodes idx bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Bit]) Init) as (-> & Mem);auto.
Qed.
End Qz594.

Module Qz595.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz504 Qz50f.
Import Qz510 Qz52c Qz521 Qz505.
Import Qz594 Qz52d.
Theorem initialize_internal_frame {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
has_word s(strlit "n")next ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 40 nodes ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_link t nodes next 24 bit /\
(forall off,off<64 ->gas_cell t tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros Layout Next I T Bit Ns Run;pose proof Layout as (Lo & NR & OR).
destruct(initialize_internal_effect s t tab nodes next bit ret T I Bit Ns Run) as (Id & Dom & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~internal_cells nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,initialized_word_elsewhere by exact Out;reflexivity. }
split;[exact Id|split;[unfold node_link;rewrite Mem,checked_internal_field by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(offset_equal tab off 64 ltac:(change(off<18446744073709551616);lia) ltac:(reflexivity))) in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32) by(cbn [List.In] in In;lia).
exact(header_outside_nodes tab nodes cap next (n2w k) off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia]) ltac:(lia) Eq).
- split.
+ intros i off Ix Diff O;apply Keep.
* intro Eq;apply (header_outside_nodes tab nodes cap i (n2w off) 64 Sep Ix ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia]) ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(node_address_unique nodes order cap i next off k NR Ix Next O ltac:(cbn [List.In] in In;lia) Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ OR J) in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64)) with 64 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k Layout Next Next J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
Qed.
End Qz595.

Module Qz596.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz502 Qz56c Qz594 Qz595.
Definition initialized_split {F} (s:state 64 F) tab keys nodes ord root size stride pos ni nl n p d cap live tag :=
leaf_array_layout s tab ni size stride keys nodes ord(pos+n2w 1)%w cap /\
staged_leaf_index s tab nodes ord root(n2w size)pos nl cap live tag /\
insertion_parent live tag(recorded_edge s nodes)root d p n /\ valid_field s nodes ni 24 d /\
memaddrs s(node_field_word nodes ni(n2w 8)) /\memaddrs s(node_field_word nodes ni(n2w 16)).
Theorem initialized_split_after_alloc {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag ret:
leaf_array_layout s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->
has_word s(strlit "n")ni ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\initialized_split t tab keys nodes order root size stride pos ni nl n p d cap live tag.
Proof.
intros Layout (Root & Tree & TL & Back & Entries) Par Fresh Dist BL Id T Bit Run.
pose proof Layout as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_effect s t tab nodes ni d ret T Id Bit Ns Run) as (_ & D & _).
destruct(initialize_internal_frame s t tab nodes order ni cap d ret Ranges BI Id T Bit Ns Run) as (V & Internal & Header & Other & Order).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
split;[exact V|split;[exact(leaf_layout_transfer s t _ _ _ _ _ _ _ _ _ Dom Header Layout)|]].
pose proof Tree as (_ & _ & B & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off L Small;apply Other;[exact(B i L)|intro Eq;apply Fresh;rewrite <-Eq;exact L|exact Small]. }
split.
- split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|rewrite Header by lia;exact Cell]|split].
+ apply(rollback_tree_transfer s t nodes nodes root _ cap live tag Tree);intros i off L Small;split;[exact(Field i off L Small)|rewrite Dom;auto].
+ split;[destruct TL as (Val & M);split;[unfold node_link;rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact M]|].
split;[unfold node_link;rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;destruct(Entries j J) as (i & E & Valid);exists i;split;[rewrite(Order j ltac:(lia));exact E|exact Valid].
- split.
+ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge.
+ split;[split;[exact Internal|rewrite Dom;apply D;cbn;auto]|split;rewrite Dom;apply D;cbn;auto].
Qed.
End Qz596.

Module Qz597.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz52f Qz52d.
Import alignment.
Import Qz588 Qz530 Qz53c Qz581 Qz535 Qz549.
Theorem unused_leaf_bits {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret :
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->key_bit t(slot_address keys next stride)bit=key_bit s key bit /\
forall old,old<>next ->w2n old<=cap ->key_bit t(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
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
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:has_word pre(strlit "key")key) by(apply bind_other;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->loaded_byte pre a=loaded_byte s a).
{ intros a Safe;change(loaded_byte z a=loaded_byte entry a);unfold loaded_byte,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node) as (Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(constructed_leaf_bits pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(bind_same _ _ _) Kp SR Sep Vp (next_leaf_layout _ _ _ _ _ _ _ _ _ _ LayoutP Ix) Width Tail bit B) as (New & Prior).
set(j:=w2n bit/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(key_bit fin(slot_address keys next stride)bit=key_bit s key bit);rewrite New;unfold key_bit;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes) by nia.
change(key_bit fin(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold key_bit;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j) by(unfold a;apply slot_lane_value;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 64)%w) in Eq;rewrite(frame_slot_offset tab 64 ltac:(pose proof(w2n_lt keys);lia)) in Eq;lia.
Qed.
End Qz597.

Module Qz598.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533.
Import Qz549 Qz535.
Import Qz183 Qz150 Qz56d Qz55a Qz505 Qz512.
Definition orient_children:=site [right_seq;right_seq;right_seq;left_seq] relink_fields.
Definition orientation_test:=match orient_children with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Lemma orientation_eval {F} (s:state 64 F) key d:has_word s(strlit "key")key ->has_word s(strlit "d")d ->
eval s orientation_test=option_map(fun bit:bool=>ValWord(if bit then (n2w 0:word 64) else n2w 1))(key_bit s key d).
Proof.
intros K D;set(u:=set_var(strlit "b")(ValWord d)s).
pose proof(key_go_left_eval u key d ltac:(apply bind_other;[discriminate|exact K]) (bind_same _ _ _)) as Old.
change(key_bit u key d) with (key_bit s key d) in Old;rewrite <-Old.
let guard:=eval cbv [orientation_test orient_children site relink_fields insertion_relink insertion_internal insertion_allocations function_body guestFn_htab_set panLang.body] in orientation_test in change orientation_test with guard.
cbn [key_go_left key_probe branch_index within_byte eval extra.OPT_MMAP].
assert(K':has_word u(strlit "key")key) by(apply bind_other;[discriminate|exact K]).
assert(B':has_word u(strlit "b")d) by apply bind_same.
rewrite K,D,K',B';reflexivity.
Qed.
Import Qz14e Qz50 Qz511 Qz5 Qz151.
Definition child_store off key:=Store (node_field_address(strlit "ni")(n2w off))(Var Local key).
Lemma store_two_children {F} (s t:state 64 F) nodes ni l h kl kh:
node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16) ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s kl l ->has_word s kh h ->
evaluate(Seq(child_store 8 kl)(child_store 16 kh),s)=(None,t) ->
node_link t nodes ni 8 l /\node_link t nodes ni 16 h.
Proof.
intros Apart B I L H Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(child_store 8 kl,s)) as [[r|] u] eqn:First;[discriminate Run|].
destruct(stored_word s u _ (Var Local kl) _ _ (node_field_eval s _ _ _ _ B I) L First) as (_ & Hit & _).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Loc.
assert(Keep:forall k v,has_word s k v ->has_word u k v) by(unfold has_word;intros;rewrite Loc;assumption).
destruct(stored_word u t _ (Var Local kh) _ _ (node_field_eval u _ _ _ _ (Keep _ _ B)(Keep _ _ I)) (Keep _ _ H) Run)
as (_ & High & Other);split;[unfold node_link;rewrite Other by exact Apart;exact Hit|exact High].
Qed.
Theorem oriented_child_links {F} (s t:state 64 F) nodes ni nl n key d:
node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16) ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->
has_word s(strlit "key")key ->has_word s(strlit "d")d ->evaluate(orient_children,s)=(None,t) ->
exists side:bool,key_bit s key d=Some side /\
node_link t nodes ni 8 (if side then n else nl) /\node_link t nodes ni 16 (if side then nl else n).
Proof.
intros Apart B I L N K D Run.
change(evaluate(If orientation_test (Seq(child_store 8(strlit "nl"))(child_store 16(strlit "n")))
(Seq(child_store 8(strlit "n"))(child_store 16(strlit "nl"))),s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(orientation_eval s key d K D) in Run.
destruct(key_bit s key d) as [[|]|];[exists true|exists false|discriminate Run];split;try reflexivity.
- exact(store_two_children _ _ _ _ _ _ _ _ Apart B I N L Run).
- exact(store_two_children _ _ _ _ _ _ _ _ Apart B I L N Run).
Qed.
End Qz598.

Module Qz599.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz511 Qz505.
Import Qz55a Qz512 Qz52c.
Import Qz598 Qz54e Qzdf.
Definition parent_stores:=sequence_prefix 3 relink_fields.
Lemma expose_orientation {F} (s t:state 64 F) ret:
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists u v,evaluate(parent_stores,s)=(None,u) /\evaluate(orient_children,u)=(None,v) /\
evaluate(publish_choice,v)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite <-(cut_sequence 3 relink_fields s) in Run.
destruct(seq_return_after parent_stores (Seq orient_children publish_choice) s t ret
(all_returns_sound(fun _=>false)(fun _=>False) ltac:(intros;discriminate)parent_stores eq_refl) Run) as (u & Prep & Next).
destruct(seq_return_after orient_children publish_choice u t ret
(all_returns_sound(fun _=>false)(fun _=>False) ltac:(intros;discriminate)orient_children eq_refl) Next) as (v & Orient & End).
exists u,v;auto.
Qed.
Theorem parent_stores_frame {F} (s t:state 64 F) tab nodes ni nl n p:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(parent_stores,s)=(None,t) ->locals t=locals s /\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(firstn 3(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(firstn 3 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(firstn 3(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [firstn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [firstn List.In];tauto]].
}
destruct(scalar_writes_sound parent_stores (firstn 3 relink_write_terms) eq_refl s t _ _ Facts Run) as (Mem & Loc);auto.
Qed.
Theorem publication_frame {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(publish_choice,s)=(Some(panSem.Return ret),t) ->(forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(skipn 7(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(skipn 7 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(skipn 7(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [skipn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [skipn List.In];tauto]].
}
destruct(scalar_writes_sound publish_choice (skipn 7 relink_write_terms) eq_refl s t _ _ Facts Run) as (Mem & Loc);exact Mem.
Qed.
End Qz599.

Module Qz59a.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz511 Qz505.
Import Qz55a Qz512 Qz52c.
Import Qz598 Qz54e Qzdf.
Import alignment.
Import Qz599 Qz598 Qz535 Qz549 Qz42.
Definition split_byte_cell (key d:word 64):=byte_align(key+n2w(w2n d/8))%w.
Theorem oriented_relink_fields {F} (s t:state 64 F) tab nodes order cap ni nl n p key d ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->split_byte_cell key d<>node_field_word nodes j (n2w 0)) ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists side:bool,key_bit s key d=Some side /\node_link t nodes ni 8(if side then n else nl) /\node_link t nodes ni 16(if side then nl else n).
Proof.
intros (Hdr & Room & Lim) BI BP Diff Away T Ns I L N P K D Run.
destruct(expose_orientation _ _ _ Run) as (u & v & Prep & Written & Pub).
destruct(parent_stores_frame _ _ _ _ _ _ _ _ T Ns I L N P Prep) as (Loc & Frame).
assert(B:forall k w,has_word s k w ->has_word u k w) by(unfold has_word;intros;rewrite Loc;assumption).
assert(Same:memory u(split_byte_cell key d)=memory s(split_byte_cell key d)).
{ destruct(Frame(split_byte_cell key d)) as [Eq|(w & Val & In)];[exact Eq|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;
apply(f_equal fst) in Eq;cbn [fst] in Eq;match type of Eq with node_field_word _ ?j _=_=>apply(Away j);[auto|symmetry;exact Eq] end. }
assert(Bit:key_bit u key d=key_bit s key d).
{ unfold key_bit,loaded_byte,mem_load_byte;fold(split_byte_cell key d);rewrite Same.
destruct(evaluate_invariants _ _ _ _ Prep) as (Dom & _ & End & _);rewrite Dom,End;reflexivity. }
assert(Apart:node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16))
by(intro Eq;destruct(node_address_unique nodes order cap ni ni 8 16 Room BI BI eq_refl eq_refl Eq);discriminate).
destruct(oriented_child_links _ _ _ _ _ _ _ _ Apart (B _ _ Ns)(B _ _ I)(B _ _ L)(B _ _ N)(B _ _ K)(B _ _ D) Written)
as (side & Selected & Left & Right).
assert(Keep:forall k w,framed k orient_children=true ->has_word s k w ->has_word v k w).
{ intros k w Safe Val;unfold has_word;rewrite(framed_sound _ _ Safe _ _ _ Written Logic.I);apply B;exact Val. }
pose proof(publication_frame _ _ _ _ _ _ _ _ _ (Keep _ _ eq_refl T)(Keep _ _ eq_refl Ns)(Keep _ _ eq_refl I)
(Keep _ _ eq_refl L)(Keep _ _ eq_refl N)(Keep _ _ eq_refl P) Pub) as Last.
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Stable:forall off,off=8 \/off=16 ->memory t(node_field_word nodes ni(n2w off))=memory v(node_field_word nodes ni(n2w off))).
{ intros off Bound;destruct(Last(node_field_word nodes ni(n2w off))) as [Eq|(w & Val & In)];[exact Eq|exfalso].
unfold relink_word_pairs in In;cbn [skipn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
- apply(header_outside_nodes tab nodes cap ni(n2w off)56 Sep BI);[destruct Bound as [->| ->];reflexivity|reflexivity|exact Eq].
- destruct(node_address_unique nodes order cap p ni 8 off Room BP BI eq_refl ltac:(lia) Eq);congruence.
- destruct(node_address_unique nodes order cap p ni 16 off Room BP BI eq_refl ltac:(lia) Eq);congruence. }
exists side;rewrite <-Bit;split;[exact Selected|unfold node_link;rewrite !Stable by auto;auto].
Qed.
End Qz59a.

Module Qz59b.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151.
Import Qz54c Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.




Import Qz54a Qz577 Qz581 Qz549.
Import Qz54d Qz51e.
Import Qz554 Qz572.
Definition splice_projection ni nl n witness (i:word 64):=
if decide(i=ni) then n else if decide(i=nl) then witness else i.
Lemma child_path_compose field tag bits i j k:
child_path field tag bits i j ->child_path field tag bits j k ->child_path field tag bits i k.
Proof. intros A;induction A;intro B;[exact B|eapply below_child;[eassumption|eassumption|apply IHA;exact B]]. Qed.
Section Projection.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Lemma project_old i:live i ->proj i=i.
Proof. intros V;unfold proj,splice_projection;repeat destruct(decide _);subst;intuition. Qed.
Lemma project_internal:proj ni=n.
Proof. unfold proj,splice_projection;destruct(decide _);congruence. Qed.
Lemma project_leaf:proj nl=witness.
Proof. unfold proj,splice_projection;repeat destruct(decide _);congruence. Qed.
Lemma tag_before i:live i ->post i=tag i.
Proof. intros V;unfold post,inserted_tag;repeat destruct(decide _);subst;intuition. Qed.
Lemma child_tag_increases {H} (u:state 64 H) arr limit valid disc i (b:bool):
ordered_nodes u arr limit valid disc ->valid i ->disc i<>limit ->
let c:=node_word u arr i(if b then 16 else 8) in valid c /\w2n(disc i)<w2n(disc c).
Proof.
intros O V N;destruct(O i V) as (_ & _ & E);destruct(E N) as (l & h & EL & EH & VL & VH & LL & LH).
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _ (proj1 EH))|rewrite(link_value _ _ _ _ _ (proj1 EL))];auto.
Qed.
Theorem project_spliced_path i j:below t nodes post bits i j ->inserted_live live ni nl i ->
inserted_live live ni nl j /\below s old tag bits(proj i)(proj j) /\(live i ->j=nl ->w2n(tag i)<w2n d).
Proof.
intro Path;induction Path as [v|v b c leaf Internal Edge Rest IH].
- intro V;split;[exact V|split;[apply below_self|intros L ->;contradiction]].
- intro V;pose proof(child_tag_increases t nodes bits _ post v b newtree V Internal) as (CV & Rise);rewrite Edge in CV,Rise.
destruct(IH CV) as (End & Project & Rank);split;[exact End|].
destruct V as [Old|[Eq|Eq]].
+ assert(N:tag v<>bits) by(rewrite <-(tag_before v Old);exact Internal).
pose proof(child_tag_increases s old bits live tag v b tree Old N) as (LC & OC).
destruct(edges v b Old N) as [Same|(New & From)].
* rewrite <-Edge,Same in Project,Rank;rewrite(project_old _ LC) in Project.
split;[rewrite(project_old _ Old);eapply below_child;[exact N|reflexivity|exact Project]|intros _ Last;specialize(Rank LC Last);lia].
* rewrite <-Edge,New,project_internal in Project;split.
-- rewrite(project_old _ Old);eapply below_child;[exact N|exact From|exact Project].
-- intros _ _;rewrite <-Edge,New,(tag_before _ Old) in Rise;unfold post,inserted_tag in Rise;destruct(decide(ni=ni));[exact Rise|congruence].
+ subst v;split;[rewrite project_internal|intros L;contradiction].
destruct(split_edge b) as [E|E];rewrite <-Edge,E in Project.
* rewrite(project_old _ sub) in Project;exact Project.
* rewrite project_leaf in Project;eapply child_path_compose;[exact located|exact Project].
+ subst v;exfalso;apply Internal;unfold post,inserted_tag;repeat destruct(decide _);congruence.
Qed.
End Projection.
End Qz59b.

Module Qz59c.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151.
Import Qz54c Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.




Import Qz54a Qz577 Qz581 Qz549.
Import Qz54d Qz51e.
Import Qz554 Qz572.
Import Qz59b.
Section Partitions.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:shared_key_prefix s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->key_bit t(new_stored x)q=key_bit s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->key_bit t(new_stored nl)q=key_bit s(stored witness)q.
Let image_path:=project_spliced_path s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges split_edge.
Variable side:bool.
Hypothesis partition:partitioned_keys s old live tag stored bits.
Hypothesis new_bit:key_bit t(new_stored nl)d=Some side.
Hypothesis opposing:forall x,tag x=bits ->below s old tag bits n x ->key_bit s(stored x)d=Some(negb side).
Hypothesis orient:forall b:bool,node_word t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n).
Lemma terminal_path_eq field disc (limit i j:word 64):disc i=limit ->child_path field disc limit i j ->j=i.
Proof. intros Leaf Path;inversion Path;congruence. Qed.
Theorem spliced_key_partition:partitioned_keys t nodes(inserted_live live ni nl)post new_stored bits.
Proof.
intros i b x V Internal Leaf Path.
pose proof(child_tag_increases t nodes bits _ post i b newtree V Internal) as (LC & Rise).
set(c:=node_word t nodes i(if b then 16 else 8)) in *.
destruct(image_path c x Path LC) as (LX & AX & RX).
assert(Tni:post ni=d) by(unfold post,inserted_tag;destruct(decide _);congruence).
assert(Tnl:post nl=bits) by(unfold post,inserted_tag;repeat destruct(decide _);congruence).
assert(Pni:proj ni=n) by exact(project_internal ni nl n witness).
assert(Pnl:proj nl=witness) by(unfold proj,splice_projection;repeat destruct(decide _);congruence).
assert(TO:forall j,live j ->post j=tag j) by exact(tag_before old bits ni nl n witness d live tag fresh free).
assert(PO:forall j,live j ->proj j=j) by exact(project_old old ni nl n witness live fresh free).
change(below s old tag bits(proj c)(proj x)) in AX.
destruct V as [Old|[->| ->]].
- rewrite(TO i Old) in Internal,Rise|-*.
pose proof(child_tag_increases s old bits live tag i b tree Old Internal) as (CO & Inc).
assert(Port:proj c=node_word s old i(if b then 16 else 8)).
{ destruct(edges i b Old Internal) as [Same|(New & From)];[fold c in Same|fold c in New].
- rewrite Same;apply PO;exact CO.
- rewrite New,Pni;congruence. }
rewrite Port in AX.
pose proof(proj1(proj2(newtree c LC))) as Limit.
assert(Rank:x=nl ->w2n(tag i)<w2n d).
{ intro Last;assert(Full:below t nodes post bits i nl) by(rewrite <-Last;eapply below_child;[rewrite(TO i Old);exact Internal|reflexivity|exact Path]).
exact(proj2(proj2(image_path i nl Full (or_introl Old))) Old eq_refl). }
destruct LX as [L|[->| ->]].
+ rewrite(TO x L) in Leaf;rewrite(PO x L) in AX;rewrite(old_key x (tag i) L Leaf ltac:(lia));exact(partition i b x Old Internal Leaf AX).
+ rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia.
+ rewrite Pnl in AX;rewrite(new_key _ (Rank eq_refl));exact(partition i b witness Old Internal witness_leaf AX).
- rewrite Tni;assert(C:c=(if Bool.eqb b side then nl else n)) by apply orient.
destruct(Bool.eqb b side) eqn:Test.
+ apply Bool.eqb_prop in Test;subst b;rewrite C in Path.
assert(X:x=nl) by(exact(terminal_path_eq _ _ _ _ _ Tnl Path));subst x;exact new_bit.
+ assert(B:b=negb side) by(destruct b,side;cbn in *;try reflexivity;discriminate).
assert(X:x<>nl) by(intro E;rewrite C in RX;specialize(RX sub E);lia).
destruct LX as [L|[E|E]];[|subst x;rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia|contradiction].
rewrite(TO x L) in Leaf;rewrite C,(PO n sub),(PO x L) in AX;pose proof(proj1(proj2(tree n sub))) as Limit.
rewrite(old_key x d L Leaf ltac:(lia)),B;exact(opposing x Leaf AX).
- contradiction.
Qed.
End Partitions.
End Qz59c.

Module Qz59d.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151.
Import Qz54c Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.




Import Qz54a Qz577 Qz581 Qz549.
Import Qz54d Qz51e.
Import Qz554 Qz572.
Import Qz59b.
Section Prefix.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:shared_key_prefix s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->key_bit t(new_stored x)q=key_bit s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->key_bit t(new_stored nl)q=key_bit s(stored witness)q.
Let image_path:=project_spliced_path s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges split_edge.
Lemma projected_key x q:inserted_live live ni nl x ->post x=bits ->w2n q<w2n bits ->(x=nl ->w2n q<w2n d) ->
tag(proj x)=bits /\key_bit t(new_stored x)q=key_bit s(stored(proj x))q.
Proof.
intros [V|[->| ->]] Leaf Small Limit.
- assert(P:proj x=x) by(apply(project_old old ni nl n witness live fresh free);assumption).
assert(T:post x=tag x) by(apply(tag_before old bits ni nl n witness d live tag fresh free);assumption).
rewrite P;rewrite T in Leaf;split;[exact Leaf|apply old_key;assumption].
- pose proof(proj1(proj2(tree n sub))) as N;unfold post,inserted_tag in Leaf;destruct(decide(ni=ni));[rewrite Leaf in cut;lia|contradiction].
- assert(P:proj nl=witness) by(unfold proj,splice_projection;repeat destruct(decide _);congruence).
rewrite P;split;[exact witness_leaf|apply new_key;apply Limit;reflexivity].
Qed.
Theorem spliced_shared_prefix:shared_key_prefix t nodes(inserted_live live ni nl)post new_stored bits.
Proof.
intros i x y V X Y PX PY q Q.
destruct(image_path i x PX V) as (LX & AX & RX);destruct(image_path i y PY V) as (LY & AY & RY).
pose proof(proj1(proj2(newtree i V))) as Bound.
destruct V as [Old|[->| ->]].
- assert(T:post i=tag i) by(apply(tag_before old bits ni nl n witness d live tag fresh free);assumption).
rewrite T in Q;assert(P:proj i=i) by(apply(project_old old ni nl n witness live fresh free);assumption).
change(below s old tag bits(proj i)(proj x)) in AX;change(below s old tag bits(proj i)(proj y)) in AY;rewrite P in AX,AY.
destruct(projected_key x q LX X ltac:(rewrite T in Bound;lia) ltac:(intros E;specialize(RX Old E);lia)) as (TX & KX).
destruct(projected_key y q LY Y ltac:(rewrite T in Bound;lia) ltac:(intros E;specialize(RY Old E);lia)) as (TY & KY).
rewrite KX,KY;exact(old_prefix i (proj x)(proj y) Old TX TY AX AY q Q).
- assert(T:post ni=d) by(unfold post,inserted_tag;destruct(decide _);congruence).
rewrite T in Q,Bound;change(below s old tag bits(proj ni)(proj x)) in AX;change(below s old tag bits(proj ni)(proj y)) in AY;
assert(P:proj ni=n) by(unfold proj,splice_projection;destruct(decide _);congruence);rewrite P in AX,AY.
destruct(projected_key x q LX X ltac:(lia) ltac:(auto)) as (TX & KX);destruct(projected_key y q LY Y ltac:(lia) ltac:(auto)) as (TY & KY).
rewrite KX,KY;apply(old_prefix n (proj x)(proj y) sub TX TY AX AY q);lia.
- assert(T:post nl=bits) by(unfold post,inserted_tag;repeat destruct(decide _);congruence).
assert(Same:forall z,below t nodes post bits nl z ->z=nl) by(intros z Path;inversion Path;subst;congruence).
rewrite(Same x PX),(Same y PY);reflexivity.
Qed.
End Prefix.
End Qz59d.

Module Qz59e.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz51e.
Import Qz54c Qz54e.
Import Qz553 Qz55e Qz55c Qz54d Qz559 Qz151.
Theorem exact_splice_edges {F} (s t:state 64 F) tab nodes order cap ni nl n p bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ordered_nodes s nodes bits live tag ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->~live ni ->
(live p ->recorded_edge s nodes p n) ->has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s nodes i off in let next:=node_word t nodes i off in next=c \/(next=ni /\c=n).
Proof.
intros Range BI BL BN BP Tree Bound NZ Fresh Parent T Read I L N P Run i b Live Internal.
destruct(Tree i Live) as (_ & _ & Children);destruct(Children Internal) as (l & h & Left & Right & _).
assert(O:forall off c,(off=8 \/off=16) ->valid_field s nodes i off c ->
node_word t nodes i off=c \/(node_word t nodes i off=ni /\ c=n)).
{ intros off c Port V;destruct(N.eq_dec(w2n i)(w2n p)) as [E|Other].
- assert(Eq:i=p) by(apply word_eq_w2n;exact E);subst i.
destruct(insertion_parent_edges s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(intros Eq;apply Fresh;rewrite <-Eq;exact Live)
(NZ p Live) T Read I L N P Left Run) as (_ & Written).
specialize(Written off Port);destruct(decide(off=publish_offset l n)) as [Hit|Miss].
+ right;split;[apply(link_value _ _ _ _ _ Written)|].
destruct(Parent Live) as [EL|EH];unfold publish_offset in Hit;
destruct(decide(l=n)) as [Same|Diff];subst off;unfold valid_field,node_link in *;intuition congruence.
+ left;apply(link_value _ _ _ _ _);unfold node_link;rewrite Written;exact(proj1 V).
- destruct(old_splice_edge s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP (Bound i Live) ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact Live) Port V T Read I L N P Run) as [Same|(Eq & _)].
+ left;exact(link_value _ _ _ _ _ (proj1 Same)).
+ contradiction Other;rewrite Eq;reflexivity. }
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _ (proj1 Right));apply O;[auto|exact Right]|rewrite(link_value _ _ _ _ _ (proj1 Left));apply O;[auto|exact Left]].
Qed.
End Qz59e.

Module Qz59f.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz511 Qz505.
Import Qz55a Qz512 Qz52c.
Import Qz598 Qz54e Qzdf.
Import alignment.
Import Qz599 Qz598 Qz535 Qz549 Qz42.
Import Qz59a.
Theorem oriented_insertion_relink {F} (s t:state 64 F) tab nodes order cap ni nl n p key d ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->split_byte_cell key d<>node_field_word nodes j (n2w 0)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
exists side:bool,key_bit s key d=Some side /\node_link t nodes ni 8(if side then n else nl) /\node_link t nodes ni 16(if side then nl else n).
Proof.
intros Range BI BP Fresh Away T Read I L N P K D Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
exact(oriented_relink_fields mid t tab nodes order cap ni nl n p key d ret Range BI BP Fresh Away
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact L])
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P])
ltac:(apply bind_other;[discriminate|exact K]) ltac:(apply bind_other;[discriminate|exact D]) Run).
Qed.
End Qz59f.

Module Qz5a0.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151.
Import Qz54c Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.




Import Qz54a Qz577 Qz581 Qz549.
Import Qz54d Qz51e.
Import Qz554 Qz572.
Import Qz59b.
Import Qz59c Qz59d Qz559 Qz59e Qz59a Qz59f Qz536 Qz53c.
Theorem relink_preserves_key_routing {F} (s t:state 64 F) tab nodes ord cap bits ni nl n p witness d key live tag stored side ret:
let post:=inserted_tag tag ni nl d bits in
ordered_nodes s nodes bits live tag ->ordered_nodes t nodes bits(inserted_live live ni nl)post ->
~live ni ->~live nl ->ni<>nl ->ni<>p ->live n ->below s nodes tag bits n witness ->tag witness=bits ->w2n d<w2n(tag n) ->
(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->(live p ->recorded_edge s nodes p n) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
array_ranges tab nodes ord cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
away_from_links tab nodes cap(split_byte_cell key d) ->
(forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
partitioned_keys t nodes(inserted_live live ni nl)post stored bits /\shared_key_prefix t nodes(inserted_live live ni nl)post stored bits.
Proof.
intros post Tree New Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Parent Part Prefix Query NewBit Earlier Opp Range BI BL BP Away Safe T Read I L N P K D Run.
pose proof(Bounds n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as Limit.
pose proof(exact_splice_edges s t tab nodes ord cap ni nl n p bits live tag ret Range BI BL BN BP Tree Bounds NZ Fresh Parent T Read I L N P Run) as Edges.
destruct(oriented_insertion_relink s t tab nodes ord cap ni nl n p key d ret Range BI BP NP
ltac:(intros j Cases;apply(proj2 Away j 0);[destruct Cases as [->|[->| ->]];assumption|reflexivity])
T Read I L N P K D Run) as (b & Val & Left & Right);rewrite Query in Val;injection Val as <-.
assert(Orient:forall b:bool,node_word t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n)).
{ intros b;destruct b,side;cbn;apply link_value;assumption. }
assert(Split:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl).
{ intro b;cbn zeta;rewrite Orient;destruct(Bool.eqb b side);auto. }
assert(Keep:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;unfold key_bit;rewrite(relink_bytes s t tab nodes cap ni nl n p ret BI BL BN BP T Read I L N P Run _ (Safe i q B Q));reflexivity. }
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q) by(intros;apply Keep;auto).
assert(NewPrefix:forall q,w2n q<w2n d ->key_bit t(stored nl)q=key_bit s(stored witness)q) by(intros q Q;rewrite Keep by lia;auto).
split.
- exact(spliced_key_partition s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Cut Leaf Old NewPrefix side Part ltac:(rewrite Keep by lia;exact NewBit) Opp Orient).
- exact(spliced_shared_prefix s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Prefix Cut Leaf Old NewPrefix).
Qed.
End Qz5a0.

Module Qz5a1.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.
Import Qz189 Qz597 Qz188 Qz50f Qz551 Qz59a Qz54b Qz5a0 Qz59f.
Theorem publish_separated_split {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
initialized_split s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size(pos+n2w 1)%w cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored (Layout & (Root & Tree & TL & Back & Entries) & Parent & TI & D8 & D16) NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(node_word s nodes nl 16)<=cap) by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(general_splice_indexed s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run) as Done.
pose proof Layout as (Ranges & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as (Ordered & _ & Bounds & _);pose proof Done as (_ & _ & _ & _ & _ & _ & _ & (NewTree & _) & _).
pose proof Ranges as (Hdr & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:size*8<dimword 64) by(change(dimword 64) with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap) by(destruct Parent as [(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p) by(destruct Parent as [(-> & _)|(V & _)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->recorded_edge s nodes p n) by(intro V;destruct Parent as [(Z & _)|(_ & _ & H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j) by(apply byte_offset_value;pose proof(w2n_lt nodes);nia).
change(away_from_links tab nodes cap(byte_align(byte_offset(stored i)j)));apply(key_byte_away _ _ _ _ _ Ranges);lia. }
assert(Away:away_from_links tab nodes cap(split_byte_cell key d)).
{ pose proof(proj1(proj2(Ordered n Sub))) as Bound;change(w2n(tag n)<=w2n bits) in Bound.
assert(B:w2n d/8<size) by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR (w2n d/8) B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(relink_preserves_key_routing s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T (header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) I L N P K D Run)].
Qed.
Theorem separated_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab(n2w 0)nl cap stride ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);unfold separated_query,key_above_table in Above;nia. }
pose proof(unused_leaf_bits s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR j J)))64);lia)
M T V Head B Pos Lay Run) as Copy.
destruct(unused_leaf_old_records s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
split;[rewrite(unused_leaf_keeps_separated_query s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qz5a1.

Module Qz5a2.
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
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.
Theorem fresh_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;apply(unused_internal_domains entry z tab nodes ni (n2w cap) d id Code eq_refl eq_refl Head Ix Ns Call);cbn [List.In];intuition congruence. }
destruct(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(unused_internal_bytes entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(publish_separated_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qz5a2.

Module Qz5a3.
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
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz5a2 Qz592 Qz581 Qz549 Qz54a Qz582.
Theorem fresh_pair_routed {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(separated_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(fresh_internal_routed pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia) ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia) LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.
End Qz5a3.

Module Qz5a4.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz189 Qz510 Qz504 Qz521 Qz583.
Definition fresh_layout {F} (s:state 64 F) tab keys nodes order pos size stride cap next:=
insertion_table_layout s tab keys nodes order pos size stride cap /\node_header s tab(n2w 0) next cap stride.
Lemma transport_fresh_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next:
(forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w) ->
fresh_layout s tab keys nodes order pos size stride cap next ->fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Keep ((R & Low & Hi & P & W & Len & Str & K & Ns & Count & Ord) & Head).
split;[unfold insertion_table_layout;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|].
intros off w Cases;change(leaf_table_slot t tab off w);apply Keep;[| |apply Head;exact Cases];destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia.
Qed.
Lemma allocated_internal_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros (Layout & Head) BI Code T Bit Run;pose proof Layout as (R & Low & Hi & Pos & W & Len & Str & K & Ns & Count & Ord).
pose proof R as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Ix:w2n ni<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]).
assert(H:unused_node_header s tab ni(n2w cap)) by(intros off w Cases;apply Head;destruct Cases as [Eq|[Eq|Eq]];auto).
destruct(unused_internal_words s t tab nodes ni(n2w cap)d ret Code T Bit H Ix Ns Run) as (-> & Cells).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Raw:forall off,off<88 ->gas_cell t tab off=if decide(off=64) then Word(ni+n2w 1)%w else gas_cell s tab off).
{ intros off Small;unfold gas_cell;rewrite Cells,initialized_word_elsewhere.
- destruct(decide(off=64)) as [->|Ne];destruct(decide _);try congruence;exfalso;apply Ne;apply offset_equal in e;[exact e|change(off<18446744073709551616);lia|reflexivity].
- intros (k & In & Eq);apply(header_outside_nodes tab nodes cap ni(n2w k)off Sep BI ltac:(cbn [List.In] in In;rewrite w2n_n2w,N.mod_small;[lia|change(k<18446744073709551616);lia]) ltac:(lia));exact Eq. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
assert(Keep:forall off w,off<88 ->off<>64 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff (D & Old);split;[rewrite Dom;exact D|rewrite Raw by lia;destruct(decide _);congruence]. }
split;[reflexivity|split;[unfold insertion_table_layout;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|]].
intros off w Cases;change(leaf_table_slot t tab off w);destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Keep;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dom;exact(proj1(Head 64 ni (or_intror(or_introl eq_refl))))|rewrite Raw by lia;reflexivity].
Qed.
End Qz5a4.

Module Qz5a5.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz5a4 Qz189.
Theorem internal_relink_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_internal_layout entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call) as (-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)) by(exact(header_read_at pre tab 40 nodes Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|exact BI].
- exists nl;split;[apply bind_other;[discriminate|exact L]|exact BL].
- exists n;split;[apply bind_other;[discriminate|exact N]|exact BN].
- exists p;split;[apply bind_other;[discriminate|exact P]|exact BP]. }
change(fresh_layout fin tab keys nodes order pos size stride cap(ni+n2w 1)%w).
apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab nodes order cap w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End Qz5a5.

Module Qz5a6.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz5a2 Qz592 Qz581 Qz549 Qz54a Qz582.
Import Qz583 Qz18c Qz5a4 Qz5a5.
Theorem fresh_pair_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order(pos+n2w 1)%w size stride cap((next+n2w 1)+n2w 1)%w.
Proof.
intros (Lay & Head) Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
exact(internal_relink_layout pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) BN BP (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail).
Qed.
Lemma existing_fresh_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next leaf value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n leaf<=cap ->has_word s(strlit "t")tab ->has_word s(strlit "leaf")leaf ->
eval s(Var Local(strlit "value"))=Some(Val value) ->evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Layout B T L V Run;pose proof Layout as ((R & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
destruct(update_existing_header s t tab nodes order cap leaf value ret R B (header_read_at s tab 40 nodes T(proj1 Ns)(proj2 Ns)) L V Run) as (Dom & H).
apply(transport_fresh_layout s t);[|exact Layout];intros off w Small _ (D & Slot);split;[rewrite Dom;exact D|rewrite H by lia;exact Slot].
Qed.
End Qz5a6.

Module Qz5a7.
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
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz592 Qz582 Qz577 Qz581 Qz54a.
Import Qz5a4 Qz5a6.
Theorem searched_pair_state {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w /\ routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(LZ:next<>n2w 0) by(intros E;rewrite E in Nonzero;change(0<0) in Nonzero;lia).
assert(Fresh:~live ni) by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next) by(intro Valid;specialize(Before next Valid);lia).
assert(Post:routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
{ apply(fresh_pair_routed u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(fresh_pair_layout u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(state_frame u));rewrite Fr;exact M) Tu Du Vu I P Tail) as Allocator.
exists p;split.
- change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite <-Final;exact Allocator.
- change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite <-Final;exact Post.
Qed.
End Qz5a7.

Module Qz5a8.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533 Qz54 Qz150 Qz42.
Import Qz534.
Import Qz535.
Import alignment byte.
Import Qz541.

Import SourceSemantics Parameters.
Import Qz542.
Import Qz543 Qz15b.
Import Qz544.
Import Qz545 Qz54 Qz42.
Import Qz546.
Import Qz547 Qz53a.
Definition hash_checks:list(bool*N):=[(false,0);(false,8);(false,16);(false,24)].
Lemma aligned_hash_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 32) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons hash_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;rewrite seq_from_skip by(rewrite if_zero;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
change cmp32 with (If(size_guard 32)(fixed_comparisons hash_checks)panLang.Skip).
apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
Theorem rejected_hash_key {F} (s t:state 64 F) a b:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w 32) ->
evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
different_keys s a b 32.
Proof.
intros M A B Len Run;rewrite <-cmp_program_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w 32)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- rewrite(aligned_hash_arm st LS) in Body;destruct(evaluate(fixed_comparisons hash_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject hash_checks st u a b 32);[intros single off In;cbn [hash_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body;
apply(memeq_suffix_reject st fin a b 0 32 M AS BS (N.le_0_l _) eq_refl (conj(bind_same _ _ _) LS) Body).
Qed.
End Qz5a8.

Module Qz5a9.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533 Qz54 Qz150 Qz42.
Import Qz534.
Import Qz535.
Import alignment byte.
Import Qz541.

Import SourceSemantics Parameters.
Import Qz542.
Import Qz543 Qz15b.
Import Qz544.
Import Qz545 Qz54 Qz42.
Import Qz546.
Import Qz547 Qz53a.
Fixpoint streaming_word_checks (offs:list N) (d:N):prog 64:=
match offs with []=>Assign Local ci (Qz1.increment ci(n2w d))
|off::tl=>Seq(reject_if_unequal(panLang.Load One(indexed_key_address(strlit "a")off))
(panLang.Load One(indexed_key_address(strlit "b")off)))(streaming_word_checks tl d) end.
Example word_loop_shape:word_block cmp_parts=streaming_word_checks [0] 8.
Proof. reflexivity. Qed.
Example wide_loop_shape:wide_block cmp_parts=streaming_word_checks [0;8;16;24] 32.
Proof. reflexivity. Qed.
Lemma streaming_word_rejection {F} offs (s t:state 64 F) a b d i size:
(forall off,List.In off offs ->off+8<=d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s ci(n2w i) ->
evaluate(streaming_word_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction offs as [|off tl IH];intros Fit Room Dom A B I Run.
- cbn [streaming_word_checks] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(is_valid_value _ _ _ _) in Run|];discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ assert(O:off+8<=d) by(apply Fit;left;reflexivity).
exact(compared_load_mismatch s a b size (i+off) false _ _ x y Dom ltac:(change(i+off+8<=size);lia)
(indexed_key_eval _ _ _ _ _ A I)(indexed_key_eval _ _ _ _ _ B I) X Y Ne).
+ apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
Lemma word_comparison_loop_rejection {F} (body:prog 64) offs d full(s t:state 64 F) a b i size:
body=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->
framed(strlit "a")body=true ->framed(strlit "b")body=true ->read_only(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=size ->cursor s ci cn i size ->
evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s) as fuel;revert s Heqfuel i.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;
rewrite(chunk_guard_eval _ _ _ _ _ _ _ Cur Le Fit Unit) in Run.
destruct(N.leb_spec (i+d) size) as [Room|];[|discriminate Run].
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;
destruct(clock s=?0) eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as (I & Len);pose proof(counter_effect_sound _ _ _ Inc (dec_clock s) _ I) as Next.
pose proof(counter_effect_sound _ _ _ Keep (dec_clock s) _ Len) as Same.
destruct(evaluate(body,dec_clock s)) as [[rr|] u] eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(streaming_word_rejection _ (dec_clock s) _ _ _ _ _ _ Fits Room (proj2 Map) A B I Step).
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) body RO (dec_clock s) u _ (proj1 Map) Step) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0) in Same.
eapply(IH (clock u) ltac:(lia) u eq_refl (i+d) (mapped_preserved _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+ unfold has_word;rewrite(framed_sound _ _ FA _ _ _ Step Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End Qz5a9.

Module Qz5aa.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533 Qz54 Qz150 Qz42.
Import Qz534.
Import Qz535.
Import alignment byte.
Import Qz541.

Import SourceSemantics Parameters.
Import Qz542.
Import Qz543 Qz15b.
Import Qz544.
Import Qz545 Qz54 Qz42.
Import Qz546.
Import Qz547 Qz53a.
Import Qz5a9.
Definition fallback_compare:=Seq(chunk ci cn 32(wide_block cmp_parts))(chunk ci cn 8(word_block cmp_parts)).
Lemma aligned_fallback_arm {F}(s:state 64 F) size:
has_word s cn(n2w size) ->n2w size<>(n2w 20:word 64) ->n2w size<>(n2w 32:word 64) ->n2w size<>(n2w 52:word 64) ->
evaluate(aligned_comparisons,s)=evaluate(fallback_compare,s).
Proof.
intros N A B C;unfold aligned_comparisons;rewrite account_comparison_shape,storage_comparison_shape.
change cmp32 with (If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
repeat(rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|
rewrite(size_check _ _ _ N);destruct(bool_decide _) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]])).
reflexivity.
Qed.
Lemma word_stage {F}(s u:state 64 F) block offs d i size a b r:
block=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
comparison_chunk d block ->framed(strlit "a")block=true ->framed(strlit "b")block=true ->read_only(fun _=>false)block=true ->
0<d ->size+d<dimword 64 ->mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->i<=size ->cursor s ci cn i size ->
evaluate(chunk ci cn d block,s)=(r,u) ->
(r=Some(panSem.Return(ValWord(n2w 0))) ->different_keys s a b size) /\
(r=None ->mapped u /\state_frame u=state_frame s /\has_word u(strlit "a")a /\has_word u(strlit "b")b /\cursor u ci cn (chunk_end i size d)size).
Proof.
intros Shape Off Chunk Fa Fb Ro D Fit M A B Le Cur Run;split.
- intros ->;exact(word_comparison_loop_rejection block offs d true s u a b i size Shape Off (proj1 Chunk)(proj1(proj2 Chunk))
Fa Fb Ro ltac:(discriminate) Fit M A B Le Cur Run).
- intros ->;pose proof(comparison_segment i size d true block Le D Fit ltac:(discriminate) Chunk s Cur) as Post.
unfold chunk in Run;rewrite Run in Post. split;[exact(mapped_preserved _ _ _ _ Run M)|split].
+ exact(@read_only_observation F _ (fun y=>y)(fun _=>false)ltac:(intros f Bad;discriminate Bad) (While(chunk_guard ci cn d true)block) Ro s u _ (proj1 M) Run).
+ split;[unfold has_word;rewrite(framed_sound(strlit "a")(While(chunk_guard ci cn d true)block) Fa _ _ _ Run Logic.I);exact A|].
split;[unfold has_word;rewrite(framed_sound(strlit "b")(While(chunk_guard ci cn d true)block) Fb _ _ _ Run Logic.I);exact B|exact(proj2 Post eq_refl)].
Qed.
End Qz5aa.

Module Qz5ab.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533 Qz54 Qz150 Qz42.
Import Qz534.
Import Qz535.
Import alignment byte.
Import Qz541.

Import SourceSemantics Parameters.
Import Qz542.
Import Qz543 Qz15b.
Import Qz544.
Import Qz545 Qz54 Qz42.
Import Qz546.
Import Qz547 Qz53a.
Import Qz5a9 Qz5aa Qz548 Qz5a8.
Theorem fallback_word_reject {F}(s t:state 64 F)a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->cursor s ci cn 0 size ->size+32<dimword 64 ->
evaluate(Seq fallback_compare(scan_suffix ci cn cmp_parts),s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Cur Fit Run;destruct comparison_checks as(Wide & Word & _).
set(wide:=chunk ci cn 32(wide_block cmp_parts));set(wordloop:=chunk ci cn 8(word_block cmp_parts)).
change(evaluate(Seq (Seq wide wordloop)(scan_suffix ci cn cmp_parts),s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Seq wide wordloop)) in Run;
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(wide,s)) as[[r|]u] eqn:WideRun.
- injection Run as -> <-.
apply(proj1(word_stage s u _ [0;8;16;24] 32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn [List.In] in Cases;intuition subst;lia) Wide eq_refl eq_refl eq_refl ltac:(lia) Fit M A B (N.le_0_l _) Cur WideRun));reflexivity.
- destruct(proj2(word_stage s u _ [0;8;16;24] 32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn [List.In] in Cases;intuition subst;lia) Wide eq_refl eq_refl eq_refl ltac:(lia) Fit M A B (N.le_0_l _) Cur WideRun) eq_refl)
as(Mu & Frame & Au & Bu & Cu);apply(different_keys_frame s u _ _ _ Frame).
set(i:=chunk_end 0 size 32) in *;assert(Le:i<=size) by(apply chunk_end_le;lia).
destruct(evaluate(wordloop,u)) as[[r|]z] eqn:WordRun.
+ injection Run as -> <-;apply(proj1(word_stage u z _ [0] 8 i size a b _ word_loop_shape
ltac:(intros off [<-|Bad];[lia|contradiction]) Word eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Mu Au Bu Le Cu WordRun));reflexivity.
+ destruct(proj2(word_stage u z _ [0] 8 i size a b _ word_loop_shape
ltac:(intros off [<-|Bad];[lia|contradiction]) Word eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Mu Au Bu Le Cu WordRun) eq_refl) as(Mz & Fz & Az & Bz & Cz).
apply(different_keys_frame u z _ _ _ Fz);exact(memeq_suffix_reject z t a b (chunk_end i size 8) size Mz Az Bz (chunk_end_le _ _ _ Le) ltac:(lia) Cz Run).
Qed.
Theorem rejected_variable_key {F}(s t:state 64 F)a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w size) ->size+32<dimword 64 ->
evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Len Fit Run.
destruct(N.eq_dec size 20) as[->|A20];[exact(rejected_access_key s t a b 20 M A B Len (or_introl eq_refl) Run)|].
destruct(N.eq_dec size 52) as[->|A52];[exact(rejected_access_key s t a b 52 M A B Len (or_intror eq_refl) Run)|].
destruct(N.eq_dec size 32) as[->|A32];[exact(rejected_hash_key s t a b M A B Len Run)|].
assert(No:forall k,k=20 \/k=32 \/k=52 ->n2w size<>(n2w k:word 64)).
{ intros k Keys E;apply(f_equal w2n) in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64) with 18446744073709551616 in *;intuition subst;lia);intuition subst;lia. }
rewrite <-cmp_program_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as(z & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w size)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl);rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- apply(fallback_word_reject st fin a b size M AS BS (conj(bind_same _ _ _) LS) Fit).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite(aligned_fallback_arm st size LS (No 20 ltac:(auto)) (No 32 ltac:(auto)) (No 52 ltac:(auto))) in Body;exact Body.
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exact(memeq_suffix_reject st fin a b 0 size M AS BS (N.le_0_l _) ltac:(lia) (conj(bind_same _ _ _) LS) Body).
Qed.
End Qz5ab.

Module Qz5ac.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f.
Import Qz53d Qz18a Qz151.

Import Qz540.
Import Qz18b Qz181 Qz17f Qz182 Qz34 Qz14b Qz25 Qz54 Qz42.
Import Qz584 Qz583 Qz18c.
Import Qz527 Qz589.
Import Qz58b Qz548 Qz546 Qz541.
Import Qz576 Qz549.
Import Qz5a8.
Import Qz5ab.
Definition prefix_width_fits size:=size+32<dimword 64 /\size*8<dimword 64.
Theorem numeric_key_prefix_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->prefix_width_fits size ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin side,w2n d<size*8 /\key_bit s b d=Some side /\key_bit s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->key_bit s b q=key_bit s a q) /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M B A Len [ByteFit BitFit] E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(new_key_insertion,pre)=(Some(panSem.Return ret),u)) in Tail.
assert(Key:eval pre existing_key_address=Some(ValWord a)) by(unfold pre,existing_key_address in *;cbn [eval extra.OPT_MMAP set_clock set_var set_locals locals] in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:has_word pre(strlit "key")b) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply bind_other;[discriminate|exact B]).
assert(Lp:has_word pre(strlit "klen")(n2w size)) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply bind_other;[discriminate|exact Len]).
assert(D:different_keys entry a b size) by(exact(rejected_variable_key entry z a b size M eq_refl eq_refl eq_refl ByteFit Call)).
destruct(prefix_split_continuation pre u (insertion_setup insertion_allocations) a b size ret M Bp Key Lp
BitFit (different_keys_frame pre entry _ _ _ eq_refl D) Tail) as (d & g & fin & Small & _ & (side & Side & Opp) & Prefix & Run & Fr).
right;exists(clock cont),g,d,fin,side;split;[exact Small|split;[exact Side|split;[exact Opp|split;[intros q Q;symmetry;exact(Prefix q Q)|auto]]]].
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence|auto].
Qed.
End Qz5ac.

Module Qz5ad.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f.
Import Qz53d Qz18a Qz151.

Import Qz540.
Import Qz18b Qz181 Qz17f Qz182 Qz34 Qz14b Qz25 Qz54 Qz42.
Import Qz584 Qz583 Qz18c.
Import Qz527 Qz589.
Import Qz58b Qz548 Qz546 Qz541.
Import Qz576 Qz549.
Import Qz5a8.
Import Qz5ac.
Definition table_key_width size := (size=20 \/(size=52 \/ size=28 \/ size=60)) \/size=32.
Lemma table_key_width_fits size:table_key_width size ->prefix_width_fits size.
Proof. intros [[->|[->|[->| ->]]]| ->];split;reflexivity. Qed.
Lemma access_key_width size:size=20 \/size=52 ->table_key_width size.
Proof. unfold table_key_width;tauto. Qed.
Theorem table_key_prefix_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin side,w2n d<size*8 /\key_bit s b d=Some side /\key_bit s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->key_bit s b q=key_bit s a q) /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M Key Address Len Width;apply(numeric_key_prefix_path s t a b size ret M Key Address Len (table_key_width_fits _ Width)).
Qed.
End Qz5ad.

Module Qz5ae.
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
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz54a.
Import Qz5a7 Qz5a6 Qz5a4.
Definition ready_routed_table {F} (s:state 64 F) tab keys nodes order size stride cap pos next:=
fresh_layout s tab keys nodes order pos size stride cap next /\
exists root live tag,routed_index s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
forall i,live i ->0<w2n i<w2n next.
Definition ready_set_result {F} (t:state 64 F) tab keys nodes order size stride cap pos next:=
ready_routed_table t tab keys nodes order size stride cap pos next \/
ready_routed_table t tab keys nodes order size stride cap(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w.
Import Qz5ad.
Theorem table_comparison_ready_state {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof Lay as (_ & LK & KN & _ & Size & _).
apply(update_existing_routed pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(searched_pair_state pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as (p & Layout & Post).
set(ni:=(next+n2w 1)%w) in *;set(count:=(pos+n2w 1)%w) in *.
split;[change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists (splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split.
+ change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite Frame;exact Post.
+ pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.
End Qz5ae.

Module Qz5af.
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
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qz5ae Qz5a4.
Import Qz5ad.
Theorem table_ready_set {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Above SR M T V K Width Run.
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
change(ready_set_result last tab keys nodes order size stride cap pos next).
apply(table_comparison_ready_state st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qz5af.

Module Qz5b0.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503 Qz151 Qz506.
Import Qz52e Qz52d.
Definition outside_table (tab order:word 64) cap (cell:word 64):=
w2n cell+8<=w2n tab \/ w2n order+(cap+1)*8<=w2n cell.
Lemma table_store_extent tab nodes order cap idx pos cell:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->outside_table tab order cap cell ->
~internal_cells nodes idx cell /\cell<>order_slot order pos /\cell<>(tab+n2w 24)%w.
Proof.
intros(H & N & O) Ix Pos Sep;change(w2n heap_limit) with 2952790016 in O.
assert(Ord:w2n(order_slot order pos)=w2n order+w2n pos*8).
{ unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64)) with 8;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert(Cnt:w2n(tab+n2w 24)%w=w2n tab+24) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
split;[|split;intro E;apply(f_equal w2n) in E;destruct Sep;lia].
intros(off & Off & E);apply(f_equal w2n) in E.
destruct Off as[<-|[<-|[<-|[<-|[]]]]];
rewrite (bounded_node_field nodes idx _ cap) in E by (first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);lia]);rewrite w2n_n2w in E;change(dimword 64) with 18446744073709551616 in E;rewrite N.mod_small in E by lia;destruct Sep;lia.
Qed.
Lemma leaf_copy_older {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
intros a Low;apply O;left;rewrite Address;lia.
Qed.
Theorem constructed_leaf_frame {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,outside_table tab order cap a ->memory t a=memory s a.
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
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside;destruct(table_store_extent tab nodes order cap idx pos a Ranges Ix Bound Outside) as(Out & Dist & CountDist).
transitivity(memory u a).
2:{ destruct Outside as[LowCell|HighCell].
- exact(leaf_copy_older two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy a LowCell).
- apply Upper;destruct Ranges as(_ & Width & _);lia. }
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
End Qz5b0.

Module Qz5b1.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz530.
Import Qz5b0.
Theorem unused_leaf_outside_table {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,outside_table tab order cap a ->memory t a=memory s a.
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
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell Apart.
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) as Lp.
transitivity(memory pre cell);[exact(constructed_leaf_frame pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Lp Tail cell Apart)|].
change(memory z cell=memory entry cell);apply Outside.
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64) with 18446744073709551616;destruct Ranges as(HeaderRoom & NodeRoom & OrderRoom);change(w2n heap_limit) with 2952790016 in OrderRoom;lia).
destruct Ranges as(HeaderRoom & NodeRoom & OrderRoom);destruct Apart;lia.
Qed.
End Qz5b1.

Module Qz5b2.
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
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz514.
Import Qz50f Qz5b1 Qz5b0.
Lemma first_insert_outside {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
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
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- exact(unused_leaf_outside_table entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell Apart).
- intro Eq;apply(f_equal w2n) in Eq;destruct Layout as((HR & NR & OR) & _);change(w2n heap_limit) with 2952790016 in OR;rewrite frame_slot_offset in Eq by(change(dimword 64) with 18446744073709551616;lia);destruct Apart;lia.
Qed.
Theorem empty_setter_outside {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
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
intros cell Apart;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(first_insert_outside st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Qz5b2.

Module Qz5b3.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz505 Qz528.
Import Qz52c.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz5a4 Qz189.
Import Qz18c Qz510 Qz5b0 Qz5b1 Qz584 Qz512 Qz531 Qz52d.
Lemma outside_header tab nodes order cap cell off:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->off<88 ->cell<>(tab+n2w off)%w.
Proof.
intros(A & B & C) Sep Small E;apply(f_equal w2n) in E;change(w2n heap_limit) with 2952790016 in C.
rewrite frame_slot_offset in E by(change(dimword 64) with 18446744073709551616;lia);destruct Sep;lia.
Qed.
Lemma outside_node tab nodes order cap cell i off:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n i<=cap ->
List.In off [0;8;16;24] ->cell<>node_field_word nodes i(n2w off).
Proof.
intros R Sep I Off E;apply(proj1(table_store_extent tab nodes order cap i i cell R I I Sep));exists off;auto.
Qed.
Lemma hit_outside {F}(s t:state 64 F) tab nodes order cap idx value ret cell:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n idx<=cap ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof. intros R A I B L V E;apply(proj2(update_existing_footprint _ _ _ _ _ _ B L V E));exact(outside_node _ _ _ _ _ _ 8 R A I (or_intror(or_introl eq_refl))). Qed.
Lemma relink_outside {F}(s t:state 64 F) tab nodes order cap ni nl n p ret cell:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R A BI BL BN BP T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run cell) as[Same|(w & _ & In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->cell<>node_field_word nodes i(n2w off)) by(intros;eapply outside_node;eassumption).
pose proof(outside_header _ _ _ _ _ 56 R A ltac:(lia)) as Header.
cbn [relink_word_pairs List.In] in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem internal_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_internal_layout entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call) as (-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)) by(exact(header_read_at pre tab 40 nodes Tp (proj1 Ns)(proj2 Ns))).
intros cell Apart;transitivity(memory pre cell).
- eapply(relink_outside pre fin tab nodes order cap ni nl n p ret cell Range Apart BI BL BN BP Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].
- destruct Layout as((R & _ & _ & _ & _ & _ & _ & _ & Ns0 & _) & Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia]).
assert(H:unused_node_header entry tab ni(n2w cap)) by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(unused_internal_words entry z tab nodes ni (n2w cap) d _ Code eq_refl eq_refl H Bound Ns0 Call) as(_ & Writes).
change(memory z cell=memory entry cell);rewrite Writes,initialized_word_elsewhere by exact(proj1(table_store_extent _ _ _ _ _ _ _ R BI BI Apart));destruct(decide _);[exfalso;exact(outside_header _ _ _ _ _ 64 R Apart ltac:(lia) ltac:(congruence))|reflexivity].
Qed.
End Qz5b3.

Module Qz5b4.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz5a2 Qz592 Qz581 Qz549 Qz54a Qz582.
Import Qz583 Qz18c Qz5a4 Qz5a5.
Import Qz5b3 Qz5b1 Qz5b0.
Theorem allocated_pair_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- exact(internal_outside pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) BN BP (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell Apart).
- exact(unused_leaf_outside_table entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia) Pos Lay Call cell Apart).
Qed.
End Qz5b4.

Module Qz5b5.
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
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz592 Qz582 Qz577 Qz581 Qz54a.
Import Qz5a4 Qz5a6.
Import Qz5b4 Qz5b0.
Theorem searched_pair_frame {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell Apart;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite <-Final,<-Fr.
exact(allocated_pair_outside u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(state_frame u));rewrite Fr;exact M) Tu Du Vu I P Tail cell Apart).
Qed.
End Qz5b5.

Module Qz5b6.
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
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qz5ae Qz5a4.
Import Qz5b5 Qz5b0 Qz5b3.
Import Qz5ad.
Theorem table_comparison_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
intros cell Apart;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(hit_outside pre fin tab nodes order cap leaf value ret cell Range Apart ltac:(pose proof(Before leaf Live);lia)).
+ apply(header_read_at pre tab 40 nodes);[unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros cell Apart;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
exact(searched_pair_frame pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New cell Apart).
Qed.
Theorem table_set_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Above SR M T V K Width Run.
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
intros cell Apart;change(memory last cell=memory(state_frame s)cell);rewrite <-F0.
apply(table_comparison_outside st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Apart.
Qed.
End Qz5b6.

Module Qz5b7.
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
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qz5ae Qz5a4.
Import Qz18c Qz18b Qz16d Qz169 Qz189 Qz5af.
Import Qz58d Qz514 Qz58e Qz58f.
Lemma singleton_ready_routed {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap ->ready_singleton s tab keys nodes order(n2w 0)(n2w 1)size stride cap ->
ready_routed_table s tab keys nodes order size stride cap(n2w 1)(n2w 2).
Proof.
intros Cap Ready;pose proof Ready as (Lay & Head & _);split;[exact(conj Lay Head)|].
exists(n2w 1),(fun i=>i=n2w 1),(fun _=>n2w(size*8));split;[|intros i ->;change(0<1<2);lia].
split;[exact(singleton_indexed s tab keys nodes order size stride cap Cap Ready)|split;[apply singleton_key_partition|apply singleton_shared_prefix]].
Qed.
Section Calls.
Context {F:Type} (tab order:word 64)(size cap:N).
Inductive setter_calls:state 64 F ->state 64 F ->N ->N ->Prop:=
| setters_done s:setter_calls s s 0 0
| setters_step s entry t final value key heap ret work calls rest:
state_frame entry=state_frame s ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
heap_ptr_at entry heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
has_word entry(strlit "t")tab ->FLOOKUP(locals entry)(strlit "value")=Some(Val value) ->has_word entry(strlit "key")key ->
evaluate(function_body guestFn_htab_set,entry)=(Some(panSem.Return ret),t) ->
source_work statement_steps(function_body guestFn_htab_set)entry=Some work ->
setter_calls t final calls rest ->setter_calls s final (1+calls)(work+rest).


End Calls.
End Qz5b7.

Module Qz5b8.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Import Qz154 Qz4f Qz67 Qz40 Qz5 Qz68 Qz153.
Local Opaque evaluate guest_table.
Import Qz159.
Import alignment.
Import Qz86 Qz16a Qz50a Qz50f Qz334.
Lemma heap_bind_frontier {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,next=heap_next p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\globals final=globals t.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Theorem allocate_arrays_frontier {F} (s t:state 64 F) tab nodes cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "ncap") (n2w cap) ->
heap_ptr_at s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n heap_limit -> (cap+1)*32<dimword 64 ->
evaluate(allocate_arrays,s)=(Some(panSem.Return ret),t) ->
exists order stop,gas_cell t tab 40=panSem.Word nodes /\gas_cell t tab 48=panSem.Word order /\
heap_ptr_at t stop /\aligned 3 order /\aligned 3 stop /\w2n order+(cap+1)*8<=w2n stop /\w2n stop<=w2n heap_limit.
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ C Hp Fit (array_size_eval _ _ 32 Cap) E)
as (u & final & order & OrderExact & Lu & Mu & Cu & Ou & Room & Limit & Run & Out & Gout).
assert (Tu:has_word u (strlit "t") tab /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as (Tu & Nu & Capu).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval u _ _ (n2w 40) Tu) Nu Put) as (_ & Node & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
assert (Ov:heap_ptr_at v order) by (unfold heap_ptr_at;rewrite Gv;exact Ou).
assert (Cv:code v=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Put) Cu).
assert (Kv:has_word v (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lv;exact Capu).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ Cv Ov Limit (array_size_eval v cap 8 Kv) Tail) as (w & z & stop & StopExact & Lw & Mw & Cw & Hstop & OrdRoom & End & Init & Mfinal & Gfinal).
assert (W:has_word w (strlit "t") tab /\ has_word w (strlit "order") order /\ has_word w (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as (Tw & Ow & Kw).
destruct (store_trace_sound w w z _ _ _ order_init ret eq_refl (order_init_trace _ _ _ _ Tw Ow Kw) Init) as (-> & _ & Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order,stop.
assert (Read:forall off,off<dimword 64 -> gas_cell t tab off=offset_value (order_writes order (n2w cap)) off (gas_cell v tab off)).
{ intros off Bound;unfold gas_cell;rewrite <-Out,<-Mfinal,Writes,read_written_offset;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
split;[rewrite Read by reflexivity;exact Node|split;[rewrite Read by reflexivity;reflexivity|]].
assert(G:globals z=globals w) by(exact(globals_check_sound _ copy_globals_env order_init eq_refl w z _ Cw Init)).
split;[unfold heap_ptr_at;rewrite <-Gout,<-Gfinal,G;exact Hstop|].
split;[rewrite OrderExact;apply aligned_align|split;[rewrite StopExact;apply aligned_align|lia]].
Qed.
End Qz5b8.

Module Qz5b9.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Import Qz154 Qz4f Qz67 Qz40 Qz5 Qz68 Qz153.
Local Opaque evaluate guest_table.
Import Qz159.
Import Qz15a Qz9e Qz4d.
Import Qz50b Qz50a.
Definition table_stride (len:word 64):=word_and (len+(n2w 7+n2w 0))%w (n2w 0-n2w 8)%w.
Definition initial_node_array tab len (raw:word 64):=heap_next(heap_next tab (n2w 88))(n2w(N.max 2 (w2n raw)+1)*table_stride len)%w.
Import alignment.
Import Qz5b8 Qz15a.
Definition table_array_storage {F}(s:state 64 F) tab cap:=exists keys nodes order stop,
gas_cell s tab 32=Word keys /\gas_cell s tab 40=Word nodes /\gas_cell s tab 48=Word order /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\heap_ptr_at s stop /\aligned 3 stop /\w2n order+(cap+1)*8<=w2n stop.
Lemma table_storage_transfer {F}(s t:state 64 F) tab cap:memory s=memory t ->globals s=globals t ->table_array_storage s tab cap ->table_array_storage t tab cap.
Proof. unfold table_array_storage,gas_cell,heap_ptr_at;intros <- <-;trivial. Qed.
Theorem init_storage_frontier {F} (s t:state 64 F) tab keys len stride raw cap ret:
aligned 3 keys ->code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> table_array_storage t tab cap.
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert (Values:header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Exact & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End & GE).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv) as Cz.
destruct(allocate_arrays_result z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia) NodeFit Small Tail) as(ord & _ & _ & _ & _ & _ & _ & _ & _ & Lower).
destruct(allocate_arrays_frontier z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia) NodeFit Small Tail) as(order & stop & No & Or & H & AO & AS & Space & Lim).
apply(table_storage_transfer last t tab cap End GE);exists keys,nodes,order,stop;split;[rewrite Lower by lia;exact KeySlot|].
split;[exact No|split;[exact Or|split;[exact AK|split;[rewrite Exact;apply aligned_align|auto 8]]]].
Qed.
Theorem constructor_storage_frontier {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (N.max 2(w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_frontier _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End & GE).
change (w2n tab+88<=w2n keys) in Room.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
assert(Le:has_word entry(strlit "key_len")len) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn [eval extra.OPT_MMAP] in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v) in V;injection V as <-.
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") raw) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
change (w2n(n2w 2:word 64)) with 2 in Guard.
assert (Result:table_array_storage z tab (N.max 2(w2n raw))).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (init_storage_frontier _ _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (init_storage_frontier before _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
exact(table_storage_transfer _ _ _ _ End GE Result).
Qed.
End Qz5b9.

Module Qz5ba.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import Parameters.
Import Qz3ab Qz334 Qz76 Qz335 Qz5b9 Qz189 Qz159 Qz50 Qz8c Qz5 Qz3 Qz18 Qz63 Qz18c.
Open Scope N_scope.
Definition table_floor_env:=fold_left add_arena_routine(map strlit ["trap_with";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set"]) allocator_only.
Lemma table_floor_env_sound {F} low:@credit_env(allocated_through low) F table_floor_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (allocator_heap_floor low)). Qed.
Definition backed_arrays {F}(s:state 64 F)(keys nodes order:word 64) cap:=
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\allocated_through(w2n order+(cap+1)*8)(globals s).


Lemma table_run_floor {F}(s t:state 64 F) p r low:
arena_check table_floor_env p=true ->mapped s ->allocated_through low(globals s) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->allocated_through low(globals t).
Proof.
intros Check M Floor Run [->|(v & ->)];eapply(credit_check_sound _ (unrelated_heap_floor low) _ (table_floor_env_sound low) p Check s t _ M Floor Run);exact Logic.I.
Qed.
End Qz5ba.

Module Qz5bb.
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
Import Qz5ba Qz5b9.
Definition warm_sender:=Call(Some(None,None))(strlit "htab_set")[loc "aa";loc "sender";Const(n2w 1)].
Definition start_warming:=match root_after_stores with Seq _ (DecCall _ _ _ _ (Seq _ (Seq _ cont)))=>cont|_=>panLang.Skip end.
Definition bind_addresses:=match root_after_stores with Seq _ c=>c|_=>panLang.Skip end.












Local Opaque guest_table guestAst evaluate.


Definition initial_warming_mark(p:prog 64):=match p with
|Seq panLang.Skip(Seq (Assign Local _ _) (Seq (While (Cmp Less _ (Const w)) (Seq(Call _ f _) _)) _))=>bool_decide(w=n2w 18)&&bool_decide(f=strlit "htab_set")
|_=>false end.
Definition sender_path:=[seq_second;binding_tail;seq_second;seq_second].
End Qz5bb.

Module Qz5bc.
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
Definition precompile_global:=strlit "precompile_addrs".
Definition setter_family:=member_name (List.map strlit ["htab_set";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"memcpy";"memeq";"alloc";"trap_with"]).
Example protected_precompiles:forallb(entry_ok precompile_global setter_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition warm_key(e:exp 64):=Call(Some(None,None))(strlit "htab_set")[loc "aa";e;Const(n2w 1)].
Import Qz5ba.
End Qz5bc.

Module Qz5bd.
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
Local Opaque guest_table guestAst evaluate.
Import Qz4 Qz44a Qz204 Qz5bc Qz5bb.
Fixpoint init_spine(mark:prog 64->bool)(allow:funname->bool)(n:nat)(p:prog 64):bool:=
match n with O=>true|S k=>match p with Seq a b=>negb(mark p) &&excludes_site mark allow a &&init_spine mark allow k b|_=>false end end.
Lemma skipped_init_spine {F} mark allow n p (s:state 64 F) q t:
forallb(excluded_entry mark allow)(functions guestAst)=true ->code s=guest_table ->
init_spine mark allow n p=true ->mark q=true ->reached p s q t ->
exists u,evaluate(fst(split_sequence n p),s)=(None,u) /\reached(snd(split_sequence n p))u q t.
Proof.
intros Closed;revert p s;induction n as[|n IH];intros p s C Checked Mark Visit.
- exists s;split;[rewrite evaluate_eqn;reflexivity|exact Visit].
- destruct p;cbn [init_spine] in Checked;try discriminate Checked.
apply andb_true_iff in Checked as(Pair & Next);apply andb_true_iff in Pair as(Off & Left).
destruct(reach_first _ _ _ _ Visit) as[(<- & <-)|(r & v & Edge & More)];[rewrite Mark in Off;discriminate|].
inversion Edge;subst.
+ pose proof(excluded_reach _ _ Closed _ _ _ _ C Left More);congruence.
+ lazymatch goal with E:evaluate(p1,s)=(None,?mid) |- _=>pose proof E as First;destruct(IH _ mid (eq_trans(evaluate_code_invariant _ _ _ _ E) C) Next Mark More) as(u & Bind & Path) end.
cbn [split_sequence];lazymatch type of Bind with evaluate(fst(split_sequence _ ?tail),_)=_=>destruct(split_sequence n tail) as[a b] eqn:Parts in * end;cbn [fst snd] in *;exists u;split;[|exact Path].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,First;exact Bind.
Qed.
Definition fork_startup:=member_name startup_helpers.
Definition post_fork:=snd(split_sequence 14 main_body).
Definition after_fork_routine(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "fork_init")).
Example fork_site_checked:
forallb(excluded_entry initial_warming_mark fork_startup)(functions guestAst)=true /\init_spine initial_warming_mark fork_startup 14 main_body=true /\
forallb(entry_ok precompile_global after_fork_routine)(functions guestAst)=true /\keeps_key precompile_global after_fork_routine post_fork=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qz450.
End Qz5bd.

Module Qz5be.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31b Qz2db Qz2f0 Qz2f1 Qz319 Qz31a Qz3ad Qz3ae Qz333 Qz3ac Qz2f2 Qz3b7 Qz5bd Qza Qz5bb Qz17c.
Import string.
Open Scope N_scope.
Definition output_body:=match post_fork with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition address_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition mem_init_mark:=invokes_name(strlit "mem_init").
Example output_floor_checks:
post_fork=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body /\
forallb(excluded_entry mem_init_mark after_fork_routine)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine output_body=true /\
check_marks [] output_body=true /\writes_other_heap output_body=true /\
forallb(excluded_entry address_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry address_mark fork_startup)(functions guestAst)=true /\
init_spine address_mark fork_startup 14 Qz4.main_body=true /\
address_mark bind_addresses=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem address_constructor_floor {F} low (u s:state 64 F):
code u=guest_table ->pointer_property(above_floor low)u ->
reached output_body u bind_addresses s ->pointer_property(above_floor low)s.
Proof.
destruct output_floor_checks as(_ & Closed & Ex & Marks & Pure & Table & _ & _ & Site).
intros C Init Path;refine(runtime_heap_floor output_body u low C _ address_mark Table Marks Pure Init _ _ Path Site).
intros p st args At Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C Ex At) as Absent.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End Qz5be.

Module Qz5bf.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz1e Qz317 Qz331 Qz3ae Qz319 Qz2db Qz31b Qz3ad Qz318 Qz5bd Qz5be.

Definition output_tail_floor_check p:=
check_marks [] p && writes_other_heap p && excludes_site mem_init_mark after_fork_routine p.
Fixpoint checked_output_tails (p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>checked_output_tails a && checked_output_tails b
|DecCall key _ f _ b=>(negb(output_call key f) || output_tail_floor_check b) && checked_output_tails b
|Dec _ _ _ b|While _ b|Call (Some(_,Some(_,(_,b)))) _ _=>checked_output_tails b
|_=>true end.
Example caller_output_tails_checked:
forallb(fun d=>checked_output_tails (fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition output_retention_observer(p:prog 64):bool:=
output_release p || match p with
|If (Cmp _ _ (Var Local key)) _ _=>bool_decide(key=strlit "system_ret_n")
|_=>false end.
Example output_retention_observer_checked:
output_retention_observer system_return_copy=true /\
forallb(excluded_entry output_retention_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import finite_map alist.
Import panSem.
Import Qz81 Qze1.
Local Opaque guestAst guest_table.

Lemma checked_output_tail_table (ds:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps body rt:
forallb(fun d=>checked_output_tails(fst(snd(snd d)))) ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds) f=Some(ps,(body,rt)) ->checked_output_tails body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [value|] eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma caller_tail_body {F} (s:state 64 F) tab f args p ls sh:
(forall name ps body rt,FLOOKUP tab name=Some(ps,(body,rt)) ->checked_output_tails body=true) ->
code s=tab ->Qz81.entry_call s f args p ls sh ->checked_output_tails p=true.
Proof.
intros All C (vs & Args & L & Time);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP tab f) as [[ps [p0 rt]]|] eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as <- _ _|discriminate].
exact(All f ps p0 rt D).
Qed.
Lemma reached_output_tails_checked {F} root (start s:state 64 F) p:
code start=guest_table ->checked_output_tails root=true ->
reached root start p s ->checked_output_tails p=true.
Proof.
intros C Initial At;induction At;[exact Initial|].
pose proof(path_code _ _ C _ _ At) as Code;destruct H;cbn [checked_output_tails] in IHAt;try exact IHAt.
all:try solve[apply Bool.andb_true_iff in IHAt;tauto].
all:try solve[destruct(negb _);apply Bool.andb_true_iff in IHAt;tauto].
all: eapply(caller_tail_body s guest_table);[|exact Code|eassumption].
all: exact(fun name ps body rt=>checked_output_tail_table (functions guestAst) name ps body rt caller_output_tails_checked).
Qed.
End Qz5bf.

Module Qz5c0.
Import Base Classical.
Import string.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz1 Qz42 Qz316 Qz330 Qz317 Qz382 Qz81 Qze1 Qz1e Qz31b Qz173 Qz40 Qzef.
Import Qz5bf.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate message_wrapper.

Lemma output_table_flow (ds:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps body rt:
forallb(fun d=>output_flow false (fst(snd(snd d)))) ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->output_flow false body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [value|] eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma output_body_in_table {F} tab (s:state 64 F) f args body ls sh:
(forall name ps p rt,FLOOKUP tab name=Some(ps,(p,rt)) ->output_flow false p=true) ->
code s=tab ->Qz81.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
intros Bodies C (vs & Args & Look & Time);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP tab f) as [[ps [p rt]]|] eqn:L;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as <- _ _|discriminate].
exact(Bodies f ps p rt L).
Qed.

Lemma output_flow_body {F} (s:state 64 F) f args body ls sh:
code s=guest_table ->Qz81.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
apply(output_body_in_table guest_table s f args body ls sh).
exact(fun name ps p rt=>output_table_flow (functions guestAst) name ps p rt output_flows_checked).
Qed.
Local Transparent message_wrapper.
Example output_wrapper_decl:
FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque message_wrapper.

Section Output.
Context {F:Type} (root:prog 64) (start:state 64 F).


Definition output_trace flag p (s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
has_word s(strlit "out")ptr /\reached root start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned /\
code caller=guest_table /\globals caller=globals returned /\output_tail_floor_check tail=true /\
reached tail caller p s.




Definition output_binding ptr (returned:state 64 F) tail caller:Prop:=
exists callsite args sh,reached root start (DecCall(strlit "out") sh (strlit "process_message_call") args tail)callsite /\
caller=set_var(strlit "out")(ValWord ptr)(set_locals(locals callsite)returned).
Definition bound_output_trace flag p (s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
has_word s(strlit "out")ptr /\reached root start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned /\
code caller=guest_table /\globals caller=globals returned /\output_tail_floor_check tail=true /\
reached tail caller p s /\output_binding ptr returned tail caller.

Lemma bound_output_trace_transport flag p q (s t:state 64 F):
FLOOKUP(locals t)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->
child_run p s q t ->bound_output_trace flag p s ->bound_output_trace flag q t.
Proof.
intros Keep Edge H Q;destruct(H Q) as(ptr & en & ret & tail & caller & Out & At & Run & Earlier & C & G & Tail & Trace & Binding).
pose proof(child_clock_bound _ _ _ _ Edge) as Time.
exists ptr,en,ret,tail,caller;repeat split;try assumption.
- unfold has_word;congruence.
- lia.
- exact(reached_child _ _ _ _ _ _ Trace Edge).
Qed.

Lemma bound_output_trace_reached:
code start=guest_table ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true /\bound_output_trace flag p s.
Proof.
intros C Root RootTail p s Path;induction Path.
- exists false;split;[exact Root|intros H;discriminate H].
- destruct IHPath as (flag & Checked & Origin).
pose proof(path_code _ _ C _ _ Path) as Code.
pose proof H as Edge.
pose proof(reached_output_tails_checked _ _ _ _ C RootTail Path) as TailCheck.
destruct H;cbn [output_flow] in Checked;apply Bool.andb_true_iff in Checked as [_ Rest].
+ exists(keep_output x flag);split;[exact Rest|].
intro Good;unfold keep_output in Good;apply Bool.andb_true_iff in Good as [Key Known].
eapply(bound_output_trace_transport flag _ _ s (set_var x val s));[|exact Edge|exact Origin|exact Known].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=strlit "out")) as[->|];[discriminate Key|reflexivity].
+ exists flag;apply Bool.andb_true_iff in Rest as [Left _];split;[exact Left|].
exact(bound_output_trace_transport flag _ _ s s eq_refl Edge Origin).
+ exists(output_after_stmt p flag);apply Bool.andb_true_iff in Rest as [_ Rest];split;[exact Rest|].
intro Good;apply Bool.andb_true_iff in Good as [Frame Known].
exact(bound_output_trace_transport flag _ _ s u (framed_sound _ _ Frame _ _ _ H I) Edge Origin Known).
+ exists flag;split.
* apply Bool.andb_true_iff in Rest;destruct(negb _);tauto.
* exact(bound_output_trace_transport flag _ _ s s eq_refl Edge Origin).
+ exists false;split;[exact(output_flow_body s _ _ _ _ _ Code H)|intros X;discriminate X].
+ exists false;split;[exact(output_flow_body s _ _ _ _ _ Code H)|intros X;discriminate X].
+ exists(output_after_stmt p flag);split;[exact Rest|].
intros Good;apply Bool.andb_true_iff in Good as [_ Known].
exact(bound_output_trace_transport flag _ _ s (dec_clock s) eq_refl Edge Origin Known).
+ exists(output_after_stmt p flag);split.
* change((true && output_flow (output_after_stmt p(output_after_stmt p flag)) p)%bool=true).
unfold output_after_stmt in *;destruct(framed _ _);exact Rest.
* intros Good;apply Bool.andb_true_iff in Good as [Frame Known].
exact(bound_output_trace_transport flag _ _ s u (framed_sound _ _ Frame _ _ _ H2 ltac:(destruct H3 as [->| ->];exact I)) Edge Origin Known).
+ exists false;split;[exact Rest|intros X;discriminate X].
+ exists(output_after_call key f flag);split;[exact Rest|].
intro Good;apply Bool.orb_true_iff in Good as [New|Old].
* apply Bool.andb_true_iff in New as [Key Name];apply bool_decide_spec in Key,Name;subst key f.
pose proof H as(vs & Args & Look & Fresh).
unfold lookup_code in Look;rewrite Code,output_wrapper_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as <- _ <-|discriminate].
destruct(shaped_one val ltac:(eassumption)) as (ptr & ->).
exists ptr,(set_locals ls(dec_clock s)),u,q,(set_var(strlit "out")(ValWord ptr)(set_locals(locals s)u));split.
-- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- split;[eapply reached_child;[exact Path|eapply bound_run;exact H]|].
split;[eassumption|split;[apply N.le_refl|]].
split.
++ match goal with Exec:evaluate(message_wrapper,_)=(Some(panSem.Return _),u) |- _=>
exact(eq_trans(evaluate_code_invariant _ _ _ _ Exec) Code)
end.
++ split;[reflexivity|split;[|split;[apply reached_root|eexists;exists args,sh;split;[exact Path|reflexivity]]]].
cbn [checked_output_tails] in TailCheck;apply Bool.andb_true_iff in TailCheck as [FreshTail _].
exact FreshTail.
* apply Bool.andb_true_iff in Old as [Key Known].
eapply(bound_output_trace_transport flag _ _ s _);[|exact Edge|exact Origin|exact Known].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=strlit "out")) as[->|];[discriminate Key|reflexivity].
Qed.
Lemma output_trace_reached:
code start=guest_table ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true /\output_trace flag p s.
Proof.
intros C Check T p s At;destruct(bound_output_trace_reached C Check T p s At)as(flag & Flow & Origin).
exists flag;split;[exact Flow|intros Live].
destruct(Origin Live)as(ptr & en & ret & tail & caller & Name & Entry & Run & Time & Code & Globals & Checked & Trace & _).
exists ptr,en,ret,tail,caller;auto 9.
Qed.
End Output.
End Qz5c0.

Module Qz5c1.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import extra.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters.
Import Qz64 Qze7 Qz1 Qz1c Qz362 Qzd0 Qz3 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition encoded_transaction_result (base:word 64) ret:=
exists (buf:word 64) n,w2n base<=w2n buf<w2n base+10 /\1<=n<=heapEnd /\
ret=panSem.RStruct[ValWord buf;ValWord(n2w n)].
Definition transaction_prefix:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t"))) Skip.
Lemma transaction_prefix_locals {F}(s t:state 64 F) dst p:
has_word s(strlit "start")dst ->has_word s(strlit "p")p ->
evaluate(transaction_prefix,s)=(None,t) ->
has_word t(strlit "p")p /\(has_word t(strlit "start")dst \/has_word t(strlit "start")(dst-n2w 1)%w).
Proof.
intros D P E;unfold transaction_prefix in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]in E;try discriminate E;destruct(negb _)in E.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as <-;auto. }
destruct(seq_done _ _ _ _ E)as(u & A & Store);destruct(assignment_state _ _ _ _ A)as(v & Read & ->).
cbn[eval OPT_MMAP loc]in Read;rewrite D in Read;injection Read as <-.
unfold has_word;rewrite(store_byte_locals _ _ _ _ Store);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma finished_transaction_pair {F}(s t:state 64 F) base dst p ret:
has_word s(strlit "start")dst ->has_word s(strlit "p")p ->
256<=w2n base ->w2n base<=w2n dst<w2n base+10 ->
w2n base+10<=w2n p<=heapEnd+225 ->
evaluate(panLang.Return(panLang.RStruct[loc "start";Op asm.Sub[loc "p";loc "start"]]),s)=(Some(panSem.Return ret),t) ->
encoded_transaction_result base ret.
Proof.
intros D P Low Dest End Run;pose proof(returned_expression _ _ _ _ Run)as R.
cbn[eval loc OPT_MMAP]in R;rewrite !D,P in R.
change(Some(panSem.RStruct[ValWord dst;ValWord(p-dst)%w])=Some ret)in R;injection R as <-.
exists dst,(w2n(p-dst)%w);rewrite n2w_w2n;split;[exact Dest|split;[|reflexivity]].
rewrite word_sub_w2n;[lia|apply WORD_LS;lia].
Qed.
End Qz5c1.

Module Qz5c2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.

Import Qz1b5 Qz376 Qz36f Qz18 Qz41 Qz1 Qz40 Qz1c5 Qzd4 Qze0 Qz370 Qz173 Qz81 Qze7.
Open Scope N_scope.
Local Opaque evaluate.
Definition with_row_width:=match access_encoding_body with Dec _ _ _ (Dec _ _ _ q)=>q|_=>Skip end.
Definition key_binding:=match prefix_target (decl_name "j") [strlit "ns"] with_row_width with Some p=>p|_=>Skip end.
End Qz5c2.

Module Qz5c3.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qz9d Qz3 Qz1 Qz65 Qz18 Qz38d Qz3f5 Qz386.
Open Scope N_scope.
Local Opaque evaluate.

(** Covers both address and storage-key writes in the access-list encoder. *)
Theorem access_string_output {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
9<=w2n len<=55 ->w2n dst+128<dimword 64 ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+w2n len)) /\w2n dst+(1+w2n len)<=heapEnd+31 /\
globals t=globals s /\unchanged_around_bytes s t (w2n dst)(1+w2n len).
Proof.
intros M D Nn Width Fit Run.
assert(Ne:len<>n2w 1) by (intros ->;change(9<=1<=55) in Width;lia).
pose proof(branch_guard s _ _ (n2w 1) Nn) as Guard;destruct(bool_decide _) eqn:Test in Guard;[apply bool_decide_spec in Test;contradiction|].
rewrite evaluate_eqn in Run;cbn [encode_bytes function_body Ast.guestFn_rlp_encode_bytes body evaluate_body] in Run;
rewrite fix_clock_evaluate,(take_false _ _ _ _ Guard),(evaluate_eqn Skip) in Run.
change(evaluate(string_long,s)=(Some(panSem.Return ret),t)) in Run.
destruct(short_string_long _ _ _ _ _ (proj1 M) D Nn (proj2 Width) ltac:(lia) Run) as (R & G & Mem).
destruct(completed_string_long _ _ _ _ _ M D Nn Fit Run) as (k & _ & End & Val & _).
unfold string_frontier in End.
assert(B:heapEnd+31<dimword 64) by (vm_compute;reflexivity).
assert(K:k<dimword 64) by lia.
rewrite R in Val;injection Val as Eq;change((1+w2n len) mod dimword 64=k mod dimword 64) in Eq.
rewrite !N.mod_small in Eq by lia.
repeat split;try assumption;lia.
Qed.
End Qz5c3.

Module Qz5c4.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz3f5 Qz392 Qz391.
Import Qz38e Qz5c3.
Definition put_fixed_bytes src width:=width_call(strlit "rlp_encode_bytes")[loc "p";src;Const(n2w width)].
Lemma fixed_bytes_advance {F} (s u t:state 64 F) p src width:
mapped s ->has_word s(strlit "p")p ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(put_fixed_bytes src width,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
has_word t(strlit "p")(p+n2w(1+width))%w /\w2n p+(1+width)<=heapEnd+31 /\
globals t=globals s /\unchanged_around_bytes s t (w2n p)(1+width) /\
forall key,key<>strlit "p" ->key<>strlit "w" ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros M P Width Fit Call Advance;destruct(width_call_result _ _ _ _ Call) as
(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s src) as [source|] in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width) by (rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
destruct(access_string_output entry z p _ val M D Nn ltac:(rewrite Id;exact Width) Fit Run) as (R & Bound & G & Mem).
rewrite Id in R,Bound,Mem;subst val;destruct(advance_by_width _ _ _ _ _ P Advance) as (Pt & Gt & Mt).
split;[exact Pt|split;[exact Bound|split;[exact(eq_trans Gt G)|split]]].
- intros a Outside;rewrite Mt;apply Mem;exact Outside.
- intros key Kp Kw;destruct(assignment_state _ _ _ _ Advance) as (v & _ & ->).
cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _] => destruct test;try congruence end;reflexivity.
Qed.

Definition key_source:exp 64:=Op asm.Add[loc "keys";Panop Mul[loc "j";Const(n2w 32)]].
Definition next_key:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition key_row:=Seq(put_fixed_bytes key_source 32)(Seq cursor_advance next_key).
Definition key_rows:=While(Cmp asm.Lower(loc "j")(loc "ns")) key_row.

Theorem encoded_keys {F} (s t:state 64 F) j ns p:
mapped s ->has_word s(strlit "j")j ->has_word s(strlit "ns")ns ->
has_word s(strlit "p")p ->w2n j<=w2n ns ->w2n p<=heapEnd+100 ->
evaluate(key_rows,s)=(None,t) ->
let bytes:=33*(w2n ns-w2n j) in
has_word t(strlit "p")(p+n2w bytes)%w /\w2n p+bytes<=N.max(w2n p)(heapEnd+31) /\
globals t=globals s /\unchanged_around_bytes s t (w2n p) bytes.
Proof.
remember(clock s) as fuel;revert s Heqfuel t j ns p.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t j ns p M J Ns P Le Fit E.
rewrite evaluate_eqn in E;cbn [key_rows evaluate_body eval loc] in E;rewrite J,Ns in E;cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E.
destruct(w2n j <? w2n ns) eqn:Test.
2:{ apply N.ltb_ge in Test;assert(Eq:w2n ns-w2n j=0) by lia;rewrite Eq;cbn;injection E as <-;rewrite(proj1 WORD_ADD_0);repeat split;try assumption;try lia;intros;reflexivity. }
apply N.ltb_lt in Test;cbn in E;destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(key_row,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(falls_through_sound key_row eq_refl _ _ _ Body) as Ordinary;destruct r;contradiction || discriminate E. }
destruct(seq_done _ _ _ _ Body) as (a & Call & Tail);destruct(seq_done _ _ _ _ Tail) as (b & Advance & Next).
assert(Room:heapEnd+256<dimword 64) by (vm_compute;reflexivity).
destruct(fixed_bytes_advance (dec_clock s) a b p key_source 32 M P ltac:(lia) ltac:(lia) Call Advance)
as (Pb & Bound & Gb & Outside & Keep).
assert(Jb:has_word b(strlit "j")j) by (unfold has_word;rewrite Keep by discriminate;exact J).
assert(Nb:has_word b(strlit "ns")ns) by (unfold has_word;rewrite Keep by discriminate;exact Ns).
destruct(assignment_state _ _ _ _ Next) as (v & Inc & U).
rewrite(increment_eval _ _ _ _ Jb) in Inc;injection Inc as <-.
assert(Ju:has_word u(strlit "j")(j+n2w 1)%w) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:has_word u(strlit "ns")ns) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Pu:has_word u(strlit "p")(p+n2w 33)%w) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pb).
assert(Jstep:w2n(j+n2w 1)%w=w2n j+1) by (apply frame_slot_offset;pose proof(w2n_lt ns);lia).
assert(Pstep:w2n(p+n2w 33)%w=w2n p+33) by (apply frame_slot_offset;lia).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t _ ns _ (mapped_preserved _ _ _ _ Body M) Ju Nu Pu
ltac:(rewrite Jstep;lia) ltac:(rewrite Pstep;lia) E) as (Ptr & End & G & Mem).
rewrite Jstep in Ptr,End,Mem;rewrite Pstep in End,Mem.
assert(Sum:33*(w2n ns-w2n j)=33+33*(w2n ns-(w2n j+1))) by lia.
cbn zeta;split;[rewrite Sum,<-word_add_n2w,WORD_ADD_ASSOC;exact Ptr|split;[lia|split]].
- rewrite G,U;exact Gb.
- intros addr Disjoint;rewrite Mem by (destruct Disjoint;[left|right];lia);rewrite U;apply Outside;destruct Disjoint;[left|right];lia.
Qed.

Import Qz19 Qz13c Qz1b5.
End Qz5c4.

Module Qz5c5.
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
Lemma written_header_length {F} (s t:state 64 F) result:
evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return result),t) ->
exists n,has_word s(strlit "n")n.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_write_header body evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
unfold has_word;destruct(FLOOKUP(locals s)(strlit "n")) as [[[n]| |]|];try discriminate E;exists n;reflexivity.
Qed.
Lemma returning_list_header {F} (s t:state 64 F) dst ret:
code s=guest_table ->has_word s(strlit "dst")dst ->w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
Proof.
intros C D Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "payload_len")) as [v|] in Tail;[|discriminate Tail];cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
destruct(written_header_length entry z ret Run) as (n & Nn).
apply(rlp_header_output_range entry z dst n ret C);try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition put_list_header e:=width_call(strlit "rlp_encode_list_header")[loc "p";e].
Lemma list_header_advance {F} (s u t:state 64 F) p e:
mapped s ->has_word s(strlit "p")p ->w2n p+9<=dimword 64 ->
evaluate(put_list_header e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=9 /\has_word t(strlit "p")(p+n2w k)%w /\globals t=globals s /\unchanged_around_bytes s t (w2n p) k.
Proof.
intros M P Fit Call Advance;destruct(width_call_result _ _ _ _ Call) as
(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s e) as [n|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_list_header entry z p val (proj1 M) D Fit Run) as (k & Bound & -> & G & Mem).
destruct(advance_by_width _ _ _ _ _ P Advance) as (Ptr & Gt & Mt).
exists k;split;[exact Bound|split;[exact Ptr|split;[exact(eq_trans Gt G)|intros a H;rewrite Mt;apply Mem;exact H]]].
Qed.
End Qz5c5.

Module Qz5c6.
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
Import Qz5c2 Qz5c4 Qz42 Qz4a Qz1c Qz40 Qz64.
Definition cursor_post {F} (s t:state 64 F) (p:word 64) cap:=
exists q,has_word t(strlit "p")q /\ w2n p<=w2n q<=cap /\ globals t=globals s /\
(forall a,w2n a+8<=w2n p ->memory t a=memory s a).
Lemma key_binding_post {F} (s t:state 64 F) p ns:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "ns")ns ->w2n p<=heapEnd+40 ->
evaluate(key_binding,s)=(None,t) ->cursor_post s t p (heapEnd+40).
Proof.
intros M P Ns Fit E;destruct(normal_decl _ _ _ _ _ _ E) as (zero & end_ & [= <-] & Tail & ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))s) in *.
assert(J:has_word entry(strlit "j")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nn:has_word entry(strlit "ns")ns) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns).
assert(Pe:has_word entry(strlit "p")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
destruct(seq_done _ _ _ _ Tail) as (u & Loop & Inc).
destruct(encoded_keys entry u _ ns p M J Nn Pe ltac:(change(0<=w2n ns);lia) ltac:(lia) Loop)
as (Q & Bound & G & Outside).
set(bytes:=33*(w2n ns-w2n(n2w 0:word 64))) in *.
assert(Room:heapEnd+100<dimword 64) by (vm_compute;reflexivity).
destruct(assignment_state _ _ _ _ Inc) as (v & _ & ->).
exists(p+n2w bytes)%w;split.
- apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q].
- rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros a Low;apply Outside;left;exact Low]].
Qed.

Import Qz5c5 Qz38b Qz55.
Definition row_path {F} cmd cap cap':=forall (s t:state 64 F) p ns,
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "ns")ns ->w2n p<=cap ->
evaluate(cmd,s)=(None,t) ->cursor_post s t p cap'.
Lemma row_decl {F} key shape e cmd a b:key<>strlit "p" ->key<>strlit "ns" ->
@row_path F cmd a b ->@row_path F (Dec key shape e cmd) a b.
Proof.
intros Kp Kn H s t p ns M P Ns Cap E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
set(entry:=set_var key v s) in *.
assert(Keep:forall name,name<>key ->FLOOKUP(locals entry)name=FLOOKUP(locals s)name).
{ intros name Ne;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(H entry u p ns M ltac:(unfold has_word;rewrite Keep by congruence;exact P)
ltac:(unfold has_word;rewrite Keep by congruence;exact Ns) Cap Run) as (q & Q & Range & G & Mem).
exists q;split;[apply leave_word;assumption|auto].
Qed.
Lemma row_header_measure {F} arg cmd a b:@row_path F cmd a b ->
@row_path F (DecCall(strlit "ih")One(strlit "rlp_list_header_len")[arg]cmd) a b.
Proof.
intros H s t p ns M P Ns Cap E;destruct(normal_bind _ _ _ _ _ _ _ E) as
(vs & body & ls & rt & val & z & u & _ & L & Measure & Run & ->).
rewrite(proj1 M) in L.
pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl
_ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) Measure) as Data.
set(entry:=set_var(strlit "ih")val(set_locals(locals s)z)) in *.
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Measure M).
destruct(H entry u p ns Me ltac:(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P)
ltac:(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns) Cap Run) as (q & Q & Range & G & Mem).
exists q;split;[apply leave_word;[discriminate|exact Q]|split;[exact Range|split]].
- exact(eq_trans G (f_equal snd Data)).
- intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data)).
Qed.

Definition cursor_pair {F} call cap cap':=forall (s u t:state 64 F) p,mapped s ->
has_word s(strlit "p")p ->w2n p<=cap ->evaluate(call,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->cursor_post s t p cap'.
Lemma row_pair {F} call tail a b c:framed(strlit "ns")call=true ->
@cursor_pair F call a b ->@row_path F tail b c ->
@row_path F (Seq call(Seq cursor_advance tail)) a c.
Proof.
intros Safe Head Tail s t p ns M P Ns Cap E;destruct(seq_done _ _ _ _ E) as (u & Call & Rest).
destruct(seq_done _ _ _ _ Rest) as (z & Advance & End).
destruct(Head _ _ _ _ M P Cap Call Advance) as (q & Q & Range & G & Mem).
assert(Nz:has_word z(strlit "ns")ns) by
(unfold has_word;rewrite(framed_sound (strlit "ns") cursor_advance eq_refl _ _ _ Advance Logic.I),(framed_sound _ _ Safe _ _ _ Call Logic.I);exact Ns).
pose proof(mapped_preserved _ _ _ _ Advance (mapped_preserved _ _ _ _ Call M)) as Mz.
destruct(Tail _ _ _ _ Mz Q Nz (proj2 Range) End) as (r & R & Bound & G' & Mem').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;rewrite Mem' by lia;apply Mem;exact Low]]].
Qed.
Lemma row_header {F} e cap:cap+9<dimword 64 ->@cursor_pair F (put_list_header e) cap (cap+9).
Proof.
intros Fit s u t p M P Cap E A;destruct(list_header_advance _ _ _ _ _ M P ltac:(lia) E A) as (k & B & Q & G & Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.
Lemma row_address {F} src cap:cap+128<dimword 64 ->@cursor_pair F (put_fixed_bytes src 20) cap (heapEnd+31).
Proof.
intros Fit s u t p M P Cap E A;destruct(fixed_bytes_advance _ _ _ _ _ 20 M P ltac:(lia) ltac:(lia) E A) as (Q & B & G & Mem & _).
exists(p+n2w 21)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.

Lemma row_after_width {F}:@row_path F with_row_width (heapEnd+40)(heapEnd+40).
Proof.
apply row_decl;[discriminate|discriminate|apply row_header_measure].
eapply(row_pair (put_list_header _) _);[reflexivity|apply row_header;vm_compute;reflexivity|].
eapply(row_pair (put_fixed_bytes _ 20) _);[reflexivity|apply row_address;vm_compute;reflexivity|].
eapply(row_pair (put_list_header _) _);[reflexivity|apply row_header;vm_compute;reflexivity|].
apply row_decl;[discriminate|discriminate|].
exact(@key_binding_post F).
Qed.
Import Qz1b5 Qz1c5.
Theorem access_row_output {F} (s t:state 64 F) p:
mapped s ->has_word s(strlit "p")p ->w2n p<=heapEnd+40 ->
evaluate(access_encoding_body,s)=(None,t) ->cursor_post s t p (heapEnd+40).
Proof.
intros M P Fit E;destruct(normal_decl _ _ _ _ _ _ E) as (rec & u & _ & R & ->).
destruct(normal_decl _ _ _ _ _ _ R) as (val & z & A & Body & ->).
destruct(scalar_load_word _ _ _ A) as (ns & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Pe:has_word entry(strlit "p")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:has_word entry(strlit "ns")ns) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(row_after_width entry z p ns M Pe Ns Fit Body) as (q & Q & Bound & G & Mem).
exists q;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Q]]|auto].
Qed.
End Qz5c6.

Module Qz5c7.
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
Import Qz5c2 Qz5c4 Qz42 Qz4a Qz1c Qz40 Qz64.
Import Qz5c6 Qz376 Qz36f Qz37c Qz1b5 Qz26 Qz81 Qze3 Qzc Qz10.
Import Qz181 Qzf0 Qz73.
Fixpoint closed_break (p:prog 64):bool:=
match p with Dec _ _ _ b|DecCall _ _ _ _ b=>closed_break b
|Seq a b=>closed_break a && closed_break b|While _ _=>true|_=>falls_through p end.
Lemma closed_break_sound {F} p:closed_break p=true ->forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;intros H st final E;try solve [exact(falls_through_sound _ H _ _ _ E)|exact(no_loop_break _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact(IHp H _ _ B).
- apply Bool.andb_true_iff in H as (A & B);destruct(evaluate(p1,st)) as [[r|] u] eqn:R;[injection E as -> _;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_)) as [[r|] u];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_)) as [r z] eqn:B;injection E as -> _;exact(IHp H _ _ B).
Qed.
Definition access_rows:=While(Cmp asm.Lower(loc "i")(loc "n"))access_encoding_body.
End Qz5c7.

Module Qz5c8.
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
Import Qz5c2 Qz5c4 Qz42 Qz4a Qz1c Qz40 Qz64.
Import Qz5c6 Qz376 Qz36f Qz37c Qz1b5 Qz26 Qz81 Qze3 Qzc Qz10.
Import Qz5c7 Qz2 Qz25.
Lemma access_rows_cursor {F} (s t:state 64 F) p:
mapped s ->has_word s(strlit "p")p ->w2n p<=heapEnd+40 ->
evaluate(access_rows,s)=(None,t) ->cursor_post s t p (heapEnd+40).
Proof.
remember(clock s) as fuel;revert s Heqfuel t p;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t p M P Fit E;rewrite evaluate_eqn in E;cbn [access_rows evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|] eqn:Guard;try discriminate E;destruct(negb _) eqn:Go.
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
apply Bool.negb_true_iff in Go;assert(NZ:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(lower_true _ _ _ _ Guard NZ) as (i & n & I & _).
pose proof(access_encoder_stride (dec_clock s) i I) as Inc.
destruct(evaluate(access_encoding_body,dec_clock s)) as [[r|] u] eqn:Body;rewrite ?Body in Inc.
{ destruct r;try discriminate E;try contradiction;exfalso;exact(closed_break_sound access_encoding_body eq_refl _ _ Body). }
destruct(access_row_output (dec_clock s) u p M P Fit Body) as (q & Q & Bound & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t q (mapped_preserved _ _ _ _ Body M) Q (proj2 Bound) E)
as (out & Out & Range & G' & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans G' G)|intros a Low;rewrite Keep by lia;apply Mem;exact Low]]].
Qed.

Import Qz5c5 Qz38b Qz55 Qz67 Qz4d Qz8f Qzdf.
Definition access_writer:=function_body guestFn_tx_put_access_list.
Theorem access_list_output {F} (s t:state 64 F) dst ret:
mapped s ->has_word s(strlit "dst")dst ->w2n dst<=heapEnd+31 ->
evaluate(access_writer,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=heapEnd+40 /\ret=ValWord(n2w bytes) /\
globals t=globals s /\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M D Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & pl & z & end_ & _ & L & Meas & Run & ->).
rewrite(proj1 M) in L.
pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "access_list_payload_len") eq_refl
_ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) Meas) as Data.
lazymatch type of Run with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Ms:mapped start) by exact(mapped_preserved _ _ _ _ Meas M).
assert(Dstart:has_word start(strlit "dst")dst) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (args & header & hs & sh & h & mid & fin & A & Lh & Header & Next & ->).
cbn [OPT_MMAP eval] in A;rewrite Dstart in A;destruct(FLOOKUP(locals start)(strlit "pl")) as [val|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 Ms),Fn in Lh;destruct(_ && _)%bool in Lh;[injection Lh as <- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(De:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:heapEnd+100<dimword 64) by (vm_compute;reflexivity).
destruct(returning_list_header entry mid dst h (proj1 Ms) De ltac:(lia) Header) as (width & Small & -> & Gh & Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (p & endp & Add & R & ->).
cbn [eval OPT_MMAP set_var set_locals locals] in Add;rewrite !FLOOKUP_UPDATE in Add;rewrite Dstart in Add;injection Add as <-.
rewrite(proj1 WORD_ADD_0) in R.
destruct(returned_decl _ _ _ _ _ _ _ R) as (zero & last & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(P:has_word first(strlit "p")(dst+n2w width)%w) by
(unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:has_word first(strlit "dst")dst) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dstart).
assert(Mf:mapped first) by exact(mapped_preserved _ entry _ _ Header Ms).
assert(Start:w2n(dst+n2w width)%w=w2n dst+width) by (apply frame_slot_offset;lia).
destruct(seq_return_after access_rows _ first last ret (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) access_rows eq_refl) Tail)
as (u & Loop & End).
destruct(access_rows_cursor first u _ Mf P ltac:(rewrite Start;lia) Loop) as (q & Q & Bound & G & Keep).
assert(Du:has_word u(strlit "dst")dst) by (unfold has_word;rewrite(framed_sound (strlit "dst") access_rows eq_refl _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w)) by (cbn [eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(encoding_return _ _ _ _ _ Sub End) as (-> & ->).
rewrite Start in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite <-(word_sub_w2n q dst) by (apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G (eq_trans Gh (f_equal snd Data)))|intros addr Low].
change(memory u addr=memory s addr);rewrite Keep by (rewrite Start;lia).
exact(eq_trans(Hmem addr (or_introl Low))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End Qz5c8.

Module Qz5c9.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz3f5 Qz392 Qz391.
Definition put_calldata:=width_call(strlit "rlp_encode_bytes")[loc "p";tx_field 192;tx_field 200].
Import Qz38e Qz1c5.
Definition after_calldata:=match before_calldata with Seq _ (Seq _ q)=>q|_=>Skip end.
End Qz5c9.

Module Qz5ca.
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
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qz1c6 Qzf0 Qz1c.
Definition field_cursor {F} cmd cap cap':=forall (s t:state 64 F) p,mapped s ->
has_word s(strlit "p")p ->w2n p<=cap ->evaluate(cmd,s)=(None,t) ->cursor_post s t p cap'.
Lemma optional_cursor {F} guard cmd cap cap':cap<=cap' ->@field_cursor F cmd cap cap' ->
@field_cursor F (If guard cmd Skip) cap cap'.
Proof.
intros Fits Step s t p M P Fit E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s guard) as [[[w]| |]|];try discriminate E;destruct(negb _);[exact(Step _ _ _ M P Fit E)|].
rewrite evaluate_eqn in E;injection E as <-;exists p;repeat split;try assumption;try lia;auto.
Qed.


Definition access_call:=width_call(strlit "tx_put_access_list")[loc "p";tx_field 208;tx_field 216].
Definition access_field:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))(Seq access_call cursor_advance) Skip.
Definition after_access_field:=match after_calldata with Seq _ rest=>rest|_=>Skip end.
Lemma access_call_cursor {F}:@field_cursor F (Seq access_call cursor_advance)(heapEnd+31)(heapEnd+40).
Proof.
intros s t p M P Fit E;destruct(seq_done _ _ _ _ E) as (u & Call & Advance).
destruct(width_call_result _ _ _ _ Call) as (vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(tx_field 208)) as [r|] in Args;[|discriminate Args];destruct(eval s(tx_field 216)) as [n|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(access_writer,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(access_list_output entry z p val M D Fit Run) as (k & Lo & Hi & -> & G & Mem).
destruct(advance_by_width _ _ _ _ k P Advance) as (Q & Gt & Mt).
assert(Room:heapEnd+40<dimword 64) by (vm_compute;reflexivity).
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;apply Mem;exact H]]].
Qed.
End Qz5ca.

Module Qz5cb.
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
Import Qz5c2 Qz5c4 Qz42 Qz4a Qz1c Qz40 Qz64.
Import Qz5c6 Qz376 Qz36f Qz37c Qz1b5 Qz26 Qz81 Qze3 Qzc Qz10.
Import Qz5c7 Qz2 Qz25.
Import Qz5ca Qzf0 Qz4d Qz67 Qz8f Qzdf.
Definition blob_writer:=function_body guestFn_tx_put_blob_hashes.
Definition blob_source:exp 64:=Op asm.Add[loc "buf";Panop Mul[loc "i";Const(n2w 32)]].
Definition increment_i:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition blob_row:=Seq(put_fixed_bytes blob_source 32)(Seq cursor_advance increment_i).
Definition blob_rows:=While(Cmp asm.Lower(loc "i")(loc "n"))blob_row.
Lemma blob_row_cursor {F} cap:heapEnd+31<=cap ->cap+128<dimword 64 ->@field_cursor F blob_row cap cap.
Proof.
intros Lo Fit s t p M P Cap E;destruct(seq_done _ _ _ _ E) as (u & A & More).
destruct(seq_done _ _ _ _ More) as (z & Adv & Inc).
destruct(fixed_bytes_advance _ _ _ _ _ 32 M P ltac:(lia) ltac:(lia) A Adv) as (Q & Bound & G & Mem & _).
destruct(assignment_state _ _ _ _ Inc) as (v & _ & ->).
exists(p+n2w 33)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q|].
rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]].
Qed.
Lemma cursor_while {F} g row cap:falls_through row=true ->@field_cursor F row cap cap ->@field_cursor F (While g row) cap cap.
Proof.
intros Falls Head s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t p M P Fit E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(falls_through_sound row Falls _ _ _ Body) as Ord;destruct r;discriminate E || contradiction. }
destruct(Head (dec_clock s) u p M P Fit Body) as (q & Q & Range & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t q (mapped_preserved _ _ _ _ Body M) Q (proj2 Range) E)
as (out & Out & Bound & Gu & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;rewrite Keep by lia;apply Mem;exact H]]].
Qed.

Import Qz5c5 Qz4f Qz197.
Definition stream_body (size:exp 64) rows:prog 64:=
DecCall(strlit "w") One (strlit "rlp_encode_list_header")[loc "dst";size]
(Dec(strlit "p") One (Op asm.Add[loc "dst";loc "w"])
(Dec(strlit "i") One (Const(n2w 0))(Seq rows(panLang.Return(Op asm.Sub[loc "p";loc "dst"]))))).
Definition anchored_post {F} (s t:state 64 F) (base p:word 64) cap:=
exists q,has_word t(strlit "p")q /\w2n p<=w2n q<=cap /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Definition anchored_cursor {F} rows cap cap':=forall (s t:state 64 F) base top p,mapped s ->
has_word s(strlit "p")p ->w2n base<=w2n p<=cap ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n heap_limit ->
evaluate(rows,s)=(None,t) ->anchored_post s t base p cap'.
Lemma anchor_field_cursor {F} rows a b:@field_cursor F rows a b ->@anchored_cursor F rows a b.
Proof.
intros Cmd s t base top p M P Fit Hp Range E;destruct(Cmd s t p M P (proj2 Fit) E) as (q & Q & Pos & G & Keep).
exists q;split;[exact Q|split;[exact Pos|split;[exact G|intros addr Low;apply Keep;lia]]].
Qed.
Theorem stream_body_output {F} size rows cap cap' (s t:state 64 F) (base top dst:word 64) ret:
framed(strlit "dst")rows=true ->all_returns(fun _=>false)rows=true ->
@anchored_cursor F rows cap cap' ->cap<dimword 64 ->
mapped s ->has_word s(strlit "dst")dst ->w2n base<=w2n dst ->w2n dst+9<=cap ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n heap_limit ->
evaluate(stream_body size rows,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=cap' /\ret=ValWord(n2w bytes) /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros Fr NoReturn Cursor Room M D Low Fit Hp Limits Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (args & header & hs & sh & h & mid & fin & A & Lh & Header & Next & ->).
cbn [OPT_MMAP] in A;change(eval s(loc "dst")=Some(ValWord dst)) in D;rewrite D in A;destruct(eval s size) as [v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 M),Fn in Lh;destruct(_ && _)%bool in Lh;[injection Lh as <- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(De:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_list_header entry mid dst h (proj1 M) De ltac:(lia) Header) as (width & Small & -> & Gh & Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (p & endp & Add & R & ->).
cbn [loc eval OPT_MMAP set_var set_locals locals] in Add;rewrite !FLOOKUP_UPDATE in Add;change(has_word s(strlit "dst")dst) in D;rewrite D in Add;injection Add as <-.
rewrite(proj1 WORD_ADD_0) in R.
destruct(returned_decl _ _ _ _ _ _ _ R) as (zero & last & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(P:has_word first(strlit "p")(dst+n2w width)%w) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:has_word first(strlit "dst")dst) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Mf:mapped first) by exact(mapped_preserved _ entry _ _ Header M).
assert(Pos:w2n(dst+n2w width)%w=w2n dst+width) by (apply frame_slot_offset;lia).
destruct(seq_return_after rows _ first last ret (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) rows NoReturn) Tail) as (u & Loop & End).
assert(Hf:FLOOKUP(globals first)(strlit "heap_ptr")=Some(ValWord top)) by (change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord top));rewrite Gh;exact Hp).
destruct(Cursor first u base top _ Mf P ltac:(rewrite Pos;lia) Hf Limits Loop) as (q & Q & Bound & G & Keep).
assert(Du:has_word u(strlit "dst")dst) by (unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w)) by (cbn [eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(encoding_return _ _ _ _ _ Sub End) as (-> & ->).
rewrite Pos in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite <-(word_sub_w2n q dst) by (apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G Gh)|intros addr H;change(memory u addr=memory s addr);rewrite Keep by exact H;apply Hmem;left;lia].
Qed.

Definition list_output {F} func a b:=forall (s t:state 64 F) (base top dst:word 64) ret,mapped s ->
has_word s(strlit "dst")dst ->w2n base<=w2n dst<=a ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n heap_limit ->
evaluate(func,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=b /\ret=ValWord(n2w bytes) /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Theorem blob_list_output {F}:@list_output F blob_writer (heapEnd+73)(heapEnd+82).
Proof.
intros s t base top dst ret M D B Hp Range E.
eapply(stream_body_output (Panop Mul[Const(n2w 33);loc "n"]) blob_rows (heapEnd+82) (heapEnd+82) s t base top dst ret);
[reflexivity|reflexivity|apply anchor_field_cursor,cursor_while;[reflexivity|apply blob_row_cursor;vm_compute;discriminate || reflexivity]|
vm_compute;reflexivity|exact M|exact D|lia|lia|exact Hp|exact Range|exact E].
Qed.
End Qz5cb.

Module Qz5cc.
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
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qz1c6 Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Lemma anchored_pair_then {F} call tail a b c:
@anchored_cursor F (Seq call cursor_advance) a b ->@anchored_cursor F tail b c ->
@anchored_cursor F (Seq call(Seq cursor_advance tail)) a c.
Proof.
intros H T s t base top p M P Pos Hp Range E;destruct(seq_done _ _ _ _ E) as (u & Call & Rest).
destruct(seq_done _ _ _ _ Rest) as (z & A & End).
assert(Pair:evaluate(Seq call cursor_advance,s)=(None,z)) by (rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,Call;exact A).
destruct(H s z base top p M P Pos Hp Range Pair) as (q & Q & B & G & Keep).
destruct(T z t base top q (mapped_preserved _ _ _ _ Pair M) Q ltac:(lia) ltac:(rewrite G;exact Hp) Range End) as (r & R & B' & G' & Keep').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;exact(eq_trans(Keep' addr Low)(Keep addr Low))]]].
Qed.
Lemma anchored_scalar {F} e a:a+56<dimword 64 ->@anchored_cursor F (Seq(put_scalar e)cursor_advance) a (a+33).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(seq_done _ _ _ _ E) as (u & Call & Step).
destruct(scalar_field_effect s u t base p top e (proj1 M) P Hp Range (proj1 Pos) ltac:(lia) Call Step)
as (n & Small & Q & G & Keep).
exists(p+n2w n)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|auto]].
Qed.
Definition list_call f x y:=width_call f [loc "p";x;y].
Lemma anchored_list_call {F} f x y arg1 arg2 func a b:
FLOOKUP guest_table f=Some([(strlit "dst",One);(arg1,One);(arg2,One)],(func,One)) ->
arg1<>strlit "dst" ->arg2<>strlit "dst" -> b<dimword 64 ->@list_output F func a b ->
@anchored_cursor F (Seq(list_call f x y)cursor_advance) a b.
Proof.
intros Fn K1 K2 Room Output s t base top p M P Pos Hp Range E;destruct(seq_done _ _ _ _ E) as (u & Call & Advance).
destruct(width_call_result _ _ _ _ Call) as (vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s x) as [v|] in Args;[|discriminate Args];destruct(eval s y) as [w|] in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;
cbn;repeat match goal with |- context[if ?z then _ else _]=>destruct z;try congruence end;reflexivity. }
destruct(Output entry z base top p val M D Pos Hp Range Run) as (k & Lo & Hi & -> & G & Mem).
destruct(advance_by_width _ _ _ _ k P Advance) as (Q & Gt & Mt).
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;exact(Mem addr H)]]].
Qed.
Lemma anchored_optional {F} guard cmd a b:a<=b ->@anchored_cursor F cmd a b ->
@anchored_cursor F (If guard cmd Skip) a b.
Proof.
intros Fit H s t base top p M P Pos Hp Range E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s guard) as [[[w]| |]|];try discriminate E;destruct(negb _);[exact(H s t base top p M P Pos Hp Range E)|].
rewrite evaluate_eqn in E;injection E as <-;exists p;repeat split;try assumption;try lia;auto.
Qed.
Import Qz8f Qzfd.




Definition blob_field:=match after_access_field with Seq f _=>f|_=>Skip end.
Definition after_blob_field:=match after_access_field with Seq _ rest=>rest|_=>Skip end.
End Qz5cc.

Module Qz5cd.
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
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qz1c6 Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz55 Qz40 Qz64 Qz19 Qz13c Qz67.
Definition auth_writer:=function_body guestFn_tx_put_authorizations.
Definition auth_row:=snd(product_outer guestFn_tx_put_authorizations).
Definition auth_rows:=While(Cmp asm.Lower(loc "i")(loc "n"))auth_row.

Lemma anchored_word {F} e a:a+9<dimword 64 ->@anchored_cursor F (emit_word e) a (a+9).
Proof.
intros Room;apply anchor_field_cursor;intros s t p M P Fit E.
destruct(word_emission_range _ _ _ _ (proj1 M) P ltac:(lia) E) as (k & B & Q & G & Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]]].
Qed.
Lemma anchored_cursor_pair {F} call a b:@cursor_pair F call a b ->@anchored_cursor F (Seq call cursor_advance) a b.
Proof. intros Pair;apply anchor_field_cursor;intros s t p M P Fit E;destruct(seq_done _ _ _ _ E) as (u & A & B);exact(Pair s u t p M P Fit A B). Qed.
Lemma anchored_decl {F} name sh e cmd a b:name<>strlit "p" ->@anchored_cursor F cmd a b ->@anchored_cursor F (Dec name sh e cmd) a b.
Proof.
intros K Cmd s t base top p M P Pos Hp Range E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Body & ->).
set(entry:=set_var name v s) in *.
assert(Pe:has_word entry(strlit "p")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(Cmd entry u base top p M Pe Pos Hp Range Body) as (q & Q & B & G & Keep).
exists q;split;[apply leave_word;assumption|auto].
Qed.
Lemma anchored_measure {F} name sh f es cmd a b:name<>strlit "p" ->reader_env sizing_readers f=true ->
@anchored_cursor F cmd a b ->@anchored_cursor F (DecCall name sh f es cmd) a b.
Proof.
intros K Read H s t base top p M P Pos Hp Range E;destruct(normal_bind _ _ _ _ _ _ _ E) as
(vs & body & ls & rt & val & z & u & _ & L & Measure & Run & ->).
rewrite(proj1 M) in L;pose proof(checked_readers_sound sizing_readers sizing_readers_checked f Read _ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) Measure) as Data.
set(entry:=set_var name val(set_locals(locals s)z)) in *.
assert(Pe:has_word entry(strlit "p")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
assert(Gz:globals z=globals s) by exact(f_equal snd Data).
destruct(H entry u base top p (mapped_preserved _ _ _ _ Measure M) Pe Pos ltac:(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp) Range Run)
as (q & Q & B & G & Mem).
exists q;split;[apply leave_word;assumption|split;[exact B|split;[exact(eq_trans G Gz)|intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data))]]].
Qed.
Lemma local_cursor {F} name e cap:name<>strlit "p" ->@anchored_cursor F (Assign Local name e) cap cap.
Proof.
intros K s t base top p M P Fit Hp Range E;destruct(assignment_state _ _ _ _ E) as (v & _ & ->).
exists p;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P|];repeat split;try lia;auto.
Qed.
Lemma auth_row_cursor {F}:@anchored_cursor F auth_row (heapEnd+115)(heapEnd+115).
Proof.
apply anchored_decl;[discriminate|apply anchored_measure;[discriminate|reflexivity|]].
eapply(anchored_pair_then (put_list_header _) _);[apply anchored_cursor_pair,row_header;vm_compute;reflexivity|].
eapply(anchored_pair_then (put_scalar _) _);[apply anchored_scalar;vm_compute;reflexivity|].
eapply(anchored_pair_then (put_fixed_bytes _ 20) _);[apply anchored_cursor_pair,row_address;vm_compute;reflexivity|].
do 2 (eapply(anchored_pair_then (width_call(strlit "rlp_encode_word")_) _);[apply anchored_word;vm_compute;reflexivity|]).
do 2 (eapply(anchored_pair_then (put_scalar _) _);[apply anchored_scalar;vm_compute;reflexivity|]).
apply local_cursor;discriminate.
Qed.

Lemma anchored_while {F} g row cap:falls_through row=true ->@anchored_cursor F row cap cap ->@anchored_cursor F (While g row) cap cap.
Proof.
intros Falls Head s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t base top p M P Pos Hp Range E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(falls_through_sound row Falls _ _ _ Body) as Ord;destruct r;discriminate E || contradiction. }
destruct(Head (dec_clock s) u base top p M P Pos Hp Range Body) as (q & Q & B & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t base top q (mapped_preserved _ _ _ _ Body M) Q ltac:(lia)
ltac:(rewrite G;exact Hp) Range E) as (out & Out & Bound & Gu & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;exact(eq_trans(Keep addr H)(Mem addr H))]]].
Qed.
Theorem auth_list_output {F}:@list_output F auth_writer (heapEnd+82)(heapEnd+115).
Proof.
intros s t base top dst ret M D Pos Hp Range Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & body & ls & sh & v & z & u & _ & L & Measure & Rest & ->).
rewrite(proj1 M) in L;pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "auth_list_payload_len") eq_refl
_ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) Measure) as Data.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(De:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Gz:globals z=globals s) by exact(f_equal snd Data).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord top)) by (change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp).
destruct(stream_body_output (loc "total") auth_rows (heapEnd+115)(heapEnd+115) entry u base top dst ret
eq_refl eq_refl (anchored_while _ auth_row _ eq_refl (@auth_row_cursor F)) ltac:(vm_compute;reflexivity)
(mapped_preserved _ _ _ _ Measure M) De (proj1 Pos) ltac:(lia) He Range Rest) as (k & Small & Bound & R & G & Keep).
exists k;split;[exact Small|split;[exact Bound|split;[exact R|split;[exact(eq_trans G Gz)|intros addr H;exact(eq_trans(Keep addr H)(f_equal(fun mg=>fst mg addr)Data))]]]].
Qed.
Definition auth_field:=match after_blob_field with Seq field _=>field|_=>Skip end.
Definition after_auth_field:=match after_blob_field with Seq _ tail=>tail|_=>Skip end.
End Qz5cd.

Module Qz5ce.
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
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qz1c6 Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz55 Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Definition signature_field:=match after_auth_field with Seq p _=>p|_=>Skip end.
Definition after_signature:=match after_auth_field with Seq _ p=>p|_=>Skip end.
Definition chain_id_field:=match after_signature with Seq p _=>p|_=>Skip end.
Definition finish_encoding:=match after_signature with Seq _ p=>p|_=>Skip end.
Lemma signature_cursor {F}:@anchored_cursor F signature_field (heapEnd+115)(heapEnd+214).
Proof.
apply anchored_optional;[lia|].
do 2 (eapply(anchored_pair_then (put_scalar _) _);[apply anchored_scalar;vm_compute;reflexivity|]).
apply anchored_scalar;vm_compute;reflexivity.
Qed.
Definition empty_pair:prog 64:=Seq(StoreByte(loc "p")(Const(n2w 128)))
(Seq(StoreByte(increment(strlit "p")(n2w 1))(Const(n2w 128)))(Assign Local(strlit "p")(increment(strlit "p")(n2w 2)))).
Lemma chain_empty_bytes {F} a:a+2<dimword 64 ->@anchored_cursor F empty_pair a (a+2).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (z & B & Adv).
destruct(byte_write_range (loc "p") _ s u p (w2n p) 1 P ltac:(lia) A) as (Lu & Gu & Mu).
assert(Pu:has_word u(strlit "p")p) by (unfold has_word;rewrite Lu;exact P).
pose proof(increment_eval u _ _ (n2w 1) Pu) as Ad.
assert(One:w2n(p+n2w 1)%w=w2n p+1) by (apply frame_slot_offset;lia).
destruct(byte_write_range _ _ u z _ (w2n p+1) 1 Ad ltac:(rewrite One;lia) B) as (Lz & Gz & Mz).
assert(Pz:has_word z(strlit "p")p) by (unfold has_word;rewrite Lz;exact Pu).
destruct(assignment_state _ _ _ _ Adv) as (v & V & ->);rewrite(increment_eval _ _ _ _ Pz) in V;injection V as <-.
exists(p+n2w 2)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite frame_slot_offset by lia;split;[lia|split;[exact(eq_trans Gz Gu)|intros addr H;change(memory z addr=memory s addr);rewrite Mz by (left;lia);apply Mu;left;lia]].
Qed.
Lemma chain_id_cursor {F}:@anchored_cursor F chain_id_field (heapEnd+214)(heapEnd+225).
Proof.
apply anchored_optional;[lia|].
eapply(anchored_pair_then (width_call(strlit "rlp_encode_word")_) _);[apply anchored_word|apply chain_empty_bytes];vm_compute;reflexivity.
Qed.
Import Qz1a Qzfd Qz8f.
Lemma chain_id_nonreturn {F}:@cannot_return F chain_id_field.
Proof.
intros s t v E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance empty_pair)) Skip,s)=(Some(panSem.Return v),t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;discriminate E. }
destruct(returning_sequence (width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"]) _ _ _ _ eq_refl E) as (u & _ & Tail).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Tail) as (z & _ & End).
pose proof(stores_finish empty_pair z eq_refl) as Ordinary;rewrite End in Ordinary;exact Ordinary.
Qed.
End Qz5ce.

Module Qz5cf.
Import Qz5c1.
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
Definition type_prefix:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t"))) Skip.
Lemma type_prefix_frame {F} (s t:state 64 F) (base start:word 64):
has_word s(strlit "start")start ->w2n base<w2n start ->
evaluate(type_prefix,s)=(None,t) ->globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros P Low E;unfold type_prefix in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;injection E as <-;auto. }
destruct(seq_done _ _ _ _ E) as (u & A & B);destruct(assignment_state _ _ _ _ A) as (val & Sub & ->).
cbn [eval loc OPT_MMAP] in Sub;rewrite P in Sub;injection Sub as <-.
set(dst:=(start-n2w 1)%w).
assert(Pos:w2n dst=w2n start-1) by (unfold dst;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n start);lia]).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "start")dst) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (loc "start") _ _ _ dst (w2n dst) 1 D ltac:(lia) B) as (_ & G & Mem).
split;[exact G|intros addr H;apply Mem;left;lia].
Qed.
Lemma type_prefix_noreturn {F}:@cannot_return F type_prefix.
Proof.
intros s t ret E;unfold type_prefix in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _);[|rewrite(evaluate_eqn Skip) in E;discriminate E].
lazymatch type of E with evaluate(?cmd,_)=_=>pose proof(stores_finish cmd s eq_refl) as X end;rewrite E in X;exact X.
Qed.
Lemma final_header_pair_frame {F} (s t:state 64 F) (base:word 64) ret:
code s=guest_table ->has_word s(strlit "body")(base+n2w 10)%w ->w2n base+20<dimword 64 ->
evaluate(finish_encoding,s)=(Some(panSem.Return ret),t) ->
(forall p,has_word s(strlit "p")p ->256<=w2n base ->w2n base+10<=w2n p<=heapEnd+225 ->encoded_transaction_result base ret) /\
(globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E) as (val & u & Sub & Run & ->).
destruct(op_returns_word _ _ _ _ Sub) as (len & ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s) in *.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & h & z & last & Args & Look & Measure & Next & ->).
cbn [OPT_MMAP eval] in Args;unfold s1 in Args;cbn [set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by (vm_compute;reflexivity).
change(code s1) with (code s) in Look;rewrite C in Look.
pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl _ _ _ _ Look (set_locals ls(dec_clock s1)) z _ C Measure) as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(L:has_word entry(strlit "payload_len")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(list_length_range entry z len h C L Measure) as (width & Small & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (start & final & V & Tail & ->).
unfold s1 in V;cbn [eval loc OPT_MMAP set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as <-.
set(dst:=(base+n2w 10-n2w width)%w).
assert(B10:w2n(base+n2w 10)%w=w2n base+10) by (apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by (rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+10-width) by (unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st) in * end.
assert(S:has_word at_start(strlit "start")dst) by (unfold at_start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"]) _ _ _ _ eq_refl Tail) as (a & Call & After).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (args & hd & hs & sh & rv & done_ & A & Look & Header & _ & ->).
cbn [OPT_MMAP loc eval] in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len")) as [v|] in A;[injection A as <-|discriminate A].
assert(Ca:code at_start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure) C).
assert(Fh:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st) in * end.
assert(D:has_word he(strlit "dst")dst) by (unfold he,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_list_header he done_ dst rv Ca D ltac:(lia) Header) as (k & _ & _ & Gh & Mem).
destruct(seq_return_after type_prefix _ _ _ _ type_prefix_noreturn After) as (post & Tag & End).
destruct(type_prefix_frame (set_locals(locals at_start)done_) post base dst S ltac:(lia) Tag) as (Gt & Keep).
split.
{ intros p P Floor PosP.
assert(Ps:has_word at_start(strlit "p")p).
{ unfold at_start,s1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P. }
destruct(transaction_prefix_locals (set_locals(locals at_start)done_) post dst p S Ps Tag)as(Ppost & [AtDst|AtPrevious]).
- apply(finished_transaction_pair post _ base dst p ret AtDst Ppost Floor ltac:(lia) PosP End).
- assert(Previous:w2n(dst-n2w 1)%w=w2n dst-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n dst);lia]).
apply(finished_transaction_pair post _ base (dst-n2w 1)%w p ret AtPrevious Ppost Floor ltac:(lia) PosP End). }
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval post _) as [res|] in End;[|discriminate End];destruct(_ <=? _) in End;[injection End as _ <-|discriminate End].
split;[exact(eq_trans Gt (eq_trans Gh (f_equal snd Data)))|intros addr Low].
change(memory post addr=memory s addr);rewrite Keep by exact Low.
assert(Safe:w2n addr+8<=w2n dst) by lia;exact(eq_trans(Mem addr (or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End Qz5cf.

Module Qz5d0.
Import Qz5c1.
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
Import Qz362 Qz5cf Qz3f5 Qz38d Qz1c5.
Definition encoder_tail {F} cmd cap:=forall (s t:state 64 F) (base top p:word 64) ret,
mapped s ->has_word s(strlit "body")(base+n2w 10)%w ->has_word s(strlit "p")p ->
w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->
(256<=w2n base ->w2n base+10<=w2n p ->encoded_transaction_result base ret) /\
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma prepend_frame {F} head tail a b:@cannot_return F head ->(forall (s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body")) ->
@anchored_cursor F head a b ->@encoder_tail F tail b ->@encoder_tail F (Seq head tail) a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(seq_return_after _ _ _ _ _ No E) as (u & H & End).
destruct(Head s u base top p M P Pos Hp Range H) as (q & Q & B & G & Mem).
assert(Bu:has_word u(strlit "body")(base+n2w 10)%w) by (unfold has_word;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret (mapped_preserved _ _ _ _ H M) Bu Q ltac:(lia) ltac:(rewrite G;exact Hp) Range End) as (Value & Gt & K).
split;[intros Lo Start;apply Value;lia|].
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma prepend_field {F} head tail a b:@cannot_return F head ->framed(strlit "body")head=true ->
@anchored_cursor F head a b ->@encoder_tail F tail b ->@encoder_tail F (Seq head tail) a.
Proof. intros No Fr;apply prepend_frame;[exact No|intros s t E;exact(framed_sound _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma prepend_ordinary {F} head tail a b:falls_through head=true ->framed(strlit "body")head=true ->
@anchored_cursor F head a b ->@encoder_tail F tail b ->@encoder_tail F (Seq head tail) a.
Proof. intros Fh;apply prepend_field;intros s t v E;exact(falls_through_sound _ Fh _ _ _ E). Qed.
Lemma sequence_assoc_eval {F} p q r (s:state 64 F):
evaluate(Seq p(Seq q r),s)=evaluate(Seq(Seq p q)r,s).
Proof.
rewrite (evaluate_eqn(Seq p _)),(evaluate_eqn(Seq(Seq p q)r));cbn [evaluate_body];rewrite !fix_clock_evaluate,(evaluate_eqn(Seq p q));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s)) as [[v|] u];[reflexivity|rewrite(evaluate_eqn(Seq q r));cbn [evaluate_body];rewrite fix_clock_evaluate;reflexivity].
Qed.
Lemma prepend_pair {F} call tail a b:falls_through call=true ->framed(strlit "body")call=true ->
@anchored_cursor F (Seq call cursor_advance) a b ->@encoder_tail F tail b ->@encoder_tail F (Seq call(Seq cursor_advance tail)) a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite sequence_assoc_eval in E.
eapply(prepend_ordinary (Seq call cursor_advance) tail a b);[cbn [falls_through];rewrite Fall;reflexivity|cbn [framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Lemma chain_id_keeps_body {F} (s t:state 64 F):evaluate(chain_id_field,s)=(None,t) ->
FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body").
Proof.
intro E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance empty_pair)) Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[v]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;injection E as <-;reflexivity. }
destruct(seq_done _ _ _ _ E) as (a & Call & R);destruct(seq_done _ _ _ _ R) as (b & Adv & Empty).
destruct(seq_done _ _ _ _ Empty) as (c & Byte & Last);destruct(seq_done _ _ _ _ Last) as (d & Byte2 & Inc).
rewrite(framed_sound (strlit "body") (Assign Local(strlit "p")(increment(strlit "p")(n2w 2))) eq_refl _ _ _ Inc Logic.I),
(store_byte_locals _ _ _ _ Byte2),(store_byte_locals _ _ _ _ Byte),(framed_sound (strlit "body") cursor_advance eq_refl _ _ _ Adv Logic.I).
exact(framed_sound (strlit "body") (width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"]) eq_refl _ _ _ Call Logic.I).
Qed.
Lemma encoder_after_calldata {F}:@encoder_tail F after_calldata (heapEnd+31).
Proof.
apply(prepend_ordinary access_field _ _ (heapEnd+40));[reflexivity|reflexivity|apply anchor_field_cursor,optional_cursor;[lia|apply access_call_cursor]|].
apply(prepend_ordinary blob_field _ _ (heapEnd+82));[reflexivity|reflexivity| |].
- apply anchored_optional;[lia|];eapply(anchored_pair_then (put_scalar _) _);[apply anchored_scalar;vm_compute;reflexivity|].
apply(anchored_list_call _ _ _ (strlit "buf")(strlit "n") blob_writer);[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply blob_list_output].
- apply(prepend_ordinary auth_field _ _ (heapEnd+115));[reflexivity|reflexivity| |].
+ apply anchored_optional;[lia|];apply(anchored_list_call _ _ _ (strlit "recs")(strlit "n") auth_writer);
[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply auth_list_output].
+ apply(prepend_ordinary signature_field _ _ (heapEnd+214));[reflexivity|reflexivity|apply signature_cursor|].
apply(prepend_frame chain_id_field _ _ (heapEnd+225));[apply chain_id_nonreturn|apply chain_id_keeps_body|apply chain_id_cursor|].
intros s t base top p ret M B P Pos Hp Range E.
assert(Fit:w2n base+20<dimword 64)by(assert(w2n heap_limit+20<dimword 64)by(vm_compute;reflexivity);lia).
destruct(final_header_pair_frame s t base ret (proj1 M) B Fit E)as[Result Frame].
split;[intros Low Start;apply(Result p P Low);lia|exact Frame].
Qed.
End Qz5d0.

Module Qz5d1.
Import Base.
Import string.
Import words alignment.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz81 Qz1 Qz63 Qz2e0 Qz314 Qz316 Qz32c Qz32d Qz5d0.
Open Scope N_scope.
Local Opaque evaluate.

Theorem paired_prefix_arenas {F} (root:prog 64) (start s v u:state 64 F) a b tail tag:
pair_tag a b=Some tag -> code s=guest_table ->guest_arenas s ->
reached root start (Seq a (Seq b tail)) s ->
(forall scratch frame,
eval s (scratch_operand tag)=Some(ValWord scratch) ->eval s (frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->
evaluate(a,s)=(None,v) ->evaluate(b,v)=(None,u) ->
reached root start tail u /\guest_arenas u.
Proof.
intros Match Code Arenas Site Marks First Second.
split.
- eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)].
- apply(completed_pair_arenas tag s u Code Arenas Marks).
rewrite <-(pair_tag_sound a b tag Match);rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,First;exact Second.
Qed.

Lemma reached_paired_prefix {F} root (start s:state 64 F) a b tail tag :
pair_tag a b=Some tag ->reached root start (Seq a (Seq b tail)) s ->
reached root start (release_call (strlit "scratch_release") (scratch_operand tag)) s.
Proof.
intros Match Site.
pose proof(pair_tag_sound a b tag Match) as Eq;unfold restore_pair in Eq;injection Eq as A _.
rewrite <-A;eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qz5d1.

Module Qz5d2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz1 Qz63 Qz314 Qz316 Qz323 Qz2e0.
Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz319 Qz2ef.

Lemma resuming_release_call {F} f key arg (s t:state 64 F) r:
release_entry f key ->code s=guest_table ->
evaluate(release_call f arg,s)=(r,t) ->heap_resumes r ->r=None.
Proof.
intros Decl Code Run Resumes.
unfold release_call in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(OPT_MMAP _ _) as [values|] eqn:Args;[|injection Run as <- _;contradiction].
destruct(lookup_code _ _ _) as [[body [ls sh]]|] eqn:L;[|injection Run as <- _;contradiction].
destruct(clock s=?0) eqn:Clock;[injection Run as <- _;contradiction|].
rewrite fix_clock_evaluate in Run.
rewrite Code in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl L) as (mark & _ & W & ->).
destruct(evaluate(release_stmt key,_)) as [[result|] u] eqn:Body.
- rewrite(evaluate_eqn(release_stmt key)) in Body;cbn [release_stmt evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
rewrite(evaluate_eqn(Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body.
change(FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "m")=Some(ValWord mark)) in W;rewrite W in Body.
destruct(is_valid_value _ _ _ _).
+ rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;destruct(_<=?_) in Body;
injection Body as <- _;cbn [shape_of] in Run;repeat (destruct(negb _) in Run);injection Run as <- _;try contradiction;reflexivity.
+ injection Body as <- _;injection Run as <- _;contradiction.
- injection Run as <- _;contradiction.
Qed.
End Qz5d2.

Module Qz5d3.
Import Base.
Import panLang.
Import panSem panProps.
Import Qz5 Qz319 Qz314 Qz32c Qz5d2.
Local Opaque evaluate.

Lemma restore_pair_resumes {F} tag (s t:state 64 F) r:
code s=guest_table -> evaluate(restore_pair tag,s)=(r,t) ->heap_resumes r ->r=None.
Proof.
intros Code Run Resume.
unfold restore_pair in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(release_call _ _,s)) as [[first|] u] eqn:A.
- injection Run as <- <-;discriminate(resuming_release_call _ _ _ _ _ _ scratch_release_decl Code A Resume).
- exact(resuming_release_call _ _ _ _ _ _ frame_release_decl
(eq_trans(evaluate_code_invariant _ _ _ _ A) Code) Run Resume).
Qed.
End Qz5d3.

Module Qz5d4.
Import Base.
Import words alignment.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz81 Qz1 Qz319 Qz456 Qz458 Qz63 Qz2e0 Qz316 Qz32c Qz32d Qz5d1 Qz5d3 Qz5d0.
Open Scope N_scope.
Local Opaque evaluate.




Lemma paired_end_post {F} (s:state 64 F) a b tag lower:
pair_tag a b=Some tag ->code s=guest_table ->
(forall scratch frame, eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->
global_post arena_globals lower (Seq a b) s.
Proof.
intros Tag Code Words r t Run Resume _ Range.
rewrite (pair_tag_sound _ _ _ Tag) in Run.
pose proof(restore_pair_resumes _ _ _ _ Code Run Resume) as ->.
exact(completed_pair_arenas _ _ _ Code Range Words Run).
Qed.
End Qz5d4.

Module Qz5d5.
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


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31d.
Import Qz456 Qz31e Qz31c Qz457 Qz63 Qz197 Qz2ef Qz2df.
Import Qz458 Qz332 Qz459.
Import Qz318.
Local Opaque guest_table guestAst evaluate.
Import alignment.
Import Qz45b Qz32d Qz32f Qz32c Qz5d1 Qz5d4 Qz314 Qz316 Qz5d3 Qz5d0 Qz2e0.

Definition unpaired_releases_from {F} root (start:state 64 F) lower:=forall p s f args b ls sh,
complete_pairs p=true ->
reached root start p s ->calls_here p f args ->Qz81.entry_call s f args b ls sh ->
lower<=clock s ->guest_arenas s ->release_mark_ok f(set_locals ls(dec_clock s)).

Definition saved_pair_words {F} root (start:state 64 F) lower:=forall tag s scratch frame,
reached root start (release_call (strlit "scratch_release") (scratch_operand tag)) s ->
lower<=clock s ->
eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame.

Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:unpaired_releases_from root start lower.
Lemma paired_writer_post p s q u:complete_pairs p=true ->reached root start p s ->enters_arena_writer p s q u ->
global_post arena_globals lower q u.
Proof.
intros Complete Site (f & args & ls & sh & In & Here & Enter & ->) r t E Ok Low Arena.
pose proof(path_code _ _ Code _ _ Site) as C;destruct Enter as (vs & A & L & Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f) in X;[|exact In];unfold all_writer_exits in X;rewrite D in X.
pose proof(writer_exit_sound _ false X _ _ _ E) as Exit.
pose proof(evaluate_clock _ _ _ _ E) as TimeAfter;change(clock t<=clock s-1) in TimeAfter.
refine(primitive_resume_arenas f vs body ls sh (dec_clock s)t r In Lookup C (eq_trans(path_base_address _ _ _ _ Site) Base) Arena
(Release p s f args body ls sh Complete Site Here (ex_intro _ vs(conj A(conj L Time))) ltac:(lia) Arena) E _).
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.

Hypothesis PairWords:saved_pair_words root start lower.

Theorem paired_arena_post x:
reached root start (fst x)(snd x) ->directly_safe(fst x) ->complete_pairs(fst x)=true ->
global_post arena_globals lower(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal Complete;pose proof(path_code _ _ Code _ _ Site) as C.
destruct(classical_dec(pair_prefix p)) as [Pair|Unpaired].
- destruct Pair as [a b tag Match|a b tail tag Match].
+ intros r t Run Ok Low Range.
assert(Time:lower<=clock s) by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(At:reached root start (release_call(strlit "scratch_release")(scratch_operand tag))s).
{ pose proof(pair_tag_sound _ _ _ Match) as Eq;unfold restore_pair in Eq;injection Eq as A _.
rewrite <-A;eapply reached_child;[exact Site|apply seq_left_run]. }
exact(paired_end_post s a b tag lower Match C (fun scratch frame=>PairWords tag s scratch frame At Time) r t Run Ok Low Range).
+ intros r t Run Ok Low Range.
assert(Time:lower<=clock s) by(pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(reached_paired_prefix _ _ _ _ _ _ _ Match Site) as At.
rewrite sequence_assoc_eval in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
pose proof(pair_tag_sound a b tag Match) as Forms.
destruct(evaluate(Seq a b,s)) as [[err|] u] eqn:Both.
* injection Run as <- <-;rewrite Forms in Both;discriminate(restore_pair_resumes _ _ _ _ C Both Ok).
* rewrite evaluate_eqn in Both;cbn [evaluate_body] in Both;rewrite fix_clock_evaluate in Both.
destruct(evaluate(a,s)) as [[err|] v] eqn:A;[discriminate|].
destruct(paired_prefix_arenas _ _ _ _ _ _ _ _ _ Match C Range Site (fun scratch frame=>PairWords tag s scratch frame At Time) A Both) as [R Arenas].
assert(Decreases:eval_lt(tail,u)(Seq a(Seq b tail),s)).
{ pose proof(child_decreases _ _ _ _ (seq_right_run a (Seq b tail) s v A)).
pose proof(child_decreases _ _ _ _ (seq_right_run b tail v u Both)).
unfold eval_lt in *;cbn [fst snd] in *;lia. }
assert(Safe:directly_safe tail).
{ intros k In;specialize(Normal k In);cbn [keeps_key] in Normal;apply Bool.andb_true_iff in Normal as [_ N];apply Bool.andb_true_iff in N;tauto. }
cbn [complete_pairs] in Complete;rewrite Match in Complete.
exact(IH(tail,u) Decreases R Safe Complete r t Run Ok Low Arenas).
- apply(global_step_post arena_fields arena_globals same_arena_globals lower p s C Normal).
intros q u Edge;destruct(arena_child_class p s q u Edge C Normal) as [Safe|W].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe
(complete_children _ _ _ _ C Complete Unpaired Edge)).
+ exact(paired_writer_post _ _ _ _ Complete Site W).
Qed.
End Post.
End Qz5d5.

Module Qz5d6.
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


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31d.
Import Qz456 Qz31e Qz31c Qz457 Qz63 Qz197 Qz2ef Qz2df.
Import Qz458 Qz332 Qz459.
Import Qz318.
Local Opaque guest_table guestAst evaluate.
Import alignment.
Import Qz45b Qz32d Qz32f Qz32c Qz5d1 Qz5d4 Qz314 Qz316 Qz5d3 Qz5d0 Qz2e0.

Import Qz5d5.

Section Child.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:unpaired_releases_from root start lower.
Hypothesis Saved:saved_pair_words root start lower.

Lemma ordinary_arena_child_post p s q u:
reached root start p s ->directly_safe p ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->global_post arena_globals lower q u.
Proof.
intros Site Safe Complete Ordinary Edge.
pose proof(path_code _ _ Code _ _ Site) as C.
destruct(arena_child_class p s q u Edge C Safe) as [Child|Writer].
- exact(paired_arena_post root start lower Code Base Standalone Saved (q,u)
(reached_child _ _ _ _ _ _ Site Edge) Child (complete_children _ _ _ _ C Complete Ordinary Edge)).
- exact(paired_writer_post root start lower Code Base Standalone _ _ _ _ Complete Site Writer).
Qed.

Lemma ordinary_arena_child_range p s q u:
reached root start p s ->directly_safe p ->complete_pairs p=true ->~pair_prefix p ->
(lower<=clock s ->guest_arenas s) ->child_run p s q u ->
lower<=clock u ->guest_arenas u.
Proof.
intros Site Pure Checked Ordinary Range Edge Low.
specialize(Range(N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(ordinary_arena_child_post _ _ _ _ Site Pure Checked Ordinary (seq_left_run _ _ _) _ _ H I Low Range).
- exact(ordinary_arena_child_post _ _ _ _ Site Pure Checked Ordinary (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(ordinary_arena_child_post _ _ _ _ Site Pure Checked Ordinary (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(ordinary_arena_child_post _ _ _ _ Site Pure Checked Ordinary (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
End Child.
End Qz5d6.

Module Qz5d7.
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


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31d.
Import Qz456 Qz31e Qz31c Qz457 Qz63 Qz197 Qz2ef Qz2df.
Import Qz458 Qz332 Qz459.
Import Qz318.
Local Opaque guest_table guestAst evaluate.
Import alignment.
Import Qz45b Qz32d Qz32f Qz32c Qz5d1 Qz5d4 Qz314 Qz316 Qz5d3 Qz5d0 Qz2e0.

Import Qz5d5.

Import Qz5d6 Qz330.

Section PairedObserver.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Variable observer:prog 64->bool.
Hypothesis Closed:forallb(excluded_entry observer arena_family)(functions guestAst)=true.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:unpaired_releases_from root start lower.
Hypothesis Saved:saved_pair_words root start lower.
Hypothesis FrameCall:forall tag,observer(frame_restore tag)=false.
Hypothesis FrameSeq:forall tag tail,observer(Seq(frame_restore tag)tail)=false.
Let Good (s:state 64 F):=lower<=clock s ->guest_arenas s.
Let Outside p:=excludes_site observer arena_family p=true.
Inductive arena_path_state:prog 64->state 64 F->Prop:=
|arena_ordinary p s:directly_safe p ->complete_pairs p=true ->Good s ->arena_path_state p s
|arena_excluded p s:Outside p ->arena_path_state p s
|arena_scratch tag s:Good s ->arena_path_state(scratch_restore tag)s
|arena_frame tag s:arena_path_state(frame_restore tag)s
|arena_between tag tail before s:
reached root start(scratch_restore tag)before ->
evaluate(scratch_restore tag,before)=(None,s) ->
Good before ->directly_safe tail ->complete_pairs tail=true ->
arena_path_state(Seq(frame_restore tag)tail)s.

Lemma arena_release_body_outside tag (s u:state 64 F) q:
code s=guest_table ->
(child_run(scratch_restore tag)s q u \/ child_run(frame_restore tag)s q u) ->
Outside q.
Proof.
intros C [A|B].
- destruct(release_child_is_body _ _ _ _ _ A) as (ls & sh & Enter).
exact(excluded_body observer arena_family Closed _ _ _ _ _ _ C Enter eq_refl).
- destruct(release_child_is_body _ _ _ _ _ B) as (ls & sh & Enter).
exact(excluded_body observer arena_family Closed _ _ _ _ _ _ C Enter eq_refl).
Qed.

Lemma arena_path_step p s q u:
reached root start p s ->arena_path_state p s ->child_run p s q u ->arena_path_state q u.
Proof.
intros At Track Step;pose proof(path_code _ _ Code _ _ At) as C.
destruct Track as [p s Safe Complete Range|p s X|tag s Range|tag s|tag tail before s Scratch First Range Safe Complete].
- destruct(classical_dec(pair_prefix p)) as [Pair|Ordinary].
+ destruct(paired_prefix_forms _ Pair) as (tag & [->|(tail & ->)]).
* destruct(seq_child_cases _ _ _ _ _ Step) as [[-> ->]|[-> _]].
-- exact(arena_scratch tag s Range).
-- apply arena_frame.
* destruct(seq_child_cases _ _ _ _ _ Step) as [[-> ->]|[-> First]].
-- exact(arena_scratch tag s Range).
-- apply(arena_between tag tail s u).
++ eapply reached_child;[exact At|apply seq_left_run].
++ exact First.
++ exact Range.
++ intros k In;specialize(Safe k In);cbn [keeps_key] in Safe;apply Bool.andb_true_iff in Safe as [_ R];apply Bool.andb_true_iff in R;tauto.
++ cbn [complete_pairs] in Complete;rewrite pair_tag_canonical in Complete;exact Complete.
+ destruct(arena_child_class p s q u Step C Safe) as [Child|Writer].
* refine(arena_ordinary q u Child (complete_children _ _ _ _ C Complete Ordinary Step) _).
exact(ordinary_arena_child_range root start lower Code Base Standalone Saved p s q u At Safe Complete Ordinary Range Step).
* destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
apply arena_excluded;exact(excluded_body observer arena_family Closed _ _ _ _ _ _ C Enter (arena_writer_allowed f W)).
- apply arena_excluded;exact(exclusion_step observer arena_family Closed _ _ _ _ C Step X).
- apply arena_excluded;apply(arena_release_body_outside tag s u q C);auto.
- apply arena_excluded;apply(arena_release_body_outside tag s u q C);auto.
- destruct(seq_child_cases _ _ _ _ _ Step) as [[-> ->]|[-> Second]].
+ apply arena_frame.
+ apply(arena_ordinary tail u Safe Complete).
intros Low.
assert(Le:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ First);pose proof(evaluate_clock _ _ _ _ Second);lia. }
apply(completed_pair_arenas tag before u (path_code _ _ Code _ _ Scratch) (Range Le)).
* intros a b A B;exact(Saved tag before a b Scratch Le A B).
* unfold restore_pair;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;unfold scratch_restore in First;rewrite First;exact Second.
Qed.

Theorem paired_observer_range:
directly_safe root ->complete_pairs root=true ->guest_arenas start ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->guest_arenas s.
Proof.
intros Safe Complete Init p s Path Mark Low.
assert(Track:arena_path_state p s).
{ clear Mark Low;induction Path;[exact(arena_ordinary root start Safe Complete (fun _=>Init))|eapply arena_path_step;eassumption]. }
destruct Track as [p s _ _ V|p s X|tag s V|tag s|tag tail before s _ _ _ _ _];try exact(V Low).
- pose proof(excluded_reach observer arena_family Closed p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
- rewrite FrameCall in Mark;discriminate.
- rewrite FrameSeq in Mark;discriminate.
Qed.
End PairedObserver.
End Qz5d7.

Module Qz5d8.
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
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(excluded_entry observer arena_family)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower<=clock s ->guest_arenas s).
Let Closed p:=excludes_site observer arena_family p=true.


End Observed.
Definition frame_observer(p:prog 64):=match p with While (Cmp _ (Var Local k) _) _=>bool_decide(k=strlit "go")|_=>false end.
Example frame_loop_observed:frame_observer frame_loop=true. Proof. reflexivity. Qed.
Example frame_observer_writers:forallb(excluded_entry frame_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example init_excludes_frame:forallb(excluded_entry frame_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst guest_table evaluate.
End Qz5d8.

Module Qz5d9.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz3f5.
Lemma memcpy_unsigned_limit {F} (s t:state 64 F) dst len ret:mapped s ->
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n len<=heapEnd+31.
Proof.
intros M D Nn E;assert(B:copy_frontier dst<dimword 64).
{ unfold copy_frontier;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]. }
pose proof(completed_memcpy_length s t dst len ret M D Nn B E);unfold copy_frontier in *;lia.
Qed.
End Qz5d9.

Module Qz5da.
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
Import Parameters.
Import Qz67 Qz8f Qz1c6 Qz156 Qz5d9 Qze3 Qz5 Qz4d Qz1 Qz51 Qzfd Qz35d Qz18 Qz48 Qz7 Qz3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma normal_copy_length {F} (s t:state 64 F) dst src size len:mapped s ->
eval s size=Some(ValWord len) -> evaluate(copy_call dst src size,s)=(None,t) -> w2n len<=heapEnd+31.
Proof.
intros M Len E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[dst;src;size]=Some vs) in Args.
cbn [OPT_MMAP] in Args;destruct(eval s dst) as [av|];[|discriminate Args];
destruct(eval s src) as [sv|];[|discriminate Args];rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as [_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One) by(inversion Shape;subst;cbn in *;auto).
destruct av as [[dw]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
apply(memcpy_unsigned_limit entry z dw len val M);[| |exact Call];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma concat_lengths {F} (s t:state 64 F) a b ret:mapped s ->
has_word s(strlit "al")a ->has_word s(strlit "bl")b ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return ret),t) ->
w2n a<=heapEnd+31 /\ w2n b<=heapEnd+31.
Proof.
intros M A B E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & _ & _ & Alloc & Copies & ->).
lazymatch type of Copies with evaluate(_,?st)=_=>set(entry:=st) in * end.

destruct(returning_sequence (copy_call(named "out")(named "a")(named "al")) _ entry last ret eq_refl Copies) as (u & First & Tail).
destruct(returning_sequence (copy_call(add_locals "out" "al")(named "b")(named "bl")) _ u last ret eq_refl Tail) as (v & Second & _).
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Alloc M).
assert(L:locals u=locals entry) by exact(discard_call_locals _ _ _ _ First).
split.
- refine(normal_copy_length _ _ _ _ _ _ Me _ First);change(has_word entry(strlit "al")a).
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- refine(normal_copy_length _ _ _ _ _ _ (mapped_preserved _ _ _ _ First Me) _ Second);change(has_word u(strlit "bl")b).
unfold has_word;rewrite L;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B.
Qed.
End Qz5da.

Module Qz5db.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz361 Qz5da.
Theorem successful_delete_concat_frame {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(concat_finish,s)=(Some(panSem.Return v),t) -> arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Path) as (args & pc & ls & rt & buf & z & u & Args & L & Cat & Choose & End).
change(extra.OPT_MMAP (eval s) [named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s(named "seg")) as [ptr|];try discriminate Args;
destruct(eval s(named "sl")) as [leftlen|] eqn:A;try discriminate Args;
destruct(eval s(panLang.Load One _)) as [key|];try discriminate Args;
destruct(eval s child_len) as [length|] eqn:B;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One))) by (vm_compute;reflexivity).

unfold lookup_code in L;rewrite (proj1 M),D in L;destruct(_ && _)%bool eqn:Valid;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as [_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One /\ shape_of leftlen=One).
{ repeat match goal with H:list.LIST_REL _ (_::_) _ |- _ =>inversion H;clear H;subst end;cbn in *;auto. }
destruct Sh as [Sh Sa];destruct length as [[bl]| |];try discriminate Sh;destruct leftlen as [[al]| |];try discriminate Sa.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st) in Cat end.
assert(Lens:has_word entry(strlit "al")al /\ has_word entry(strlit "bl")bl)
by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as [Al Bl];destruct(concat_lengths entry z _ _ buf M Al Bl Cat) as [BoundA Bound].
apply(delete_concat_arm s t hp fp sp (w2n al)(w2n bl) v (proj1 M) P O);[rewrite n2w_w2n;exact A|rewrite n2w_w2n;exact B| |exact E].
change(w2n al<=33806089704+31) in BoundA;change(w2n bl<=33806089704+31) in Bound;
change(w2n al+w2n bl+32<18446744073709551616);lia.
Qed.

Theorem mapped_extension_frame {F} (s t:state 64 F) hp fp sp node child v :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "node")node ->has_word s(strlit "nc")child ->
(child<>n2w 0 ->memory s child=panSem.Word(n2w 3) -> w2n(node+n2w 48)%w<w2n fp) ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->arena_after s t hp fp sp.
Proof.
intros M P O Node Child Slot E;destruct(decide(child=n2w 0)) as[->|NZ].
- destruct(delete_empty_child _ _ _ Child E) as(_ & Mem & G);exists hp;split;[lia|split;[unfold arena_pointers;rewrite G;exact P|split;[exact O|intros a _;rewrite Mem;reflexivity]]].
- destruct(decide(memory s child=panSem.Word(n2w 3))) as[Tag|Other].
+ destruct(delete_ext_branch_child _ _ _ _ _ Node Child NZ Tag E) as(_ & G & _ & Keep).
exists hp;split;[lia|split;[unfold arena_pointers;rewrite G;exact P|split;[exact O|]]].
intros a Above;apply Keep;specialize(Slot NZ Tag);intros ->;lia.
+ unfold function_body in E;cbn [guestFn__delete_ext_finish body] in E.
assert(G:eval s(Cmp Equal (Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _) eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
rewrite(skip_guard _ _ _ s G) in E;destruct(returned_decl _ _ _ _ _ _ _ E) as (ck & u & Read & Body & ->).
change(eval s(panLang.Load One(increment(strlit "nc")(n2w 0)))=Some ck) in Read;cbn [eval] in Read;rewrite(increment_eval _ _ _ _ Child) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;[|discriminate Read];rewrite(proj1 WORD_ADD_0) in Read;injection Read as <-.
set(entry:=set_var(strlit "ck")(Val(memory s child))s) in Body.
assert(K:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child))) by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(memory s child) as[tag] eqn:Tag.
* assert(G3:eval entry(Cmp Equal(Var Local(strlit "ck"))(panLang.Const(n2w 3)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ K);destruct(bool_decide _) eqn:H;[apply bool_decide_spec in H;congruence|reflexivity]. }
rewrite(skip_guard _ _ _ entry G3) in Body;apply after_mpt_guard in Body;[|exact(proj1 M)].
exact(successful_delete_concat_frame entry u hp fp sp v M P O Body).
Qed.
End Qz5db.

Module Qz5dc.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz361 Qz5da.
Theorem successful_collapse_concat_frame {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(collapse_concat,s)=(Some(panSem.Return v),t) -> arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Path) as (args & pc & ls & rt & buf & z & u & Args & L & Cat & Choose & End).
change(extra.OPT_MMAP (eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));collapse_child_len]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s(named "nib")) as [ptr|];try discriminate Args;
destruct(eval s(panLang.Load One _)) as [key|];try discriminate Args;
destruct(eval s collapse_child_len) as [length|] eqn:B;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One))) by (vm_compute;reflexivity).

unfold lookup_code in L;rewrite (proj1 M),D in L;destruct(_ && _)%bool eqn:Valid;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as [_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One).
{ repeat match goal with H:list.LIST_REL _ (_::_) _ |- _ =>inversion H;clear H;subst end;cbn in *;auto. }
destruct length as [[bl]| |];try discriminate Sh.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st) in Cat end.
assert(Lens:has_word entry(strlit "al")(n2w 1) /\ has_word entry(strlit "bl")bl)
by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as [Al Bl];destruct(concat_lengths entry z _ _ buf M Al Bl Cat) as [_ Bound].
apply(collapse_concat_frame s t hp fp sp (w2n bl) v (proj1 M) P O);[rewrite n2w_w2n;exact B| |exact E].
change(w2n bl<=33806089704+31) in Bound;change(1+w2n bl+32<18446744073709551616);lia.
Qed.
End Qz5dc.

Module Qz5dd.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz7c Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz362 Qz5dc Qz361 Qz366.
Theorem mapped_alloc_frame {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(collapse_alloc,s)=(Some(panSem.Return v),t) ->arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M) as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & nib & z & u & [= <-] & L & Alloc & Body & ->).
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp nib C P O L Alloc)
as (-> & Room & P1 & O1 & Mem).
change(w2n hp+8<=w2n(heap_next hp(n2w 8))) in Room.
set(h:=heap_next hp(n2w 8)) in *.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(Nib:has_word entry(strlit "nib")hp) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(after_byte_store _ _ _ _ _ _ Body) as (mid & Byte & Choose).
destruct(byte_write_range (named "nib") (named "idx") entry mid hp (w2n hp) 8 Nib ltac:(lia) Byte) as (Loc & G & Around).
assert(Cm:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Byte)(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
assert(Pm:arena_pointers mid h fp sp) by (unfold arena_pointers;rewrite G;exact P1).
assert(Lift:arena_after mid u h fp sp ->arena_after s (leave_local s u (strlit "nib")) hp fp sp).
{ intros (next & Rise & P2 & O2 & High);exists next;split;[lia|split;[exact P2|split;[exact O2|]]].
intros a Above;change(memory u a=memory s a);rewrite High by exact Above;rewrite Around;
[change(memory z a=memory s a);rewrite Mem;reflexivity|right;destruct O1 as (_ & H1 & Fp & _);lia]. }
apply Lift.
lazymatch type of Choose with evaluate(Seq (If ?g ?p _) ?q,_) =_ =>
assert(Out:evaluate(p,mid)=(Some(panSem.Return v),u) \/
(eval mid g=Some(ValWord(n2w 0)) /\ evaluate(q,mid)=(Some(panSem.Return v),u))) end.
{ rewrite evaluate_eqn in Choose;cbn [evaluate_body] in Choose;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choose;cbn [evaluate_body] in Choose.
destruct(eval mid _) as [[[w]| | ]|] eqn:Guard;try discriminate Choose.
destruct(negb _) eqn:T.
- destruct(evaluate(panLang.Call None _ _,mid)) as [[r|] z0] eqn:Run;[injection Choose as -> ->;left;reflexivity|].
exfalso;exact(tail_never_normal _ _ _ _ Run).
- apply Bool.negb_false_iff in T;apply bool_decide_spec in T;subst w;rewrite evaluate_eqn in Choose;auto. }
destruct Out as [Ext|(Guard & Cat)].
- destruct(tail_constructor_frame true _ mid u h fp sp v Cm Pm O1 Ext) as (next & _ & Rest);exists next;exact Rest.
- apply(successful_collapse_concat_frame mid u h fp sp v);[exact(mapped_preserved _ _ _ _ Byte (mapped_preserved _ _ _ _ Alloc M))|exact Pm|exact O1|exact Cat].
Qed.
Lemma mapped_one_child {F} (s t:state 64 F) hp fp sp v :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(collapse_one,s)=(Some(panSem.Return v),t) ->arena_after s t hp fp sp.
Proof.
intros M P O E;destruct(returned_decl _ _ _ _ _ _ _ E) as (val & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (ck & y & _ & Run & ->).
apply after_mpt_guard in Run;[|exact(proj1 M)].
exact(mapped_alloc_frame (set_var(strlit "ck")ck(set_var(strlit "child")val s)) y hp fp sp v M P O Run).
Qed.
Theorem mapped_cases_frame {F} (s t:state 64 F) hp fp sp v :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(collapse_cases,s)=(Some(panSem.Return v),t) ->arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M) as C.
let body:=eval hnf in collapse_cases in change(evaluate(body,s)=(Some(panSem.Return v),t)) in E.
lazymatch type of E with evaluate(Seq(If _ ?p _) _,_)=_=>destruct(optional_exit _ p _ s t v eq_refl E) as [Leaf|Rest] end.
- apply after_mpt_guard in Leaf;[|exact C].
destruct(tail_constructor_frame false _ s t hp fp sp v C P O Leaf) as (next & _ & After);exists next;exact After.
- lazymatch type of Rest with evaluate(Seq(If _ ?p _) _,_)=_=>destruct(optional_exit _ p _ s t v eq_refl Rest) as [OneChild|Many] end.
+ exact(mapped_one_child s t hp fp sp v M P O OneChild).
+ apply return_local_state in Many;subst t;exists hp;split;[lia|split;[exact P|split;[exact O|intros a H;reflexivity]]].
Qed.

Theorem mapped_branch_frame {F} (s t:state 64 F) hp fp sp v :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn__collapse_branch,s)=(Some(panSem.Return v),t) ->
arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M) as C.
destruct(returned_decl _ _ _ _ _ _ _ E) as (count & u & [= <-] & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (idx & z & [= <-] & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as (i & y & [= <-] & R3 & ->).
lazymatch type of R3 with evaluate(_,?st)=_=>set(entry:=st) in R3 end.
lazymatch type of R3 with evaluate(Seq _ ?q,_) =_=>change(evaluate(Seq collapse_scan q,entry)=(Some(panSem.Return v),y)) in R3 end.
destruct(seq_return_after _ _ _ _ _ (fun a b w R=>ordinary_while scan_guard scan_piece (@falls_through_sound F scan_piece eq_refl) a b _ R) R3) as (mid & Scan & Cases).
pose proof(read_only_sound no_reads (@no_reads_sound F) collapse_scan eq_refl entry mid _ C Scan) as Data.
assert(Mem:memory mid=memory s) by exact(f_equal fst Data).
assert(Gl:globals mid=globals s) by exact(f_equal snd Data).
destruct(returned_decl _ _ _ _ _ _ _ Cases) as (vl & last & _ & Decide & ->).
set(start:=set_var(strlit "vl")vl mid) in Decide.
assert(Pf:arena_pointers start hp fp sp) by (unfold arena_pointers,start;cbn [set_var set_locals globals];rewrite Gl;exact P).
destruct(mapped_cases_frame start last hp fp sp v (mapped_preserved _ _ _ _ Scan M) Pf O Decide) as (next & Rise & P2 & O2 & High).
exists next;split;[exact Rise|split;[exact P2|split;[exact O2|]]];intros a A.
change(memory last a=memory s a);rewrite High by exact A;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz5dd.

Module Qz5de.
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
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Definition extension_geometry (node child hp st pad:word64):Prop:=
w2n hp<=w2n heap_limit /\w2n node+56<=w2n hp /\w2n child+32<=w2n hp /\
(w2n child+32<=w2n node \/w2n node+56<=w2n child) /\
aligned 3 st /\aligned 3 pad /\
w2n st+200<=N.min(w2n node)(w2n child) /\w2n pad+136<=N.min(w2n node)(w2n child).
Theorem extension_geometry_input {F} (s:state 64 F) node child hp st pad:
extension_geometry node child hp st pad ->memory s node=panSem.Word(n2w 2) ->
memory s(node+n2w 48)%w=panSem.Word child ->memaddrs s(node+n2w 48)%w ->
ordinaryDomain(child+n2w 16)%w ->w2n(theWord(memory s(child+n2w 16)%w))<=heapEnd ->
extension_input s node hp st pad.
Proof.
intros (Lim & Node & Child & Sep & As & Ap & St & Pad) Kind Field InDom ChDom Size.
pose proof(w2n_lt hp) as Fp;pose proof(w2n_lt heap_limit) as Fl.
assert(Addr:forall (p:word64) i,w2n p+i<dimword 64 ->i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i).
{ intros p i Sum I;unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small i _ I);apply N.mod_small;exact Sum. }
assert(AddN:forall i,i<=48 ->w2n(node+n2w i)%w=w2n node+i) by(intros;apply Addr;lia).
assert(AddC:forall i,i<=24 ->w2n(child+n2w i)%w=w2n child+i) by(intros;apply Addr;lia).
set(frame:=saved_extension_cells(memory s)node child).
assert(InCell:forall a,cells frame a ->w2n a=w2n node+48 \/w2n a=w2n child \/w2n a=w2n child+16 \/w2n heap_limit<=w2n a).
{ intros a [[<-|[<-|[<-|[]]]]|High];[left;apply AddN;lia|auto|right;right;left;apply AddC;lia|auto]. }
exists child,(theWord(memory s child)),(theWord(memory s(child+n2w 16)%w)).
split;[exact Kind|split;[exact Node|split;[exact Field|split;[exact InDom|split;[apply identify_word|split;[apply identify_word|]]]]]].
split;[intros a [<-|[<-|[<-|[]]]];try rewrite AddN by lia;try rewrite AddC by lia;lia|].
split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]].
split;[intros a Live [Hi Lo];specialize(InCell a Live);lia|].
split;[intros a Live [Hi Lo];specialize(InCell a Live);lia|].
split;[intro H;split;[exact ChDom|split;[change heapEnd with 33806089704 in Size;change(dimword 64) with 18446744073709551616;lia|intro Bad;specialize(InCell _ Bad);rewrite AddC in InCell by lia;lia]]|].
split;intro Bad;specialize(InCell _ Bad);rewrite AddN in InCell by lia;lia.
Qed.
End Qz5de.

Module Qz5df.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz7b Qz40b Qz93 Qz336 Qz40e Qz410 Qz40f Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz3a6 Qz406.
Import Qz411 Qz43e Qz442 Qz440 Qz43f Qz43c.
Import Qz378 Qz42b Qz40c Qz443 Qz433 Qz43b Qz39a.
Definition published_packet {F} (s t:state 64 F) node:=exists buf bytes,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord buf) /\w2n buf+bytes<=w2n heap_limit /\
memory t(node+n2w 8)%w=panSem.Word buf /\memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Lemma finish_data_effect {F} (s t:state 64 F) fr node ret:
mapped s ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->finish_data s fr node ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\published_packet s t node.
Proof.
intros Map Fr Node Info Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval s _ _ _ Node);cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as [Leaf|[Ext|Branch]].
- destruct Leaf as (hp & payload & compact & clen & cf & value & vlen & vf & Hp & Fit & Tag & Pay & Comp & Cl & CF & VF & Ptr & Len & Pm & Lm & Sep & Before & CS & VS & PS & Sum).
destruct(finish_leaf_frame s t fr node hp payload compact clen cf value vlen vf ret Map Hp Fit Node Fr Tag Pay Comp Cl CF VF (Field 48 value Ptr Pm)(Field 56 vlen Len Lm) Sep Before CS VS PS Sum Run) as (Z & Cache & Count & Room & High).
split;[exact Z|exists hp,(header_width payload+w2n payload);exact(conj Hp(conj Room(conj Cache(conj Count High))))].
- destruct Ext as (hp & fp & sp & st & pad & compact & clen & cf & child & tag & len & P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside & As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16).
set(frame:=saved_extension_cells(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold extension_cells;cbn;auto. }
destruct(finish_extension_frame s t frame fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity) StG Pg Node Fr Kind Pay Comp Len First Before (Field 48 child Ptr Pm) Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run) as (Z & Cache & Count & Room & Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;assumption]]]]].
- destruct Branch as (hp & fp & sp & st & pad & child & tag & len & value & vlen & vf & P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 & Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash).
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
destruct(finish_branch_frame s t frame fr node hp fp sp st pad child tag len value vlen vf ret Map P Ord StG Pg Node Fr Tag Initial Small (Field 160 value Ptr Pm)(Field 168 vlen Len Lm) First
ltac:(intros m H a Src;apply H;right;left;exact Src) (saved_branch_outside _ _ _ _ _ _ _ Below) ltac:(intros a _;reflexivity) Size C8 C16 Table
(saved_branch_reads _ _ _ _ _ _ _ Reads) As Ap Rs Rp St Pad Hash Run) as (Z & Cache & Count & Room & Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;right;assumption]]]]].
Qed.
Theorem finish_call_packet {F} (s t:state 64 F) fr node:mapped s ->has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->
finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->published_packet s t node.
Proof.
intros M Top Nd Data Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
rewrite(proj1 M) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ finish_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exact(proj2(finish_data_effect entry z fr node ret M eq_refl eq_refl Data Run)).
Qed.
End Qz5df.

Module Qz5e0.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz7b Qz40b Qz93 Qz336 Qz40e Qz410 Qz40f Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz3a6 Qz406.
Import Qz411 Qz43e Qz442 Qz440 Qz43f Qz43c.
Import Qz378 Qz42b Qz40c Qz443 Qz433 Qz43b Qz39a.
Import Qz426.
Definition observe_both (left right:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells left a \/cells right a;holds:=fun m=>holds left m /\holds right m|}.
intros before after Same (L & R);split;[eapply(holds_local left before after);[intros;apply Same;left;assumption|exact L]|eapply(holds_local right before after);[intros;apply Same;right;assumption|exact R]].
Defined.
Lemma combined_disjoint p q w:disjoint_cells(cells p)w ->disjoint_cells(cells q)w ->disjoint_cells(cells(observe_both p q))w.
Proof. intros P Q a [L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma combined_outside p q buf:outside_packet p buf ->outside_packet q buf ->outside_packet(observe_both p q)buf.
Proof. intros P Q a [L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma combined_excludes p q a:~cells p a ->~cells q a ->~cells(observe_both p q)a.
Proof. intros P Q [L|R];contradiction. Qed.
End Qz5e0.

Module Qz5e1.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.

Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz414 Qz7.
Import Qz41b Qz416 Qz378.
Import Qz2ef Qz41c Qz415 Qz39a.
Import Qz41d Qz41e.
Import Qz41f Qz420 Qz94.
Import Qz421 Qz3fe Qz3e9 Qz63.
Import Qz422 Qz3f8 Qz3f9.
Import Qz3aa Qz1.
Import Qz423 Qz1c Qz35d Qz3ab.
Import Qz424.
Import SourceSemantics.
Import Qz425.
Import Qz426 Qz428.
Import Qz11c Qz429.
Import Qz42a.

Import Qz42f Qz3a7.
Theorem leaf_packet_reservation {F} (s t:state 64 F) hp payload ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in exists entry fin:state 64 F,
evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
locals entry=(locals s |+ (strlit "hl",ValWord(n2w(header_width payload)))) |+ (strlit "buf",ValWord hp) /\
mapped entry /\w2n hp+bytes<=w2n heap_limit /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Hp Fit Pay PS E bytes.
destruct(header_measure_entry s t payload ret Map Pay E) as (h & last & Fill & Out & Loc & Mh & G & MemH & BEh).
assert(Keys:has_word h(strlit "hl")(n2w(header_width payload)) /\has_word h(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct Keys as (Hl & Payload).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Fill) as (args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & Last).
assert(Add:eval h fill_bytes=Some(ValWord(n2w bytes))).
{ unfold fill_bytes;cbn [eval extra.OPT_MMAP];rewrite Hl,Payload.
change(Some(@ValWord 64(n2w(header_width payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload) at 2;rewrite word_add_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Add in A;injection A as <-.
rewrite(proj1 Mh) in L.
pose proof(evaluate_invariants _ _ _ _ Alloc) as (_ & _ & BE & _).
pose proof(mapped_preserved _ _ _ _ Alloc Mh) as Mz.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (m & [= <-] & Key & ->).
destruct(heap_alloc_return (set_locals ls(dec_clock h)) z (n2w bytes) _ (proj1 Mh) Key Alloc) as (p & Gp & Room & Limit & -> & Mem & _).
change(FLOOKUP(globals h)(strlit "heap_ptr")=Some(ValWord p)) in Gp;rewrite G,Hp in Gp;injection Gp as <-.
specialize(Room Fit);assert(Small:bytes<dimword 64) by(unfold bytes;pose proof(header_width_bounds payload);lia).
rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exists entry,fin;split;[exact Run|split;[rewrite Out,Last;reflexivity|split;[unfold entry;cbn [set_var set_locals locals];rewrite Loc;reflexivity|split;[exact Mz|split;[lia|split;[exact(eq_trans Mem MemH)|exact(eq_trans BE BEh)]]]]]].
Qed.
End Qz5e1.

Module Qz5e2.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.

Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd Qz5e1.
Import Qz414 Qz7.
Import Qz41b Qz416 Qz378.
Import Qz2ef Qz41c Qz415 Qz39a.
Import Qz41d Qz41e.
Import Qz41f Qz420 Qz94.
Import Qz421 Qz3fe Qz3e9 Qz63.
Import Qz422 Qz3f8 Qz3f9.
Import Qz3aa Qz1.
Import Qz423 Qz1c Qz35d Qz3ab.
Import Qz424.
Import SourceSemantics.
Import Qz425.
Import Qz426 Qz428.
Import Qz11c Qz429.
Import Qz42a.
Import Qz435.
Import Qz436 Qz437 Qz438 Qz3a7.
Import Qz3fd.
Theorem protected_leaf_packet {F} (s t:state 64 F) frame node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->first_at s value vlen vf ->eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) ->
w2n payload=string_width clen cf+string_width vlen vf ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->
outside_packet frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t).
Proof.
intros M Hp Fit Own Node Kind Pay C Cl CF VF V L Sep Sum Size CS VS Out C8 C16 E.
destruct(leaf_packet_reservation s t hp payload ret M Hp Fit Pay Size E) as
(entry & fin & Body & MemOut & Loc & Me & Limit & Mem & BE).
assert(K:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\has_word entry(strlit "buf")hp /\
has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload /\has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as (N & KindE & B & H & PayE & Ce & ClE).
assert(D:memaddrs entry=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node _ Node N D);rewrite Mem;reflexivity).
assert(First:forall ptr len raw,first_at s ptr len raw ->first_at entry ptr len raw) by(intros;apply(first_at_frame s entry _ _ _ D BE);[rewrite Mem;reflexivity|assumption]).
assert(Room:w2n hp+header_width payload+string_width clen cf+128<dimword 64)
by(change(w2n heap_limit) with 2952790016 in Limit;change(dimword 64) with 18446744073709551616;lia).
destruct(leaf_buffer_effect entry fin node hp payload compact clen cf value vlen vf ret Me N KindE B H PayE Ce ClE (First _ _ _ CF)(First _ _ _ VF)
(eq_trans(Field 48)V)(eq_trans(Field 56)L) Sep CS VS Room Body) as (_ & _ & _ & Keep).
rewrite MemOut;apply(holds_local frame (memory s)(memory fin));[|exact Own].
intros a Live;rewrite Keep;[rewrite Mem;reflexivity|congruence|congruence|specialize(Out a Live);lia].
Qed.
End Qz5e2.

Module Qz5e3.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.

Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd Qz5e1.
Import Qz414 Qz7.
Import Qz41b Qz416 Qz378.
Import Qz2ef Qz41c Qz415 Qz39a.
Import Qz41d Qz41e.
Import Qz41f Qz420 Qz94.
Import Qz421 Qz3fe Qz3e9 Qz63.
Import Qz422 Qz3f8 Qz3f9.
Import Qz3aa Qz1.
Import Qz423 Qz1c Qz35d Qz3ab.
Import Qz424.
Import SourceSemantics.
Import Qz425.
Import Qz426 Qz428.
Import Qz11c Qz429.
Import Qz42a.
Import Qz435.
Import Qz436 Qz437 Qz438 Qz3a7.
Import Qz3fd.
Import Qz40d Qz40b Qz5e2 Qz398 Qz396 Qz39a.
Theorem leaf_finish_frame_rule {F} (s t:state 64 F) frame fr node hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->has_word s(strlit "node")node ->has_word s(strlit "fr")fr ->
finish_leaf_data s fr node ->holds frame(memory s) ->outside_packet frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Map Hp Node Fr (base & payload & compact & clen & cf & value & vlen & vf & Hb & Fit & Tag & Payload & Compact & Length & CF & VF & Ptr & Size & Pd & Ld & Sep & Before & CS & VS & PS & Sum) Own Outside C8 C16 Run.
rewrite Hp in Hb;injection Hb as <-.
assert(Fields:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval s _ _ _ Node);cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 1)) by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A) as (pay & v & Rp & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (buf & w & Rc & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as (len & last & Rl & E & ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 40 payload pay);[|exact Payload|exact Rp] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 24 compact buf);[|exact Compact|exact Rc] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 32 clen len);[|exact Length|exact Rl] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
change(evaluate(Seq(when_tag 2 extension_sizes)(Seq(when_tag 3 branch_sizes)prepend_header),entry)=(Some(panSem.Return ret),last)) in E.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 2 extension_sizes) eq_refl a b (Some(panSem.Return v)) R) E) as (mid & Ext & Later).
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\has_word entry(strlit "payload")payload /\
has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as (Ne & K & Pa & Co & Cl).
pose proof(skip_leaf_measure _ _ _ _ (or_introl eq_refl) K Ext) as ->.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 3 branch_sizes) eq_refl a b (Some(panSem.Return v)) R) Later) as (mid & Branch & Header).
pose proof(skip_leaf_measure _ _ _ _ (or_intror eq_refl) K Branch) as ->.
assert(Fi:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node i Node Ne);reflexivity).
exact(protected_leaf_packet entry last frame node hp payload compact clen cf value vlen vf ret Map Hp Fit Own Ne K Pa Co Cl CF VF
(eq_trans(Fi 48)(Fields 48 value Ptr Pd))(eq_trans(Fi 56)(Fields 56 vlen Size Ld)) Sep Sum PS CS VS Outside C8 C16 Header).
Qed.
End Qz5e3.

Module Qz5e4.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz7b Qz40b Qz93 Qz336 Qz40e Qz410 Qz40f Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz3a6 Qz406.
Import Qz411 Qz43e Qz442 Qz440 Qz43f Qz43c.
Import Qz378 Qz42b Qz40c Qz443 Qz433 Qz43b Qz39a.
Import Qz425 Qz5e0 Qz5e3 Qz41c Qz414 Qz421 Qz422 Qz426.
Definition finish_child_slot (m:word_heap) node child:=
(m node=panSem.Word(n2w 2) /\m(node+n2w 48)%w=panSem.Word child) \/
(m node=panSem.Word(n2w 3) /\exists i,i<16 /\m(slot_address node i)=panSem.Word child).
Definition caller_finish_permission {F} (s:state 64 F) node frame:=
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->outside_packet frame hp) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(memory s node<>panSem.Word(n2w 1) ->forall st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136)) /\
(forall child,finish_child_slot(memory s)node child ->needs_digest child(child_tag s child)(child_length s child) ->~cells frame(child+n2w 24)%w).
Theorem node_finish_frame_rule {F} (s t:state 64 F) node fr outer ret:
mapped s ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->finish_data s fr node ->
caller_finish_permission s node outer ->holds outer(memory s) ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds outer(memory t).
Proof.
intros Map Fr Node Info (Outside & O8 & O16 & Scratch & ChildSlot) Own Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval s _ _ _ Node);cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as [Leaf|[Ext|Branch]].
- pose proof Leaf as D;destruct D as (hp & payload & compact & clen & cf & value & vlen & vf & Hp & Rest).
exact(leaf_finish_frame_rule s t outer fr node hp ret Map Hp Node Fr Leaf Own (Outside _ Hp) O8 O16 Run).
- destruct Ext as (hp & fp & sp & st & pad & compact & clen & cf & child & tag & len & P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside0 & As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16).
set(frame:=saved_extension_cells(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold extension_cells;cbn;auto. }
assert(BaseOwn:holds frame(memory s)) by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Kind;discriminate) st pad StG Pg) as (OS & OP).
assert(ChildSafe:needs_digest child tag len ->~cells outer(child+n2w 24)%w).
{ intros Need;apply(ChildSlot child (or_introl(conj Kind Ptr)));unfold child_tag,child_length;rewrite Tag,Length;exact Need. }
destruct(finish_extension_frame s t (observe_both frame outer) fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord
(conj BaseOwn Own) StG Pg Node Fr Kind Pay Comp Len First Before (Field 48 child Ptr Pm)
ltac:(intros m [Base X];exact(Obs m Base)) (combined_outside _ _ _ Outside0 (Outside _ (proj1 P))) As Ap Rs Rp
(combined_disjoint _ _ _ St OS)(combined_disjoint _ _ _ Pad OP)
ltac:(intros Need;destruct(Digest Need) as (Dom & Safe & Sep);exact(conj Dom(conj Safe(combined_excludes _ _ _ Sep (ChildSafe Need)))))
Small Size (combined_excludes _ _ _ C8 O8)(combined_excludes _ _ _ C16 O16) Run) as (_ & _ & _ & _ & _ & Keep);exact Keep.
- destruct Branch as (hp & fp & sp & st & pad & child & tag & len & value & vlen & vf & P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 & Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash).
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
assert(BaseOwn:holds frame(memory s)) by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Tag;discriminate) st pad StG Pg) as (OS & OP).
assert(SafeChild:forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->~cells outer(child i+n2w 24)%w).
{ intros i I Need;destruct(Reads i I) as (PtrI & Fields);destruct Need as (N & T & Large).
destruct(Fields N) as (Tg & Ln);apply(ChildSlot _ (or_intror(conj Tag(ex_intro _ i(conj I PtrI))))).
unfold child_tag,child_length;rewrite Tg,(Ln T);exact(conj N(conj T Large)). }
destruct(finish_branch_frame s t (observe_both frame outer) fr node hp fp sp st pad child tag len value vlen vf ret
Map P Ord StG Pg Node Fr Tag Initial Small (Field 160 value Ptr Pm)(Field 168 vlen Len Lm) First
ltac:(intros m [H _] a Src;apply H;right;left;exact Src)
(combined_outside _ _ _ (saved_branch_outside _ _ _ _ _ _ _ Below) (Outside _ (proj1 P))) (conj BaseOwn Own)
Size (combined_excludes _ _ _ C8 O8)(combined_excludes _ _ _ C16 O16) Table
ltac:(intros m [H _];exact(saved_branch_reads _ _ _ _ _ _ _ Reads m H)) As Ap Rs Rp (combined_disjoint _ _ _ St OS)(combined_disjoint _ _ _ Pad OP)
ltac:(intros i I Need;destruct(Hash i I Need) as (Dom & Safe & Sep);exact(conj Dom(conj Safe(combined_excludes _ _ _ Sep (SafeChild i I Need)))))
Run) as (_ & _ & _ & _ & _ & Keep);exact Keep.
Qed.
End Qz5e4.

Module Qz5e5.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz7b Qz40b Qz93 Qz336 Qz40e Qz410 Qz40f Qz40c Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz3a6 Qz406.
Import Qz411 Qz43e Qz442 Qz440 Qz43f Qz43c.
Import Qz443.
Definition saved_compact {F} (s:state 64 F) (fr hp:word64)(extra:N):=
exists compact clen cf,memory s(fr+n2w 24)%w=panSem.Word compact /\memory s(fr+n2w 32)%w=panSem.Word clen /\
memory s(fr+n2w 40)%w=panSem.Word(n2w(string_width clen cf+extra)) /\first_at s compact clen cf /\
((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\w2n clen<=heapEnd+2.
Definition saved_leaf {F} (s:state 64 F) fr hp node:=exists value vlen vf,
memory s(node+n2w 48)%w=panSem.Word value /\memory s(node+n2w 56)%w=panSem.Word vlen /\first_at s value vlen vf /\saved_compact s fr hp (string_width vlen vf).
Definition ready_node {F} (s:state 64 F) fr node:=exists hp fp sp,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
((leaf_input s hp node /\saved_leaf s fr hp node) \/exists st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
((extension_input s node hp st pad /\saved_compact s fr hp 0) \/(branch_input s node hp st pad /\memory s(fr+n2w 40)%w=panSem.Word(n2w 0)))).
Lemma first_at_width_unique {F} (s:state 64 F) ptr len x y:first_at s ptr len x ->first_at s ptr len y ->x=y.
Proof. unfold first_at;destruct((n2w 0<+len)%w);unfold ValWord;congruence. Qed.
Theorem ready_finish_data {F} (s:state 64 F) fr node:ready_node s fr node ->finish_data s fr node.
Proof.
intros(hp & fp & sp & P & Ord & [((v & n & f & Kind & Bound & V & L & DV & DL & First & Below & VS) & (v' & n' & f' & V' & L' & First' & Saved))|(st & pad & Sg & Pg & [[Ext Compact]|[Branch Zero]])]).
- rewrite V in V';injection V' as <-;rewrite L in L';injection L' as <-.
pose proof(first_at_width_unique s v n f f' First First') as <-.
destruct Saved as (buf & clen & cf & Buf & Cl & Pay & CF & Low & CS).
set(count:=string_width clen cf+string_width n f).
assert(Small:count+9<dimword 64) by(unfold count;pose proof(width_room clen cf);pose proof(width_room n f);change heapEnd with 33806089704 in CS,VS;change(dimword 64) with 18446744073709551616;lia).
assert(C:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
left;exists hp,(n2w count),buf,clen,cf,v,n,f;split;[exact(proj1 P)|split;[exact(proj1(proj2 Ord))|split;[exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|]]]]]].
split;[exact CF|split;[exact First|split;[exact V|split;[exact L|split;[exact DV|split;[exact DL|split]]]]]].
+ intros a [[<-|[<-|[]]]|[[B ->]|[B ->]]];try(apply Low;exact B);try(apply Below;exact B);rewrite frame_slot_offset;pose proof(w2n_lt hp);lia.
+ rewrite C;change heapEnd with 33806089704 in CS,VS;change(dimword 64) with 18446744073709551616 in *;repeat split;lia.
- destruct Ext as (child & tag & len & K & Bound & Ptr & Pd & Tag & Len & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16).
destruct Compact as (buf & clen & cf & Buf & Cl & Pay & CF & Low & CS);rewrite N.add_0_r in Pay.
right;left;exists hp,fp,sp,st,pad,buf,clen,cf,child,tag,len.
split;[exact P|split;[exact Ord|split;[exact Sg|split;[exact Pg|split;[exact K|split;[exact Pay|]]]]]].
split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact Low|split;[exact Ptr|split;[exact Pd|split;[exact Tag|split;[exact Len|split]]]]]]]].
+ intros a [Meta|High];[left;apply Below;exact Meta|right;exact High].
+ split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(width_room clen cf);pose proof(ref_width_ceiling child tag len);change heapEnd with 33806089704 in CS;change(dimword 64) with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
- right;right;exact(branch_cells_give_finish s fr node hp fp sp st pad P Ord Sg Pg Zero Branch).
Qed.
End Qz5e5.

Module Qz5e6.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz7b Qz40b Qz93 Qz336 Qz40e Qz410 Qz40f Qz40c Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz3a6 Qz406.
Import Qz411 Qz43e Qz442 Qz440 Qz43f Qz43c.
Import Qz443.
Import Qz5e5 Qz378 Qz426.
Definition compact_observations (fr buf clen a:word64):=
In a[(fr+n2w 24)%w;(fr+n2w 32)%w;(fr+n2w 40)%w] \/((n2w 0<+clen)%w=true /\a=byte_align buf).
Definition compact_snapshot (m:word_heap)(fr buf clen:word64):heap_assertion.
Proof.
refine {|cells:=compact_observations fr buf clen;holds:=fun m'=>forall a,compact_observations fr buf clen a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition compact_bytes (m:word_heap)(fr:word64):=theWord(m(fr+n2w 24)%w).
Definition compact_length (m:word_heap)(fr:word64):=theWord(m(fr+n2w 32)%w).
Definition frame_snapshot (m:word_heap)(fr:word64):=compact_snapshot m fr(compact_bytes m fr)(compact_length m fr).
Theorem saved_compact_frame {F} (s t:state 64 F) fr hp next extra:
saved_compact s fr hp extra ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
holds(frame_snapshot(memory s)fr)(memory t) ->saved_compact t fr next extra.
Proof.
intros(buf & n & f & Buf & Len & Pay & First & Low & Size) G D B Same.
unfold frame_snapshot,compact_bytes,compact_length in Same;rewrite Buf,Len in Same;cbn [theWord] in Same.
assert(Field:forall i,In i[24;32;40] ->memory t(fr+n2w i)%w=memory s(fr+n2w i)%w).
{ intros i [<-|[<-|[<-|[]]]];apply Same;left;cbn;auto. }
exists buf,n,f;rewrite(Field 24 ltac:(cbn;auto)),(Field 32 ltac:(cbn;auto)),(Field 40 ltac:(cbn;auto)).
split;[exact Buf|split;[exact Len|split;[exact Pay|split;[|split;[intros H;specialize(Low H);lia|exact Size]]]]].
destruct((n2w 0<+n)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s t _ _ _ D B);[apply Same;right;auto|exact First].
Qed.
End Qz5e6.

Module Qz5e7.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz7b Qz40b Qz93 Qz336 Qz40e Qz410 Qz40f Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz3a6 Qz406.
Import Qz411 Qz43e Qz442 Qz440 Qz43f Qz43c.
Import Qz378 Qz42b Qz40c Qz443 Qz433 Qz43b Qz39a.
Import Qz425 Qz5e0 Qz5e3 Qz41c Qz414 Qz421 Qz422 Qz426.
Import Qz5e4 Qz5e6 Qz5e5 Qz3ab Qz335 Qz334.


Theorem finish_call_frame_rule {F} (s t:state 64 F) fr node outer:
mapped s ->has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->
caller_finish_permission s node outer ->holds outer(memory s) ->evaluate(fill_finish_call,s)=(None,t) ->holds outer(memory t).
Proof.
intros M Top Nd Data Perm Own Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
rewrite(proj1 M) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ finish_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exact(node_finish_frame_rule entry z node fr outer ret M eq_refl eq_refl Data Perm Own Run).
Qed.
End Qz5e7.

Module Qz5e8.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz7b Qz40b Qz93 Qz336 Qz40e Qz410 Qz40f Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz3a6 Qz406.
Import Qz411 Qz43e Qz442 Qz440 Qz43f Qz43c.
Import Qz378 Qz42b Qz40c Qz443 Qz433 Qz43b Qz39a.
Import Qz425 Qz5e0 Qz5e3 Qz41c Qz414 Qz421 Qz422 Qz426.
Import Qz5e4 Qz5e6 Qz5e5 Qz3ab Qz335 Qz334.
Definition existing_finish_writes {F} (s:state 64 F) node (a:word64):=
a=(node+n2w 8)%w \/a=(node+n2w 16)%w \/
(memory s node<>panSem.Word(n2w 1) /\exists st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\(overlaps_bytes(w2n st)200 a \/overlaps_bytes(w2n pad)136 a)) \/
(exists child,finish_child_slot(memory s)node child /\needs_digest child(child_tag s child)(child_length s child) /\a=(child+n2w 24)%w).
Lemma finish_writes_permission {F} (s:state 64 F) node frame:
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->outside_packet frame hp) ->
disjoint_cells(cells frame)(existing_finish_writes s node) ->caller_finish_permission s node frame.
Proof.
intros Outside Apart;split;[exact Outside|split;[intros Live;apply(Apart _ Live);left;reflexivity|split]].
- intros Live;apply(Apart _ Live);right;left;reflexivity.
- split.
+ intros K st pad S P;split;intros a Live Over;apply(Apart _ Live);right;right;left;split;try exact K;exists st,pad;auto 6.
+ intros child Slot Need Live;apply(Apart _ Live);right;right;right;exists child;auto.
Qed.
End Qz5e8.

Module Qz5e9.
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
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz40b Qz93 Qz40e Qz410 Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz406.
Import Qz411 Qz43e Qz442 Qz440 Qz43f Qz43c.
Import Qz378 Qz42b Qz40c Qz443 Qz433 Qz43b Qz39a.
Import Qz425 Qz5e0 Qz5e3 Qz41c Qz414 Qz421 Qz422 Qz426.
Import Qz5e4 Qz5e6 Qz5e5 Qz3ab Qz335 Qz334.
Import Qz4e Qz75 Qz3e9 Qz3a6 Qz40f Qz336 Qz87 Qz7b Qz2ef.
Example scratch_alloc_keeps_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")4)(function_body guestFn_scratch_alloc)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_allocator_floor {F} low:@credit_env(allocated_through low) F walk_allocator.
Proof.
intros f Checked vs pc ls rt L s t value Map Floor Run;apply bool_decide_spec in Checked;destruct Checked as [->| ->].
- exact(allocator_heap_floor low (strlit "alloc") eq_refl vs pc ls rt L s t value Map Floor Run).
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L) as (n & Args & Arg & ->).
destruct Floor as (hp & Hp & Bounds);exists hp;split;[|exact Bounds].
rewrite(full_globals_sound _ _ (preserves_key_sound _ 4) _ scratch_alloc_keeps_heap (set_locals ls s) t _ (proj1 Map) Run);exact Hp.
Qed.
Lemma walk_helper_floor {F} low:@credit_env(allocated_through low) F walk_helpers.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) fill_helpers walk_allocator (walk_allocator_floor low)). Qed.
Theorem walk_heap_monotone {F} p (s t:state 64 F) hp r:arena_check walk_helpers p=true ->mapped s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(r,t) ->successful r ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp<=w2n next<=w2n heap_limit.
Proof.
intros Ch M Hp Fit E Ok;apply(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (walk_helper_floor(w2n hp)) p Ch s t r M);[exists hp;exact(conj Hp(conj(N.le_refl _) Fit))|exact E|exact Ok].
Qed.
End Qz5e9.

Module Qz5ea.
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
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz421 Qz426.
Lemma finish_low_cell {F} (s t:state 64 F) fr child hp a:
mapped s ->has_word s(strlit "top")fr ->has_word s(strlit "nd")child ->finish_data s fr child ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n a+8<=w2n hp ->
~existing_finish_writes s child a ->evaluate(fill_finish_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Top Nd Data Hp Low Safe Run.
apply(finish_call_frame_rule s t fr child (word_points_to a(memory s a)) M Top Nd Data);[|reflexivity|exact Run].
apply finish_writes_permission.
- intros b B x ->;rewrite Hp in B;injection B as <-;left;exact Low.
- intros x ->;exact Safe.
Qed.
End Qz5ea.

Module Qz5eb.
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
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz425 Qz42b Qz42a Qz421 Qz2f5.
Definition disjoint_intervals (p:word64)(size:N)(q:word64)(len:N):Prop:=
w2n p+size<=w2n q \/w2n q+len<=w2n p.
Definition after_workspace (st pad p:word64):Prop:=
w2n st+200<=w2n p /\w2n pad+136<=w2n p.
Theorem populated_branch_input {F} (s:state 64 F) node hp st pad:
let child:=slot_at(memory s)node in let len:=length_at(memory s)node in
let value:=theWord(memory s(node+n2w 160)%w) in let vlen:=theWord(memory s(node+n2w 168)%w) in
let ptr:=byte_align value in
mapped s ->sourceBase<=w2n node ->aligned 3 node ->w2n node+176<=w2n hp ->w2n hp<=w2n heap_limit ->
aligned 3 st ->aligned 3 pad ->after_workspace st pad node ->memory s node=panSem.Word(n2w 3) ->
w2n vlen<=heapEnd ->
((n2w 0<+vlen)%w=true ->memaddrs s ptr /\w2n ptr+8<=w2n hp /\after_workspace st pad ptr /\disjoint_intervals ptr 8 node 176) ->
(forall i,i<16 ->child i<>n2w 0 ->w2n(child i)+32<=w2n hp /\after_workspace st pad(child i) /\disjoint_intervals(child i)32 node 176) ->
(forall i,i<16 ->needs_digest(child i)(tag_at(memory s)node i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)<=heapEnd /\
(forall j,j<16 ->child j<>n2w 0 ->child i=child j \/disjoint_intervals(child i)32(child j)32) /\
((n2w 0<+vlen)%w=true ->disjoint_intervals ptr 8 (child i)32)) ->
branch_input s node hp st pad.
Proof.
intros child len value vlen ptr (_ & D) Base Al Room Lim As Ap Ws Kind VL Value Children Digest.
pose proof(w2n_lt hp) as Bound;destruct Ws as (St & Pad).
assert(A:forall i,i<=168 ->w2n(node+n2w i)%w=w2n node+i) by(intros;apply frame_slot_offset;lia).
assert(Addr:forall i,i<=168 ->i mod 8=0 ->ordinaryDomain(node+n2w i)%w).
{ intros i I Mod;apply heap_word_access;try(rewrite A by lia);try(change(w2n heap_limit) with scratchStart in Lim;lia).
apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0) in Al;change((w2n node+i)mod 8=0);lia. }
set(tag:=tag_at(memory s)node).
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
set(low:=fun a=>branch_metadata node child tag a \/branch_value_sources node value vlen a).
assert(Cases:forall a,low a ->(w2n node+32<=w2n a<=w2n node+168) \/
(exists i,i<16 /\child i<>n2w 0 /\w2n(child i)<=w2n a<=w2n(child i)+16) \/
((n2w 0<+vlen)%w=true /\a=ptr)).
{ intros a [(i & I & [->|[Non [->|[_ ->]]]])|[[<-|[<-|[]]]|[Pos ->]]].
- left;unfold slot_address;rewrite A by lia;lia.
- right;left;exists i;repeat split;auto;lia.
- right;left;exists i;destruct(Children i I Non) as (CS & _);rewrite frame_slot_offset by lia;repeat split;auto;lia.
- left;rewrite A by lia;lia.
- left;rewrite A by lia;lia.
- auto. }
assert(Protected:forall a,low a -> w2n a+8<=w2n hp /\after_workspace st pad a /\
(w2n a<w2n node \/w2n node+32<=w2n a)).
{ intros a Live;destruct(Cases a Live) as [Within|[(i & I & Non & CR)|(Pos & ->)]].
- unfold after_workspace;repeat split;lia.
- destruct(Children i I Non) as (CS & (S & P) & Apart);unfold disjoint_intervals in Apart;unfold after_workspace;repeat split;lia.
- destruct(Value Pos) as (_ & VS & (S & P) & Apart);unfold disjoint_intervals in Apart;unfold after_workspace;repeat split;lia. }
assert(Safe:forall a,cells frame a ->(w2n a<w2n node \/w2n node+32<=w2n a) /\after_workspace st pad a).
{ intros a [M|[V|High]];[specialize(Protected a(or_introl M))|specialize(Protected a(or_intror V))|];unfold after_workspace in *;intuition lia. }
unfold branch_input;fold child tag len value vlen frame.
split;[exact Kind|split;[rewrite D;apply Addr;lia|split;[rewrite D;apply Addr;lia|]]].
split;[intros Pos;exact(proj1(Value Pos))|split;[exact VL|split;[intros a R;exact(proj1(Protected a R))|]]].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intros i I;unfold slot_address;apply Addr;lia|split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]]].
split;[intros a H [X Y];destruct(Safe _ H) as (_ & S & P);lia|split;[intros a H [X Y];destruct(Safe _ H) as (_ & S & P);lia|]].
intros i I Need;destruct(Digest i I Need) as (Dom & Size & Distinct & ValueApart).
destruct(Children i I (proj1 Need)) as (CS & _ & Apart);unfold disjoint_intervals in Apart.
split;[exact Dom|split;[change heapEnd with 33806089704 in Size;change(dimword 64) with 18446744073709551616;lia|]].
set(a:=(child i+n2w 24)%w);assert(Loc:w2n a=w2n(child i)+24) by(unfold a;apply frame_slot_offset;lia).
intros [M|[V|High]];[pose proof(Cases a(or_introl M)) as R|pose proof(Cases a(or_intror V)) as R|lia];
destruct R as [Own|[(j & J & Non & Site)|(Pos & Eq)]];try lia;
first [destruct(Distinct j J Non) as [E|Disj];[rewrite E in Loc;lia|unfold disjoint_intervals in Disj;lia]|
specialize(ValueApart Pos);unfold disjoint_intervals in ValueApart;subst a;rewrite <-Eq in ValueApart;lia].
Qed.
End Qz5eb.

Module Qz5ec.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2d0 Qz2ce Qz1c Qz65 Qz4a.
Local Opaque evaluate guest_table.
Import Qz2d1 Qz51 Qzf.
Import Qz2d2 Qz68 Qz50 Qz93.
Definition invalidate_site:prog 64:=panLang.Call (Some(None,None))(strlit "node_invalidate")[Var Local(strlit "node")].
Example invalidate_lookup:FLOOKUP guest_table(strlit "node_invalidate")=Some
([(strlit "nd",One)],(function_body guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma invalidate_store {F} (s t:state 64 F) node i:
has_word s(strlit "nd")node ->
evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->
has_word t(strlit "nd")node /\ forall a,a<>(node+n2w i)%w ->memory t a=memory s a.
Proof.
intros Nd Run;destruct(stored_word s t _ (panLang.Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ _ Nd) eq_refl Run) as (_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Run) as (L & _);split;[unfold has_word;rewrite L;exact Nd|exact Keep].
Qed.
Theorem invalidate_footprint {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->locals t=locals s /\
forall a,a<>(node+n2w 8)%w -> a<>(node+n2w 16)%w -> a<>(node+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code Node E;destruct(ordinary_call_exit _ _ _ _ _ E I) as (vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
split;[reflexivity|]. cbn [extra.OPT_MMAP eval] in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Nd:has_word entry(strlit "nd")node) by(unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (y & B & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & C & End).
destruct(invalidate_store entry x node 8 Nd A) as (Nx & M1).
destruct(invalidate_store x y node 16 Nx B) as (Ny & M2).
destruct(invalidate_store y z node 24 Ny C) as (_ & M3).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate].
intros a D8 D16 D24;change(memory z a=memory s a);rewrite M3,M2,M1 by assumption;reflexivity.
Qed.
End Qz5ec.

Module Qz5ed.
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
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Theorem invalidate_node_words {F} (s t:state 64 F) node ret:
has_word s(strlit "nd")node ->evaluate(function_body guestFn_node_invalidate,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\globals t=globals s /\
forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w]) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Nd Run;destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & T1).
destruct(return_after_store _ _ _ _ _ _ T1) as (y & B & T2).
destruct(return_after_store _ _ _ _ _ _ T2) as (z & C & End).
destruct(header_store s x _ node 8 (panLang.Const(n2w 0))(n2w 0) Nd eq_refl A) as (L1 & G1 & M1).
assert(Nx:has_word x(strlit "nd")node) by(unfold has_word;rewrite L1;exact Nd).
destruct(header_store x y _ node 16 (panLang.Const(n2w 0))(n2w 0) Nx eq_refl B) as (L2 & G2 & M2).
assert(Ny:has_word y(strlit "nd")node) by(unfold has_word;rewrite L2,L1;exact Nd).
destruct(header_store y z _ node 24 (panLang.Const(n2w 0))(n2w 0) Ny eq_refl C) as (L3 & G3 & M3).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|split;[change(globals z=globals s);congruence|]]. intro a;change(memory (empty_locals z) a) with(memory z a);rewrite M3,M2,M1.
repeat destruct(decide _);cbn [In] in *;intuition congruence.
Qed.
Theorem invalidate_call_words {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(invalidate_site,s)=(None,t) ->
globals t=globals s /\
forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w]) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Code Node E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Nd:has_word entry(strlit "nd")node) by(unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(proj2(invalidate_node_words entry u node val Nd Run)).
Qed.
End Qz5ed.

Module Qz5ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz35b Qz35a Qz65 Qz1 Qz4e Qz68 Qz4a Qz40 Qz5 Qz4d Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz35c Qz5ed Qz5ec Qz42 Qz51.
Import list.
Definition tracked_delete_stack {F}(s:state 64 F):=
has_word s top_key(n2w 0) \/exists sp fp q tail,
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n fp<=w2n sp /\
has_word s top_key q /\deletion_stack(memory s)(w2n sp)(q::tail).
End Qz5ee.

Module Qz5ef.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz7c Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz5db Qz368 Qz5dd.
Theorem mapped_branch_finish {F} (s t:state 64 F) hp fp sp res:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "res")res ->
(forall a,eval s delete_child_addr=Some(ValWord a) ->w2n a<w2n fp) ->
evaluate(branch_finish,s)=(None,t) ->arena_after s t hp fp sp.
Proof.
intros M P O Res Slot E;destruct(seq_done _ _ _ _ E) as(mid & Write & Call).
destruct(eval s delete_child_addr) as[[[a]| |]|] eqn:A;try solve[unfold delete_child_store in Write;rewrite evaluate_eqn in Write;cbn [evaluate_body] in Write;rewrite A in Write;discriminate Write].
destruct(stored_word s mid delete_child_addr (named "res") a res A Res Write) as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Write) as(_ & G).
destruct(assignment_call _ _ _ _ _ Call) as(args & pc & ls & sh & rv & z & Args & L & Run & ->).
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some([(strlit "node",One)],(function_body guestFn__collapse_branch,One))) by(vm_compute;reflexivity).
assert(Mm:mapped mid) by exact(mapped_preserved _ _ _ _ Write M).
unfold lookup_code in L;rewrite(proj1 Mm),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Pm:arena_pointers mid hp fp sp) by(unfold arena_pointers;rewrite G;exact P).
destruct(mapped_branch_frame entry z hp fp sp rv Mm Pm O Run) as(n & Rise & Pz & Oz & Above).
exists n;split;[exact Rise|split;[exact Pz|split;[exact Oz|]]].
intros x Range;change(memory z x=memory s x);rewrite Above by exact Range.
apply Other;specialize(Slot a eq_refl);intros ->;lia.
Qed.
Theorem mapped_ext_finish {F} (s t:state 64 F) node res hp fp sp :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "fnode")node ->has_word s(strlit "res")res ->(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) -> w2n(node+n2w 48)%w<w2n fp) ->
evaluate(ext_finish,s)=(None,t) ->arena_after s t hp fp sp.
Proof.
intros M P O N R Layout E;pose proof(proj1 M) as C.
destruct(assignment_call _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)ext_args=Some args) in Args;unfold ext_args in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(named "fnode")=Some(ValWord node)) in N;change(eval s(named "res")=Some(ValWord res)) in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _)) as [seg|] eqn:Seg;try discriminate Args;destruct(eval s saved_slot) as [sl|] eqn:Len;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_delete_ext_finish")=Some
([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(function_body guestFn__delete_ext_finish,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Ids:has_word entry(strlit "node")node /\ has_word entry(strlit "nc")res /\ FLOOKUP(locals entry)(strlit "sl")=Some sl)
by (unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as (Nd & Ch & Vl).
exact(mapped_extension_frame entry z hp fp sp node res rv M P O Nd Ch Layout Run).
Qed.

Import Qz5ee.
Definition unwind_slots {F}(s:state 64 F)(fp:word 64):=
exists node res,has_word s(strlit "fnode")node /\has_word s(strlit "res")res /\
forall w,eval s frame_kind_guard=Some(ValWord w) -> if negb(bool_decide(w=n2w 0)) then
(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp)
else (forall a,eval s delete_child_addr=Some(ValWord a) ->w2n a<w2n fp).
Theorem mapped_unwind_finish {F}(s t:state 64 F)hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->unwind_slots s fp ->
evaluate(unwind_finish,s)=(None,t) ->arena_after s t hp fp sp.
Proof.
intros M P O (node & res & Nn & R & Cases) E;rewrite unwind_branches,evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s frame_kind_guard) as[[[w]| |]|] eqn:G;try discriminate E;specialize(Cases w eq_refl).
destruct(negb _);[exact(mapped_ext_finish _ _ _ _ _ _ _ M P O Nn R Cases E)|exact(mapped_branch_finish _ _ _ _ _ _ M P O R Cases E)].
Qed.
End Qz5ef.

Module Qz5f0.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.


Lemma normal_unwind_address {F}(s t:state 64 F):mapped s ->evaluate(erase_unwind,s)=(None,t) ->local_index s "top"<heapEnd.
Proof.
intros M E;rewrite unwind_code in E;destruct(normal_decl _ _ _ _ _ _ E) as(v & end_ & Read & _).
destruct(loaded_inside false (increment top_key(n2w 8)) s v (proj2 M) Read) as(addr & A & Range).
destruct(addition_inputs _ _ _ _ A) as(q & d & H & D & Eq);injection D as <-;injection Eq as ->.
unfold local_index;fold top_key;rewrite(ordered_index_word w2n s top_key q H).
change(2701131776<=w2n(q+n2w 8)%w<33806089704) in Range;change(w2n q<33806089704).
unfold word_add in Range;rewrite !w2n_n2w in Range;change(dimword 64) with 18446744073709551616 in Range.
change(8 mod 18446744073709551616) with 8 in Range;pose proof(w2n_lt q) as B;change(w2n q<18446744073709551616) in B.
destruct(N.lt_ge_cases(w2n q+8)18446744073709551616);[rewrite N.mod_small in Range by lia;lia|].
replace(w2n q+8) with ((w2n q+8-18446744073709551616)+1*18446744073709551616) in Range by lia.
rewrite N.Div0.mod_add,N.mod_small in Range by lia;lia.
Qed.
End Qz5f0.

Module Qz5f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz35b Qz35a Qz65 Qz1 Qz4e Qz68 Qz4a Qz40 Qz5 Qz4d Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz35c Qz5ed Qz5ec Qz42 Qz51.
Import list.
Import Qz5ee Qz89 Qzb3 Qz55 Qz1c Qz380 Qz337 Qz81 Qze3 Qzef Qz8f Qzf0 Qz50 Qz18 Qz150.
Definition collapse_delete_site:prog 64:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[Var Local(strlit "node")].
End Qz5f1.

Module Qz5f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz35b Qz35a Qz65 Qz1 Qz4e Qz68 Qz4a Qz40 Qz5 Qz4d Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz35c Qz5ed Qz5ec Qz42 Qz51.
Import list.
Import Qz5ee Qz89 Qzb3 Qz55 Qz1c Qz380 Qz337 Qz81 Qze3 Qzef Qz8f Qzf0 Qz50 Qz18 Qz150.
Import Qz5f1 Qz1c5 Qz8c Qzf7.
Import Qz7c Qz19 Qz3 Qz4d Qzf.
Import Ast.
Lemma delete_byte_word {F}(s:state 64 F)e v:eval s (LoadByte e)=Some v ->exists w,v=ValWord w.
Proof.
cbn [eval];destruct(eval s e) as[[[ptr]| |]|];try discriminate;unfold mem_load_byte;
destruct(memory s _);destruct(classical_dec _);try discriminate;intros[= <-];eexists;reflexivity.
Qed.


Lemma erase_row_node {F}(s t:state 64 F):evaluate(erase_step,s)=(None,t) ->exists node,has_word s(strlit "node")node.
Proof.
rewrite erase_reset_site;intro E;destruct(seq_done _ _ _ _ E) as(u & Reset & Run).
unfold erase_tail in Run;cbn [erase_step outer_step first_loop function_body guestFn__mpt_delete_node_body body] in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run.
destruct(FLOOKUP(locals u)(strlit "node")) as [[[n]| |]|] eqn:N;try discriminate Run.
exists n;unfold has_word;lazymatch type of Reset with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "node") p eq_refl _ _ _ Reset Logic.I) in N end;exact N.
Qed.
End Qz5f2.

Module Qz5f3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz81 Qz55 Qz473 Qz477 Qz478.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz479 Qz365 Qz73.
Fixpoint ordinary_with_bytes(p:prog 64):bool:=match p with
|StoreByte _ _=>true
|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_with_bytes q
|Seq x y|If _ x y=>ordinary_with_bytes x &&ordinary_with_bytes y
|_=>ordinary_or_raise p end.
Lemma byte_flow_sound {F} p:ordinary_with_bytes p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->ordinary_exit r.
Proof.
induction p;cbn [ordinary_with_bytes];intros H st t r E;try solve[exact(ordinary_or_raise_sound _ H _ _ _ E)].
all:try solve[eapply(ordinary_while _ _ (IHp H));exact E].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact Logic.I].
destruct(evaluate(p,_)) as[o u] eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
- destruct(eval st e) as[[[w]| | ]|],(eval st e0) as[[[v]| | ]|];try solve[injection E as <- _;exact Logic.I].
destruct(mem_store_byte _ _ _ _ _);injection E as <- _;exact Logic.I.
- apply andb_true_iff in H as[A B];destruct(evaluate(p1,st)) as[[o|]u] eqn:L;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply andb_true_iff in H as[A B];destruct(eval st e) as[[[w]| | ]|];try solve[injection E as <- _;exact Logic.I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact Logic.I];destruct(lookup_code _ _ _) as[[pc[ls rt]]|];[|injection E as <- _;exact Logic.I].
destruct(clock st=?0);[injection E as <- _;exact Logic.I|];rewrite fix_clock_evaluate in E;destruct(evaluate(pc,_)) as[[o|]u];[destruct o|];try solve[injection E as <- _;exact Logic.I].
destruct(_ && _)%bool;[|injection E as <- _;exact Logic.I];destruct(evaluate(p,_)) as[o z] eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
Qed.
Theorem preserves_ordinary_while {F} root(start:state 64 F)(P:state 64 F->Prop) g p:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->ordinary_with_bytes p=true ->
preserves_phrase root start P p ->preserves_phrase root start P (While g p).
Proof.
intros Same Safe Body s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> r t At Credit E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:On;[|injection E as <- <-;exact Credit].
destruct(clock s=?0) eqn:Tick;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0) by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start p(dec_clock s)) by(exact(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ _ G Nz Tick))).
assert(Fund:P(dec_clock s)) by exact(Same s (dec_clock s) eq_refl Credit).
destruct(evaluate(p,dec_clock s)) as[[v|]u] eqn:B.
- pose proof(byte_flow_sound p Safe _ _ _ B) as Ord;destruct v;try contradiction;
injection E as <- <-;exact(Body _ _ _ Visit Fund B Flow).
- assert(L:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ B);cbn [clock dec_clock set_clock] in *;lia).
apply(IH (clock u) L u eq_refl r t (reached_child _ _ _ _ _ _ At (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) (Body _ _ _ Visit Fund B Logic.I) E Flow).
Qed.
End Qz5f3.

Module Qz5f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz35b Qz35a Qz65 Qz1 Qz4e Qz68 Qz4a Qz40 Qz5 Qz4d Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz35c Qz5ed Qz5ec Qz42 Qz51.
Import list.
Import Qz5ee Qz89 Qzb3 Qz55 Qz1c Qz380 Qz337 Qz81 Qze3 Qzef Qz8f Qzf0 Qz50 Qz18 Qz150.
Import Qz5f1 Qz1c5 Qz8c Qzf7.
Import Qz7c Qz19 Qz3 Qz4d Qzf.
Import Ast.
Import Qz5f2 Qz63 Qz360 Qz5dd Qzc3 Qz5f3 Qz55 Qz473 Qz477 Qz478 Qz365 Qz73.






Import Qz7e.
Definition delete_start {F}(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))
(set_var(strlit "res")(ValWord(n2w 0))(set_var top_key(ValWord(n2w 0))s)).
Ltac enter_delete_prefix H :=
cbn [function_body guestFn__mpt_delete_node_body body] in H;
do 3 (lazymatch type of H with reached ?root ?start (Dec ?k ?sh (Const ?w) ?p) ?s =>
let Next:=fresh "Next" in pose proof(reached_child _ _ _ _ _ _ H (dec_run k sh (Const w) p s (ValWord w) eq_refl eq_refl)) as Next;clear H;rename Next into H end).
Theorem entered_delete_descent {F}root(start s:state 64 F):
reached root start (function_body guestFn__mpt_delete_node_body)s ->
reached root start (While descent_guard erase_step)(delete_start s) /\tracked_delete_stack(delete_start s).
Proof.
intro At;split.
- enter_delete_prefix At;eapply reached_child;[exact At|apply seq_left_run].
- left;unfold delete_start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz5f4.

Module Qz5f5.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz10 Qz337 Qz5f0 Qz5ef Qz5f4 Qz5ee.
Fixpoint possible_pops(frames:list(word 64)):N:=match frames with
| []=>0 | q::tail=>if w2n q <? heapEnd then 1+possible_pops tail else 1 end.
Lemma frames_fit_domain m frames low:deletion_stack m low frames ->
possible_pops frames<=1+(heapEnd+39-low)/40.
Proof.
revert low;induction frames as[|q tail IH];intros low Stack;[cbn;lia|].
destruct Stack as(B & _ & _ & Rest);cbn [possible_pops];destruct(N.ltb_spec(w2n q)heapEnd);[|lia].
specialize(IH _ Rest);assert(Le:(heapEnd+39-(w2n q+40))/40+1<=(heapEnd+39-low)/40).
{ replace ((heapEnd+39-(w2n q+40))/40+1) with (((heapEnd+39-(w2n q+40))+1*40)/40) by(rewrite N.div_add;lia).
apply N.Div0.div_le_mono;lia. }
lia.
Qed.
Definition frame_count_limit:=Eval vm_compute in (1+(heapEnd+39)/40).
End Qz5f5.

Module Qz5f6.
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
Import Qz35a Qz5ef Qz5f5 Qze1 Qz5f1.
Definition trie_arena_site (p:prog 64):=heap_observer p ||match p with panLang.Call _ f _=>bool_decide(f=strlit "_collapse_branch")|Seq _ (Assign Local k (panLang.Load One _))=>bool_decide(k=strlit "top")|_=>false end.




Section Observer.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:release_sites root start.
Let Valid p (s:state 64 F):=directly_safe p /\guest_arenas s.
Let Closed p:=excludes_site trie_arena_site arena_family p=true.


End Observer.
Local Opaque guestAst guest_table evaluate.
End Qz5f6.

Module Qz5f7.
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
Lemma after_init_pairs:complete_pairs after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.

Theorem paired_source_arena {F} observer (s u:state 64 F) p lower:
(forallb(excluded_entry observer arena_family)(functions guestAst)=true) ->
(forallb(excluded_entry observer init_only)(functions guestAst)=true) ->
observer Qz1e.entry_call=false ->
observer (Seq first_initializer after_mem_init)=false ->
excludes_site observer init_only first_initializer=true ->
(forall tag,observer(frame_restore tag)=false) ->
(forall tag tail,observer(Seq(frame_restore tag)tail)=false) ->
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->
saved_pair_words Qz1e.entry_call s lower ->
observer p=true ->reached Qz1e.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
intros Closed InitClosed Entry Top InitExcluded Frame Slice M Base Standalone Saved Mark Path Low.
destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[congruence|].
inversion Edge2;subst.
- pose proof(excluded_reach observer init_only InitClosed first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) InitExcluded More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as A;
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
refine(paired_observer_range after_mem_init a lower observer Closed (eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base) _ _ Frame Slice post_init_arena_frame after_init_pairs A p u More Mark Low) end.
+ intros sub v f args b ls0 sh Check Site Here Enter Before Range;eapply(Standalone sub v f args b ls0 sh Check);[|exact Here|exact Enter|exact Before|exact Range].
refine(reached_trans _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
+ intros tag v scratch frame Site Before Scratch Fm;eapply(Saved tag v scratch frame);[|exact Before|exact Scratch|exact Fm].
refine(reached_trans _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
Qed.
Import Qz5d8 Qz5f6 Qz460.
Definition frame_release_statement (p:prog 64):bool:=
match p with panLang.Call _ f _=>bool_decide(f=strlit "frame_mem_release")|_=>false end.
Definition paired_consumer p:=
match p with Seq a _=>negb(frame_release_statement a) | _=>negb(frame_release_statement p) end &&
(frame_observer p || trie_arena_site p || child_capture_site p).
Example consumer_excludes_writers:forallb(excluded_entry paired_consumer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example consumer_excludes_initializers:forallb(excluded_entry paired_consumer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem consumer_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->
saved_pair_words Qz1e.entry_call s lower ->
paired_consumer p=true ->reached Qz1e.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena paired_consumer s u p lower consumer_excludes_writers consumer_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End Qz5f7.

Module Qz5f8.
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
Import Qz382 Qz4f.
Import Qz67 Qze0 Qzf0.
Lemma reached_returning_bind_tail {F} root (start s t:state 64 F) key sh fn args q ret vs pc ls rt val mid:
reached root start (DecCall key sh fn args q)s ->
evaluate(DecCall key sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
reached root start q(set_var key val(set_locals(locals s)mid)).
Proof.
intros R E A L B;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R E) as (vs2 & p2 & ls2 & rt2 & v2 & z & last & A2 & L2 & _ & B2 & Site & _).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-;exact Site.
Qed.
Lemma reached_after_void {F} root (start s t:state 64 F) fn args q ret vs pc ls rt value mid:
reached root start(Seq(Call(Some(None,None))fn args)q)s ->
evaluate(Seq(Call(Some(None,None))fn args)q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
reached root start q(set_locals(locals s)mid).
Proof.
intros R E A L B;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
set(call:=Call(Some(None,None))fn args) in *;destruct(evaluate(call,s)) as [[r|] u] eqn:Run.
{ injection E as -> <-;exfalso;exact(falls_through_sound call eq_refl _ _ _ Run). }
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as (vs2 & pc2 & ls2 & sh2 & v2 & z & A2 & L2 & B2 & _ & ->).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-.
eapply reached_child;[exact R|apply seq_right_run;exact Run].
Qed.
End Qz5f8.

Module Qz5f9.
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
Import Qz382 Qze0 Qz4f Qz67.
Definition message_clear:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)].
Definition message_alloc:=DecCall(strlit "out") One(strlit "alloc")[Const(n2w 96)]
(Seq message_clear(Dec(strlit "frame")One(Const(n2w 0))route_site)).
Example message_setup_shape:message_wrapper=Seq Skip message_alloc.
Proof. reflexivity. Qed.
Local Opaque route_site guestAst guest_table evaluate.
Lemma clear_message_output {F} (s z:state 64 F) base pc ls sh value :
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 96)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+96<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
forall j,j<12 ->memory z(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C L A Room Clear;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros j J;refine(zeroed_word_range 96 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room Clear j J).
all:unfold has_word;change (locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 96)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qz5f8.
Theorem message_routing_reached {F} (s t:state 64 F) base ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit ->aligned 3 base ->
evaluate(message_wrapper,s)=(Some(panSem.Return ret),t) ->
exists (route last:state 64 F),reached message_wrapper s route_site route /\has_word route(strlit "out")base /\gas_cell route base 80=panSem.Word(n2w 0) /\
gas_cell route base 88=panSem.Word(n2w 0) /\w2n base+96<=w2n heap_limit /\
code route=guest_table /\evaluate(route_site,route)=(Some(panSem.Return ret),last) /\memory last=memory t.
Proof.
intros C Hp Lim Align E;assert(Ar:reached message_wrapper s message_alloc s) by(rewrite message_setup_shape;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite message_setup_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & p & ls & rt & val & u & v & Args & Look & Body & Rest & ->).
pose proof(reached_returning_bind_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ar E Args Look Body) as AllocReach.
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ Body) as Cu.
apply(heap_alloc_return _ _ (n2w 96) _) in Body;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 96:word 64)))(strlit "n")=Some(ValWord(n2w 96)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Body as (hp & At & Reserve & Ceiling & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp)) in At;rewrite Hp in At;injection At as <-.
pose proof(Reserve Lim) as Fits;change(w2n(n2w 96:word 64)) with 96 in Fits.
assert(Room:w2n base+96<=dimword 64) by(pose proof(w2n_lt heap_limit);lia).
set(nd:=set_var _ _ _) in Rest;destruct(call_then_return _ _ _ _ _ _ Rest) as (vs & pc & ls & sh & value & z & Args & L & Clear & Tail).
pose proof(reached_after_void _ _ _ _ _ _ _ _ _ _ _ _ _ _ AllocReach Rest Args L Clear) as BeforeFrame.
cbn [extra.OPT_MMAP eval] in Args;unfold nd in Args;cbn [set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
assert(Cn:code nd=guest_table) by (unfold nd;cbn [set_var set_locals code];rewrite Cu;exact C).
pose proof(clear_message_output nd z base pc ls sh value Cn L Align Room Clear) as Words.
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval shape_of] in Tail.
lazymatch type of Tail with context[evaluate(route_site,?st)]=>set(route:=st) in * end.
destruct(evaluate(route_site,route)) as [r last] eqn:R;destruct(bool_decide _) in Tail;[injection Tail as -> <-|discriminate Tail].
exists route,last;split;[eapply reached_child;[exact BeforeFrame|apply dec_run;reflexivity]|]. split;[unfold route,nd,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Words 10 ltac:(vm_compute;reflexivity))|split;[exact(Words 11 ltac:(vm_compute;reflexivity))|split;[lia|split;[|auto]]]].
change(code z=guest_table);exact(eq_trans(evaluate_code_invariant _ _ _ _ Clear) Cn).
Qed.
End Qz5f9.

Module Qz5fa.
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
Import Qz5f7 Qz5c0 Qz3b3 Qz382 Qz67 Qz5f9 Qz4f Qz316.
Import alignment.

Definition message_entry_observer (p:prog 64):bool:=match p with
|Seq panLang.Skip (DecCall k One f [panLang.Const n] _)=>
bool_decide(k=strlit "out") && bool_decide(f=strlit "alloc") && bool_decide(n=n2w 96)
|_=>false end.
Example message_entry_excludes_writers:forallb(excluded_entry message_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_entry_excludes_setup:forallb(excluded_entry message_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem message_entry_arenas {F}(start s:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start message_wrapper s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P At Bound.
refine(paired_source_arena message_entry_observer start s message_wrapper lower message_entry_excludes_writers message_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Lemma returning_binding_consumes_clock {F} key shape f args body (s t:state 64 F) value:
evaluate(DecCall key shape f args body,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate].
destruct(lookup_code _ _ _) as [[p [ls rt]]|];[|discriminate].
destruct(clock s=?0) eqn:Tick;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate.
destruct(evaluate(p,set_locals ls(dec_clock s))) as [[r|]u] eqn:Alloc;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(body,_)) as [r fin] eqn:Tail;intros Run;injection Run as _ <-.
pose proof(evaluate_clock _ _ _ _ Alloc) as A;pose proof(evaluate_clock _ _ _ _ Tail) as B.
cbn [set_locals set_var clock dec_clock set_clock] in *;lia.
Qed.

Lemma message_wrapper_consumes_clock {F} (s t:state 64 F) value:
evaluate(message_wrapper,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
intro Run;rewrite(proj1 wrapper_allocation) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
eapply returning_binding_consumes_clock;exact Run.
Qed.
End Qz5fa.

Module Qz5fb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz1 Qz81 Qz31e Qz2db Qz31b Qz3ae Qz3ac Qz333 Qz3ad Qz319 Qz318 Qz5bd Qz5be Qz3b3 Qz382 Qz2ef Qz4f Qz67.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Example output_suffix_floor_checks:
check_marks [] allocated_result_body=true /\ writes_other_heap allocated_result_body=true /\
excludes_site mem_init_mark after_fork_routine allocated_result_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma returned_output_suffix_floor {F} (start t:state 64 F) value low:
code start=guest_table ->pointer_property(above_floor low)start ->
evaluate(allocated_result_body,start)=(Some(panSem.Return value),t) ->
pointer_property(above_floor low)t.
Proof.
intros C Init Run;destruct output_suffix_floor_checks as (Marks & Pure & NoInitCode).
assert(NoInit:forall p s args,reached allocated_result_body start p s ->calls_here p(strlit "mem_init")args ->False).
{ intros p s args At Here.
pose proof(excluded_reach _ _ (proj1(proj2 output_floor_checks)) _ _ _ _ C NoInitCode At) as Absent.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
assert(Saved:saved_floor_from allocated_result_body start low 0).
{ apply(all_saved_floors _ _ _ C Marks);intros lower Earlier k sh tail u At Bound.
exact(reached_pointer_property allocated_result_body start lower (above_floor low) C
(reachable_floor_writer allocated_result_body start low C NoInit lower Earlier)
heap_observer observer_table Init Pure _ _ At eq_refl Bound). }
exact(pointer_run_post allocated_result_body start 0 (above_floor low) C
(reachable_floor_writer allocated_result_body start low C NoInit 0 Saved)
(allocated_result_body,start) (reached_root _ _) Pure _ _ Run Logic.I (N.le_0_l _) Init).
Qed.

Theorem returned_message_heap_floor {F}(s t:state 64 F) out:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) ->
w2n out<=scratchStart ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord out)),t) ->
pointer_property(above_floor(w2n out+96))t.
Proof.
intros C Heap Limit Run.
rewrite(proj1 wrapper_allocation) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & u & fin & Args & Look & Alloc & Tail & ->).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as (bytes & Vals & Arg & ->).
change(Some[ValWord(n2w 96:word 64)]=Some vs) in Args;rewrite Vals in Args;injection Args as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) u (n2w 96) val C Arg Alloc)
as (base & At & Fits & Hi & -> & _ & Changed).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Heap in At;injection At as Eq;subst base.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Entry:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
assert(Above:pointer_property(above_floor(w2n out+96))entry).
{ unfold pointer_property,above_floor,entry;cbn [set_locals set_var globals];rewrite Changed,FLOOKUP_UPDATE.
exists(heap_next out(n2w 96));split;[reflexivity|].
apply Fits in Limit;exact(conj Limit Hi). }
exact(returned_output_suffix_floor entry fin (ValWord out) (w2n out+96) Entry Above Tail).
Qed.

Import Qz5fa Qz316 Qz330 Qz5d5 Qze1 Qz18.
Import alignment.
End Qz5fb.

Module Qz5fc.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz81 Qze1 Qz1 Qz32b Qz330 Qz316 Qz32c Qz1e Qz331 Qz42.
Local Opaque evaluate guest_table.

Example system_frame_pair_exact:system_frame_pair=restore_pair system_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_copy_is_not_pair:system_return_copy<>system_frame_pair.
Proof. vm_compute;discriminate. Qed.
Example system_copy_keeps_out:framed (strlit "out") system_return_copy=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reached_system_retention {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(scratch_restore system_pair)s ->
exists before,reached Qz1e.entry_call start system_return_copy before /\
reached Qz1e.entry_call start system_copy_then_pair before /\
evaluate(system_return_copy,before)=(None,s) /\
FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals before)(strlit "out").
Proof.
intros C At;destruct system_pair_ancestry as [Pair Copy].
destruct(recover_sole_parent _ _ _ _ _ Pair C At eq_refl) as (u & PairAt & Edge).
rewrite system_frame_pair_exact in Edge;unfold restore_pair in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge) as [[_ ->]|[Bad _]];[|discriminate Bad].
destruct(recover_sole_parent _ _ _ _ _ Copy C PairAt eq_refl) as(v & AtCopy & Move).
rewrite system_copy_pair_shape in Move.
destruct(seq_child_cases _ _ _ _ _ Move) as [[Eq _]|[_ Run]].
- exfalso;apply system_copy_is_not_pair;symmetry;exact Eq.
- exists v;split.
+ rewrite system_copy_pair_shape in AtCopy;eapply reached_child;[exact AtCopy|apply seq_left_run].
+ split;[exact AtCopy|split;[exact Run|exact(framed_sound _ _ system_copy_keeps_out _ _ _ Run Logic.I)]].
Qed.
End Qz5fc.

Module Qz5fd.
Import Base Classical.
Import string.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz81 Qz18 Qzfd Qz3ed Qzf0 Qz9d Qz16a Qz331 Qz40 Qz4f Qz67 Qz4a Qz8c Qz8f Qz1c Qz50 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition retention_len:=Var Local(strlit "system_ret_n"):exp 64.
Definition retention_dst:=Var Local(strlit "system_ret"):exp 64.
Definition retention_output off:=Op Add[Var Local(strlit "out");panLang.Const(n2w off)]:exp 64.
Definition retention_copy_call:=panLang.Call(Some(None,None))(strlit "memcpy")
[retention_dst;panLang.Load One(retention_output 40);retention_len].
Definition retention_store:=Store(retention_output 40)retention_dst.
Definition retention_positive:=DecCall(strlit "system_ret")One(strlit "alloc")
[Op Add[retention_len;panLang.Const(n2w 8)]] (Seq retention_copy_call retention_store).
Example retention_checked:system_return_copy=
If(Cmp asm.Lower (panLang.Const(n2w 0))retention_len) retention_positive panLang.Skip.
Proof. vm_compute;reflexivity. Qed.

Lemma lookup_copy_parameters (table:fmap funname (list(varname*shape)*(prog 64*shape))) params body rt f (dst:word 64)(src:panSem.v 64)(len:word 64) ls sh p:
FLOOKUP table f=Some(params,(body,rt)) ->
lookup_code table f [ValWord dst;src;ValWord len]=Some(p,(ls,sh)) ->
p=body /\ls=FUPDATE_LIST FEMPTY (List.combine (List.map fst params)[ValWord dst;src;ValWord len]).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|discriminate].
intros [= <- <- _];split;reflexivity.
Qed.

Example installed_retention_memcpy:
FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma completed_copy_discard {F} dst_exp src_exp len_exp (s t:state 64 F) dst len:
mapped s ->eval s dst_exp=Some(ValWord dst) ->eval s len_exp=Some(ValWord len) ->
w2n dst<=scratchStart ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[dst_exp;src_exp;len_exp],s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(w2n len) /\locals t=locals s.
Proof.
intros M D N Size Run;pose proof(proj1 M) as C.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
cbn [OPT_MMAP] in Args;rewrite D,N in Args;destruct(eval s src_exp) as [src|];[injection Args as <-|discriminate].
rewrite C in Look.
destruct(lookup_copy_parameters _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look) as [-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Dst:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:has_word entry(strlit "n")len) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(ME:mapped entry) by exact M.
assert(Fit:copy_frontier dst+32<dimword 64).
{ assert(Hi:scratchStart<=heapEnd+31) by(vm_compute;discriminate || reflexivity).
assert(Max:copy_frontier dst<=heapEnd+31) by(unfold copy_frontier;apply N.max_lub;lia).
assert(Cap:heapEnd+63<dimword 64) by(vm_compute;reflexivity).
lia. }
pose proof(completed_memcpy_length entry z dst len val ME Dst Len ltac:(lia) Call) as End.
split;[|reflexivity];change(unchanged_around_bytes entry z(w2n dst)(w2n len)).
apply(copied_range entry z dst (w2n len) val Dst);[rewrite n2w_w2n;exact Len|lia|lia|exact Call].
Qed.

Import Qz2ef.
Theorem system_retention_protects_marks {F}(s t:state 64 F) out hp:
mapped s ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n out+96<=w2n hp ->w2n hp<=scratchStart ->
evaluate(system_return_copy,s)=(None,t) ->
forall off,off=80 \/off=88 ->gas_cell t out off=gas_cell s out off.
Proof.
intros M Out Heap Before High Run off Off.
rewrite retention_checked,evaluate_eqn in Run;cbn [evaluate_body eval] in Run.
destruct(eval s retention_len) as [[[len]| | ]|] eqn:Len;try discriminate Run.
cbn [ValWord] in Run;destruct(negb _) eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. }
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Alloc & Rest & ->).
pose proof(proj1 M) as Code.
rewrite Code in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as (bytes & _ & Arg & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as CZ.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z bytes val Code Arg Alloc)
as (dst & H & Fits & Bound & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst)) in H;rewrite Heap in H;injection H as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st) in * end.
destruct(seq_done _ _ _ _ Rest) as (mid & Copy & Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Alloc);exact M. }
assert(Dst:eval copy_start retention_dst=Some(ValWord hp)).
{ unfold copy_start;cbn [retention_dst eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start retention_len=Some(ValWord len)).
{ unfold copy_start;cbn [retention_len eval lookup_kvar set_var set_locals locals] in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(completed_copy_discard retention_dst _ retention_len copy_start mid hp len Mcopy Dst Ln High Copy)
as (Outside & Loc).
assert(OutM:has_word mid(strlit "out")out).
{ unfold has_word;rewrite Loc;unfold copy_start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(retention_output 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold retention_output;exact(increment_eval mid _ _ (n2w 40) OutM). }
assert(Value:eval mid retention_dst=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(stored_word _ _ _ _ _ _ OutAt Value Store) as (_ & _ & Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
unfold gas_cell;change(memory u(out+n2w off)%w=memory s(out+n2w off)%w).
rewrite Other.
- rewrite Outside.
+ unfold copy_start;change(memory z(out+n2w off)%w=memory s(out+n2w off)%w);exact(f_equal (fun m=>m(out+n2w off)%w) Mem).
+ left;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz5fd.

Module Qz5fe.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz32b Qz31f Qz32a Qz5 Qz1e Qz330 Qz316.

Import Qz331.
Definition system_copy_len_site:=immediate_mark system_copy_parent_site.
Definition system_guard_site:=immediate_mark system_copy_len_site.
Definition system_guard_seq_site:=immediate_mark system_guard_site.
Definition system_mark_site:=immediate_mark system_guard_seq_site.
Definition system_len_dec:=List.hd panLang.Skip (guest_sites system_copy_len_site Qz1e.entry_call).
Definition system_mark_guard:=List.hd panLang.Skip (guest_sites system_guard_site Qz1e.entry_call).
Definition system_guard_seq:=List.hd panLang.Skip (guest_sites system_guard_seq_site Qz1e.entry_call).
Definition system_mark_dec:=List.hd panLang.Skip (guest_sites system_mark_site Qz1e.entry_call).

Example system_mark_ancestry:
sole_parent system_copy_parent_site system_len_dec /\
sole_parent system_copy_len_site system_mark_guard /\
sole_parent system_guard_site system_guard_seq /\
sole_parent system_guard_seq_site system_mark_dec.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz5fe.

Module Qz5ff.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz32b Qz31f Qz32a Qz5 Qz1e Qz330 Qz316.

Import Qz331.
Import Qz5fe.

Definition system_incorporate_site:=immediate_mark system_mark_site.
Definition system_out_tail_site:=immediate_mark system_incorporate_site.
Definition system_out_bind_site:=immediate_mark system_out_tail_site.
Definition system_incorporate_then_mark:=List.hd panLang.Skip (guest_sites system_incorporate_site Qz1e.entry_call).
Definition system_out_tail:=List.hd panLang.Skip (guest_sites system_out_tail_site Qz1e.entry_call).
Definition system_out_bind:=List.hd panLang.Skip (guest_sites system_out_bind_site Qz1e.entry_call).

Example system_output_ancestry:
sole_parent system_mark_site system_incorporate_then_mark /\
sole_parent system_incorporate_site system_out_tail /\
sole_parent system_out_tail_site system_out_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition system_incorporate_call:prog 64:=panLang.Call(Some(None,None))(strlit "incorporate_tx_into_block")[].
Example system_incorporate_shape:system_incorporate_then_mark=Seq system_incorporate_call system_mark_dec.
Proof. vm_compute;reflexivity. Qed.
Example system_tail_shape:system_out_tail=Seq panLang.Skip system_incorporate_then_mark.
Proof. vm_compute;reflexivity. Qed.
Example system_binding_shape:
exists args,system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")args system_out_tail.
Proof. eexists;vm_compute;reflexivity. Qed.
End Qz5ff.
