From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0010 ProofBatch0011 ProofBatch0004 ProofBatch0009 ProofBatch0006 ProofBatch0002 ProofBatch0012 ProofBatch0005 ProofBatch0001 ProofBatch0007 ProofBatch0008 ProofBatch0013 ProofBatch0014 ProofBatch0024 ProofBatch0023.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src.list Require extra.

Module Qz500.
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
Lemma free_arm_result {F} (s t:state 64 F) tab free ret :
has_word s (strlit "t") tab -> has_word s (strlit "f") free ->
evaluate(free_arm,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ forall addr,addr<>(tab+n2w 72)%w -> memory t addr=memory s addr.
Proof.
intros T Fv E;destruct(returned_decl _ _ _ _ _ _ _ E) as (nodes & u & _ & Run & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (nf & v & Read & Writes & ->).
destruct(read_one_scalar _ _ _ Read) as (x & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Te:has_word entry (strlit "t") tab /\ has_word entry (strlit "f") free).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Te as (Te & Fe).
assert (N:eval entry (Var Local(strlit "nf"))=Some(Val x)) by (unfold entry;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
pose proof(store_scalar_other _ _ _ _ _ _ (increment_eval _ _ _ (n2w 72) Te) N Put) as Other.
destruct(store_keeps_bindings _ _ _ _ Put) as [L _].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L,Fe in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|exact Other].
Qed.
Lemma allocate_free_node_result {F} (s t:state 64 F) tab free ret :
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 72)%w -> gas_cell s tab 72=panSem.Word free ->
free<>n2w 0 -> evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ forall addr,addr<>(tab+n2w 72)%w -> memory t addr=memory s addr.
Proof.
intros T Dom Cell Nonzero Run;rewrite new_node_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (w & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Dom Cell) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord free) s) in *.
assert (Fv:has_word one (strlit "f") free) by apply bind_same.
assert (G:eval one free_node_test=Some(ValWord(n2w 1))).
{ cbn [free_node_test eval];rewrite Fv;cbn [ValWord word_cmp].
destruct(bool_decide (free=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
destruct(evaluate(free_arm,one)) as [[r|] endst] eqn:E;[injection Body as -> <-|exact(False_ind _ (free_arm_exits _ _ E))].
eapply (free_arm_result one endst tab free ret);[apply bind_other;[discriminate|exact T]|exact Fv|exact E].
Qed.
End Qz500.

Module Qz501.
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
Lemma grow_call_arrays {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_relocated_arrays entry u tab heap cap stride _ C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Import Qz189.
Import Qz500.
End Qz501.

Module Qz502.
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
Import Qz3 Qz4d Qz5 Qz8c Qz1 Qzd4 Qz14e Qz184 Qz159 Qz40 Qz14a.
Open Scope N_scope.
Local Opaque evaluate.


Fixpoint initialize_node (fields:list (N*bool)) : prog 64 :=
match fields with
| [] => panLang.Return (Var Local(strlit "n"))
| (off,use_bit)::rest =>
Seq (Store (node_field_address (strlit "n") (n2w off))
(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))) (initialize_node rest)
end.

Definition internal_fields : list (N*bool) := [(0,false);(8,false);(16,false);(24,true)].



Lemma initialize_node_header {F} fields (s t:state 64 F) tab nodes order cap idx bit ret :
forallb (fun f => fst f <? 32) fields=true ->
array_ranges tab nodes order cap -> w2n idx<=cap ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx -> has_word s (strlit "bit") bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
revert s;induction fields as [|[off use_bit] rest IH];intros s Checked R Id Nodes Ix Bit Run.
- cbn [initialize_node] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;
rewrite Ix in Run;destruct (_<=?_) in Run;[injection Run as <- <-;auto|discriminate Run].
- cbn [forallb fst] in Checked;apply andb_true_iff in Checked as [Small Checked];apply N.ltb_lt in Small.
cbn [initialize_node] in Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Write & Tail).
assert (Off:w2n(n2w off:word 64)<32) by (rewrite w2n_n2w,N.mod_small;[exact Small|change (off<18446744073709551616);lia]).
assert (Fr:header_frame s u tab).
{ destruct use_bit.
- exact (leaf_node_header_store s u tab nodes order idx cap _ (Var Local(strlit "bit")) (panSem.Word bit) R Id Off Nodes Ix Bit Write).
- exact (leaf_node_header_store s u tab nodes order idx cap _ (panLang.Const(n2w 0)) (panSem.Word(n2w 0)) R Id Off Nodes Ix eq_refl Write). }
destruct Fr as (L & D & Header).
destruct (IH u Checked R Id ltac:(unfold has_word;rewrite L;exact Nodes)
ltac:(unfold has_word;rewrite L;exact Ix) ltac:(unfold has_word;rewrite L;exact Bit) Tail) as (Val & Dt & H).
split;[exact Val|split;[congruence|intros j B;rewrite H,Header by exact B;reflexivity]].
Qed.

Definition internal_after_alloc := match function_body guestFn_htab_new_internal with
| DecCall _ _ _ _ p => p | _ => panLang.Skip end.

Theorem internal_after_alloc_header {F} (s t:state 64 F) tab nodes order cap idx bit ret :
array_ranges tab nodes order cap -> w2n idx<=cap -> eval s (table_arg 40)=Some(ValWord nodes) ->
has_word s (strlit "n") idx -> has_word s (strlit "bit") bit ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros R I Nodes Ix Bit Run.
change (evaluate(Dec (strlit "nodes") One (table_arg 40) (initialize_node internal_fields),s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & Read & Body & ->).
rewrite Nodes in Read;injection Read as <-.
eapply (initialize_node_header internal_fields (set_var (strlit "nodes") (ValWord nodes) s) u tab nodes order cap idx bit ret eq_refl R I);[| | |exact Body].
all:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz502.

Module Qz503.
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
Section ReturnsLocal.
Context {F:Type} (key:decname).
Definition returns_local p:=forall (s t:state 64 F) w ret,has_word s key w ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> ret=ValWord w.
Lemma return_local : returns_local (panLang.Return (Var Local key)).
Proof.
intros s t w ret I Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite I in Run;
destruct (_<=?_) in Run;[now injection Run|discriminate Run].
Qed.
Lemma declare_return_local k sh e p : k<>key -> returns_local p -> returns_local (Dec k sh e p).
Proof.
intros Other Tail s t w ret I Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & _ & E & _).
eapply (Tail (set_var k v s) u);[apply bind_other;[congruence|exact I]|exact E].
Qed.
Lemma store_return_local a e p : returns_local p -> returns_local (Seq (Store a e) p).
Proof.
intros Tail s t w ret I Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & E).
eapply (Tail u t);[unfold has_word;rewrite (proj1(store_keeps_bindings _ _ _ _ Put));exact I|exact E].
Qed.
Lemma discard_return_local f args p : returns_local p -> returns_local (Seq (Call (Some(None,None)) f args) p).
Proof.
intros Tail s t w ret I Run.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (Call (Some(None,None)) f args) eq_refl) Run) as (u & C & E).
eapply (Tail u t);[unfold has_word;rewrite (discard_call_locals _ _ _ _ C);exact I|exact E].
Qed.
End ReturnsLocal.
Lemma leaf_after_node_returns_index {F}: @returns_local F (strlit "n") leaf_after_node.
Proof.
let p:=eval cbv [leaf_after_node leaf_copy copy_call leaf_after_copy function_body guestFn_htab_new_leaf panLang.body] in leaf_after_node in change (@returns_local F (strlit "n") p).
repeat first [apply declare_return_local;[discriminate|] |apply store_return_local|apply discard_return_local|apply return_local].
Qed.
End Qz503.

Module Qz504.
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
Import Qz502.
Fixpoint initialized_word (fields:list(N*bool))(nodes idx bit cell:word 64)(old:word_lab 64):word_lab 64:=
match fields with []=>old |(off,use_bit)::tl=>
initialized_word tl nodes idx bit cell
(if decide(cell=node_field_word nodes idx(n2w off)) then Word(if use_bit then bit else n2w 0) else old) end.
Theorem initialize_node_contents {F} fields (s t:state 64 F) nodes idx bit ret:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\forall cell,memory t cell=initialized_word fields nodes idx bit cell(memory s cell).
Proof.
revert s;induction fields as [|[off use_bit] tl IH];intros s Nodes Id Bit Run.
- cbn [initialize_node] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Id in Run;destruct(_<=?_) in Run;[injection Run as <- <-;auto|discriminate Run].
- cbn [initialize_node] in Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Body).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Lu.
assert(V:eval s(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0))) by(destruct use_bit;[exact Bit|reflexivity]).
destruct(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w off) Nodes Id) V Put) as (_ & Written & Other).
destruct(IH u ltac:(unfold has_word;rewrite Lu;exact Nodes) ltac:(unfold has_word;rewrite Lu;exact Id) ltac:(unfold has_word;rewrite Lu;exact Bit) Body) as (Result & Mem).
split;[exact Result|intros cell;rewrite Mem;cbn [initialized_word];destruct(decide _) as [->|D];[rewrite Written|rewrite Other by exact D];reflexivity].
Qed.
Lemma node_offsets_diff nodes idx a b:a<32 ->b<32 ->a<>b ->
node_field_word nodes idx(n2w a)<>node_field_word nodes idx(n2w b).
Proof.
intros A B Diff Eq;unfold node_field_word in Eq;apply (proj1 (WORD_EQ_ADD_LCANCEL _ _ _)) in Eq;apply (proj1 (WORD_EQ_ADD_LCANCEL _ _ _)) in Eq.
apply(f_equal w2n) in Eq;rewrite !w2n_n2w in Eq;change(dimword 64) with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;contradiction.
Qed.
Lemma checked_internal_field nodes idx bit old off:
off=0 \/off=8 \/off=16 \/off=24 ->
initialized_word internal_fields nodes idx bit (node_field_word nodes idx(n2w off)) old=Word(if off=?24 then bit else n2w 0).
Proof.
intros [O|[O|[O|O]]];subst off;cbn [initialized_word internal_fields];
repeat match goal with |-context[decide(?a = ?b)]=>let E:=fresh "Eq" in destruct(decide(a=b)) as [E|E];
first[reflexivity|contradiction|exfalso;eapply node_offsets_diff in E;[exact E|lia|lia|lia]|idtac] end;reflexivity.
Qed.
End Qz504.

Module Qz505.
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

Definition link_indices := map strlit ["ni";"nl";"n";"p"].
Definition link_bindings {F} (s:state 64 F) tab nodes cap :=
has_word s (strlit "t") tab /\ has_word s (strlit "nodes") nodes /\
forall k,List.In k link_indices -> exists i,has_word s k i /\ w2n i<=cap.

Lemma header_outside_nodes tab nodes cap i off field :
nodes_separate tab nodes cap -> w2n i<=cap -> w2n off<32 -> field<88 ->
(tab+n2w field)%w<>node_field_word nodes i off.
Proof.
intros (T & N & D) I O Hfield Eq;apply (f_equal w2n) in Eq;rewrite (bounded_node_field _ _ _ _ N I O) in Eq.
unfold word_add in Eq;rewrite !w2n_n2w in Eq;change (dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
Section LinkEffects.
Variable field:N.
Hypothesis inside:field<88.
Hypothesis keep:field<>56.
Context {F:Type} (tab nodes:word 64) (cap:N) (layout:nodes_separate tab nodes cap).
Definition link_effect (p:prog 64) := forall (s t:state 64 F) r,
link_bindings s tab nodes cap -> evaluate(p,s)=(r,t) ->
(r=None \/ exists v,r=Some(panSem.Return v)) ->
gas_cell t tab field=gas_cell s tab field /\ (r=None -> locals t=locals s).

Lemma link_seq p q : link_effect p -> link_effect q -> link_effect (Seq p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s)) as [[result|] u] eqn:E.
- injection Run as <- <-;exact (P _ _ _ B E Ok).
- destruct(P _ _ _ B E (or_introl eq_refl)) as [Cell L];specialize(L eq_refl).
assert (Bu:link_bindings u tab nodes cap) by (unfold link_bindings,has_word in *;rewrite L;exact B).
destruct(Q _ _ _ Bu Run Ok) as [Cell' L'];split;[congruence|intros H;rewrite (L' H);exact L].
Qed.
Lemma link_if g p q : link_effect p -> link_effect q -> link_effect (If g p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s g) as [[[w]| | ]|];try solve [injection Run as <- <-;split;[reflexivity|discriminate]].
destruct (negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma link_return e : link_effect (panLang.Return e).
Proof.
intros s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s e);[destruct (_<=?_)|];injection Run as <- <-;split;[reflexivity|discriminate|reflexivity|discriminate|reflexivity|discriminate].
Qed.
Lemma link_node_write key off val :
List.In key link_indices -> List.In val link_indices -> w2n off<32 ->
link_effect (Store (node_field_address key off) (Var Local val)).
Proof.
intros Key Val Off s t r [Tab [Base B]] Run Ok.
destruct(B _ Key) as (i & I & Bound);destruct(B _ Val) as (w & W & _).
destruct Ok as [->|(v & ->)].
- split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))].
unfold gas_cell;eapply (store_scalar_other s t _ (Var Local val) _ (panSem.Word w));[exact(node_field_eval s key nodes i off Base I)|exact W|exact Run|].
pose proof(header_outside_nodes _ _ _ _ _ _ layout Bound Off inside);congruence.
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (node_field_eval _ _ _ _ _ Base I) in Run;cbn [eval] in Run;rewrite W in Run;
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
Qed.
Lemma link_root_write : link_effect (Store (Qz1.increment (strlit "t") (n2w 56)) (Var Local(strlit "ni"))).
Proof.
intros s t r [T [Base B]] Run Ok;destruct(B (strlit "ni") ltac:(cbn;auto)) as (w & W & _).
destruct Ok as [->|(v & ->)].
- split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))].
unfold gas_cell;eapply (store_scalar_other s t _ (Var Local(strlit "ni")) _ (panSem.Word w));
[exact(increment_eval s _ tab (n2w 56) T)|exact W|exact Run|].
intro E;apply offset_equal in E;[congruence|change (dimword 64) with 18446744073709551616;lia|change (dimword 64) with 18446744073709551616;lia].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (increment_eval s _ tab (n2w 56) T) in Run;cbn [eval] in Run;rewrite W in Run;
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
Qed.
Definition relink_fields := match insertion_relink with Seq _ p=>p|_=>panLang.Skip end.
Lemma relink_fields_checked : link_effect relink_fields.
Proof.
let p:=eval cbv [relink_fields insertion_relink insertion_internal insertion_allocations site function_body guestFn_htab_set panLang.body] in relink_fields in change (link_effect p).
repeat first [apply link_seq |apply link_if |apply link_return |exact link_root_write |
lazymatch goal with |- link_effect (Store (Op Add [ _ ;Panop Mul [Var Local ?k;_];panLang.Const ?o]) (Var Local ?v)) =>
exact(link_node_write k o v ltac:(cbn;intuition) ltac:(cbn;intuition) ltac:(reflexivity)) end].
Qed.
End LinkEffects.

Theorem relink_table_field {F} (s t:state 64 F) tab nodes order cap pos field ret :
field<88 -> field<>56 ->
array_ranges tab nodes order cap -> has_word s (strlit "t") tab ->
eval s (table_arg 40)=Some(ValWord nodes) -> leaf_table_slot s tab field pos ->
(forall k,List.In k link_indices -> exists i,has_word s k i /\ w2n i<=cap) ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) -> leaf_table_slot t tab field pos.
Proof.
intros Inside Keep [Low [Room Limit]] T Read [D P] Ind Run.
change (evaluate(Seq (Assign Local(strlit "nodes") (table_arg 40)) relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct (is_valid_value _ _ _ _) in Run;try discriminate Run.
lazymatch type of Run with evaluate(_,?u)=_=>set (mid:=u) in * end.
assert (B:link_bindings mid tab nodes cap).
{ split;[apply bind_other;[discriminate|exact T]|split;[apply bind_same|]].
intros k InK;destruct (Ind k InK) as (i & I & Bound);exists i;split;[|exact Bound].
apply bind_other;[intro Eq;subst k;cbn in InK;intuition discriminate|exact I]. }
assert (Sep:nodes_separate tab nodes cap) by (unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
destruct(relink_fields_checked field Inside Keep tab nodes cap Sep mid t _ B Run (or_intror (ex_intro _ ret eq_refl))) as [Same _].
split;[rewrite (proj1(evaluate_invariants _ _ _ _ Run));exact D|rewrite Same;exact P].
Qed.
End Qz505.

Module Qz506.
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
Import Qz503 Qz151.
Import Qz504 Qz505.
Theorem leaf_mark_footprint {F} (s t:state 64 F) tab nodes idx bytes pos order ret :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
forall q,q<>tag ->q<>ordinal ->q<>(tab+n2w 24)%w ->memory t q=memory s q.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite leaf_mark_shape in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w 24) B I) Bits Mark) as (Mapped & Tag & Other).
destruct (store_keeps_bindings _ _ _ _ Mark) as (Lu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Mark)) as Du.
assert (Tab:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at _ _ _ _ Tab);[rewrite Du;exact Dom|unfold gas_cell;rewrite Other by exact Sep0;exact Old]. }
assert (Pu:has_word u (strlit "pos") pos) by (unfold has_word;rewrite Lu;exact P).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (stored_word _ _ _ (Var Local(strlit "n")) _ _ (order_address_eval _ _ _ Ord Pu) Iu Index) as (_ & At & NotAt).
destruct (store_keeps_bindings _ _ _ _ Index) as (Lv & _).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tab).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv;exact Pu).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & New & NotCount).
destruct (store_keeps_bindings _ _ _ _ Count) as (Lz & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Lz,Lv,Lu,I in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
intros q A B' C;change(memory z q=memory s q);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.
Lemma marked_position_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
node_link s nodes idx 16 pos -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
node_link t nodes idx 16 pos.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
unfold node_link;rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 16) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(w2n(n2w 16:word 64)) with 16 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 16));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
End Qz506.

Module Qz507.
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
Theorem leaf_copy_final_fields {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes idx 24 (bytes*n2w 8)%w /\ memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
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
assert(Fields:ret=ValWord idx /\ valid_field fin nodes idx 24 (bytes*n2w 8)%w /\
memory fin (order_slot order pos)=panSem.Word idx /\ gas_cell fin tab 24=panSem.Word(pos+n2w 1)%w).
{ eapply (marked_leaf_in_arrays endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;
try exact(proj1 OrdE);try exact(proj2 OrdE);unfold has_word;rewrite Le;
first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
split;[exact(proj1(proj2 Fields))|split;[exact(proj1(proj2(proj2 Fields)))|]].
change(node_link fin nodes idx 16 pos).
eapply(marked_position_survives endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
exact(proj1(proj2(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16))).
Qed.
Theorem constructed_leaf_fields {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes idx 24 ((n2w size)*n2w 8)%w /\ memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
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
exact (leaf_copy_final_fields u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.
Import Qz500 Qz16b.
End Qz507.

Module Qz508.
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

Definition heap_node_limit:N:=(w2n heap_limit-88)/40-1.
Example reflected_heap_node_limit:heap_node_limit=73819747.
Proof. vm_compute;reflexivity. Qed.
Lemma table_array_capacity tab nodes order cap:array_ranges tab nodes order cap ->cap<=heap_node_limit.
Proof.
intros (Header & Nodes & Order);change(w2n order+(cap+1)*8<=2952790016) in Order;rewrite reflected_heap_node_limit;lia.
Qed.
End Qz508.

Module Qz509.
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
Import Qz503 Qz151.
Import Qz507 Qz508.
Definition singleton_table {F} (t:state 64 F) tab pos size cap (idx:word 64) :=
exists nodes order capacity,cap<=capacity /\ capacity<=heap_node_limit /\ w2n idx<=capacity /\
array_ranges tab nodes order capacity /\ leaf_table_slot t tab 24 (pos+n2w 1)%w /\
leaf_table_slot t tab 40 nodes /\ leaf_table_slot t tab 48 order /\ leaf_table_slot t tab 56 idx /\
memory t (order_slot order pos)=panSem.Word idx /\
ordered_nodes t nodes (n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)).

Lemma publish_allocated_leaf {F} (s t:state 64 F) tab idx nodes order pos size cap capacity ret:
cap<=capacity -> array_ranges tab nodes order capacity -> w2n idx<=capacity -> w2n pos<=capacity ->
has_word s (strlit "t") tab -> has_word s (strlit "nl") idx ->
leaf_table_slot s tab 24 (pos+n2w 1)%w -> leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 48 order ->
valid_field s nodes idx 24 (n2w(size*8)) -> memory s (order_slot order pos)=panSem.Word idx ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) -> singleton_table t tab pos size cap idx.
Proof.
intros Mon R Bound P T I Count Nodes Ord Tag Entry Run.
pose proof (leaf_allocation_separation _ _ _ _ _ _ R Bound P) as (_ & _ & _ & _ & Apart).
pose proof (publish_singleton _ _ _ _ _ _ _ T I Tag Apart Run) as (_ & Root & Tree).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (Valid & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put)) as Dom.
assert(Keep:forall off val,off<56 -> leaf_table_slot s tab off val ->leaf_table_slot u tab off val).
{ intros off val Small [D Cell];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Other;[exact Cell|]].
intro Eq;apply offset_equal in Eq;[lia|change(dimword 64) with 18446744073709551616;lia|reflexivity]. }
exists nodes,order,capacity;split;[exact Mon|split;[exact(table_array_capacity _ _ _ _ R)|split;[exact Bound|split;[exact R|]]]].
split;[exact(Keep 24 _ ltac:(reflexivity) Count)|split;[exact(Keep 40 _ ltac:(reflexivity) Nodes)|split;[exact(Keep 48 _ ltac:(reflexivity) Ord)|]]].
split;[split;[change(memaddrs u (tab+n2w 56)%w);rewrite Dom;exact Valid|exact Root]|split;[|exact Tree]].
change(memory u (order_slot order pos)=panSem.Word idx);rewrite Other;[exact Entry|];intro Eq;apply (f_equal w2n) in Eq.
destruct R as (Lo & NodeRoom & OrderRoom);change(w2n heap_limit) with 2952790016 in OrderRoom.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;
change(w2n(n2w 8:word 64)) with 8 in Eq;
change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
End Qz509.

Module Qz50a.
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
Lemma heap_bind_exact_next {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,next=heap_next p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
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
End Qz50a.

Module Qz50b.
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
Fixpoint header_stores (fs:list (N*exp 64)) (q:prog 64):=match fs with
| []=>q | (off,e)::tail=>Seq(write_field off e)(header_stores tail q) end.
Fixpoint header_values {F} (s:state 64 F) (fs:list (N*exp 64)) (ws:field_writes):Prop:=
match fs,ws with
| [],[]=>True
| (off,e)::tail,(j,w)::rest=>off=j /\ (forall u:state 64 F,locals u=locals s -> eval u e=Some(ValWord w)) /\ header_values s tail rest
| _,_=>False end.
Import Qz15a Qz50a.
End Qz50b.

Module Qz50c.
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
End Qz50c.

Module Qz50d.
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
Import Qz50c.
Theorem initialized_stride_field {F} (s t:state 64 F) tab keys len stride raw cap ret:
code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> gas_cell t tab 8=panSem.Word stride.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert (Values:Qz15a.header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [Qz15a.header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_range _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
destruct (allocate_arrays_result z last tab nodes cap ret (eq_trans (evaluate_code_invariant _ _ _ _ Put) Cv) Tz Kz Nz ltac:(lia) NodeFit Small Tail)
as (order & -> & Ranges & No & Or & Root & Next & Free & Capacity & Lower).
unfold gas_cell in *;rewrite <-End,Lower by reflexivity;rewrite Old,Mv,Init,read_written_offset;try reflexivity;try solve [repeat constructor];
intro Eq;apply offset_equal in Eq;try reflexivity;discriminate.
Qed.
Theorem constructor_stride_field {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 8=Word(table_stride len).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_exact_next _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End).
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
assert (Result:gas_cell z tab 8=Word(table_stride len)).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (initialized_stride_field _ _ tab keys len (table_stride len) raw (N.max 2 (w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (initialized_stride_field before _ tab keys len (table_stride len) raw (N.max 2 (w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold gas_cell in *;rewrite <-End;exact Result.
Qed.
End Qz50d.

Module Qz50e.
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
Theorem fresh_insert_layout {F} (s:state 64 F) tab size stride cap :
mapped s -> sourceBase<=w2n tab -> w2n tab mod 8=0 ->
fresh_heap_table s tab (n2w size) cap -> gas_cell s tab 8=panSem.Word(n2w stride) ->
size<=stride -> (cap+1)*stride<dimword 64 -> cap+1<dimword 64 ->
exists keys nodes order,insertion_table_layout s tab keys nodes order (n2w 0) size stride cap /\
node_header s tab (n2w 0) (n2w 1) cap stride /\root_known_empty s tab.
Proof.
intros [_ Dom] Low Al (ns & ord & R & Len & Count & Nodes & Ord & Root & Next & Free & Cap & ks & st & Str & Keys & KL & KR) S Width Fit Small.
rewrite S in Str;injection Str as <-.
assert (StrideSmall:stride<dimword 64) by nia.
unfold word_mul in KR;rewrite !w2n_n2w in KR;rewrite (N.mod_small _ _ Small),(N.mod_small _ _ StrideSmall),(N.mod_small _ _ Fit) in KR.
destruct R as (NL & NR & OR).
assert(D:forall off,off<88 -> off mod 8=0 -> memaddrs s (tab+n2w off)%w).
{ intros;rewrite Dom;apply heap_header_mapped;try assumption;lia. }
exists ks,ns,ord;split.
- unfold insertion_table_layout,leaf_table_slot,array_ranges;repeat first [assumption|solve[change(0<=cap);lia]|solve[apply D;reflexivity]|split].
- split;[|exact Root];intros off w [Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;split;try assumption;apply D;reflexivity.
Qed.
Theorem constructor_insert_layout {F} (s t:state 64 F) tab size stride cap ret :
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit -> w2n tab mod 8=0 ->
has_word s(strlit "key_len")(n2w size) ->has_word s(strlit "cap")(n2w cap) ->
2<=cap -> (cap+1)*32<dimword 64 -> table_stride(n2w size)=n2w stride ->
size<=stride -> (cap+1)*stride<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ exists keys nodes order,insertion_table_layout t tab keys nodes order (n2w 0) size stride cap /\
node_header t tab (n2w 0) (n2w 1) cap stride /\ root_known_empty t tab.
Proof.
intros M Hp Low Hi Al K C Min Fit Str Width Space Run.
assert (Cap:N.max 2 (w2n(n2w cap:word 64))=cap) by (rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
assert(Small:(N.max 2 (w2n(n2w cap:word 64))+1)*32<dimword 64) by (rewrite Cap;exact Fit).
destruct(fresh_heap_table_constructor s t tab (n2w size) (n2w cap) ret (proj1 M) Hp Hi K C Small Run) as [R Fresh].
rewrite Cap in Fresh;split;[exact R|].
pose proof(constructor_stride_field s t tab _ _ ret (proj1 M) Hp Hi K C Small Run) as S;rewrite Str in S.
exact(fresh_insert_layout t tab size stride cap (mapped_preserved _ _ _ _ Run M) Low Al Fresh S Width Space ltac:(lia)).
Qed.
End Qz50e.

Module Qz50f.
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
Lemma in_capacity_node_globals {F} (s t:state 64 F) tab next cap ret :
code s=guest_table -> has_word s (strlit "t") tab -> unused_node_header s tab next cap -> w2n next<=w2n cap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) -> globals t=globals s.
Proof.
intros C T Fields Bound Run.
destruct (Fields _ _ (or_introl eq_refl)) as (Df & Mf).
destruct (Fields _ _ (or_intror(or_introl eq_refl))) as (Dn & Mn).
destruct (Fields _ _ (or_intror(or_intror eq_refl))) as (Dc & Mc).
destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
change (eval s (table_arg 72)=Some f) in Read.
rewrite (header_read_at s tab 72 _ T Df Mf) in Read;injection Read as <-.
set (u:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (Tu:has_word u (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Fz:eval u free_node_test=Some(ValWord(n2w 0))).
{ cbn [free_node_test eval];unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply (skipped_guard _ _ _ _ _ _ Fz) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & last2 & Read & Tail & ->).
change (eval u (table_arg 64)=Some v) in Read.
rewrite (header_read_at u tab 64 next Tu Dn Mn) in Read;injection Read as <-.
set (v:=set_var (strlit "next") (ValWord next) u) in *.
assert (Tv:has_word v (strlit "t") tab) by (apply bind_other;[discriminate|exact Tu]).
assert (NoGrow:eval v grow_node_test=Some(ValWord(n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at v tab 80 cap Tv Dc Mc);unfold v;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide (strlit "next"=strlit "next")) as [_|Bad];[|contradiction];cbn [ValWord word_cmp]. rewrite word_lo_w2n;destruct (N.ltb_spec (w2n cap) (w2n next));[lia|reflexivity]. }
apply (skipped_guard _ _ _ _ _ _ NoGrow) in Tail.
exact(globals_check_sound _ copy_globals_env node_finish eq_refl v _ _ C Tail).
Qed.
Lemma finish_leaf_layout {F} (s t:state 64 F) tab leaf free next size stride keys nodes order pos cap value ret :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) -> node_header s tab free next cap stride ->
insertion_table_layout s tab keys nodes order pos size stride cap -> w2n leaf<=cap -> w2n pos<cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord leaf /\ globals t=globals s /\ node_header t tab free next cap stride /\
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
assert(Lp:leaf_array_layout s tab leaf size stride keys nodes order pos cap).
{ assert(Times:w2n leaf*stride<=cap*stride) by (apply N.mul_le_mono_r;exact Ix).
unfold leaf_array_layout;repeat first[assumption|split|lia]. }
destruct(leaf_construction_header_result s t tab leaf size stride keys nodes order pos cap value ret C T I V Lp Run) as (New & Frame).
assert(Keep:forall off w,off+8<=88 -> off<>24 -> leaf_table_slot s tab off w -> leaf_table_slot t tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|rewrite Frame by assumption];assumption. }
split;[exact(leaf_after_node_returns_index s t leaf ret I Run)|split;[exact(globals_check_sound _ copy_globals_env leaf_after_node eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- assert(Succ:w2n(pos+n2w 1)%w=w2n pos+1) by (unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n pos+1<dimword 64);lia]).
unfold insertion_table_layout;repeat first [assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem in_capacity_leaf_layout {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ globals t=globals s /\ node_header t tab (n2w 0) (next+n2w 1)%w cap stride /\
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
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
destruct(finish_leaf_layout pre fin tab next (n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp (bind_same _ _ _) Vp HeadP LayoutP Ix P Tail) as (Id & Gl & Hf & Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End Qz50f.

Module Qz510.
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
Theorem unused_internal_words {F} (s t:state 64 F) tab nodes next cap bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next cap ->w2n next<=w2n cap ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\forall a,memory t a=initialized_word internal_fields nodes next bit a
(if decide(a=(tab+n2w 64)%w) then Word(next+n2w 1)%w else memory s a).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocate_unused_node entry z tab next cap id eq_refl Head Bound Call) as (-> & Count & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w) by(intro Eq;pose proof(proj1(offset_equal tab 40 64 ltac:(reflexivity) ltac:(reflexivity)) Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->);change(eval pre(table_arg 40)=Some v) in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")next) by apply bind_same.
destruct(initialize_node_contents internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init) as (-> & Mem).
split;[reflexivity|intros a];change(memory(last) a=initialized_word internal_fields nodes next bit a (if decide(a=(tab+n2w 64)%w) then Word(next+n2w 1)%w else memory s a));rewrite Mem;change(memory stores a) with (memory z a).
destruct(decide(a=(tab+n2w 64)%w)) as [->|Ne];[unfold gas_cell in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End Qz510.

Module Qz511.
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
Fixpoint scalar_writes (p:prog 64):option(list(exp 64*mlstring)) :=
match p with
|Seq a b|If _ a b=>match scalar_writes a,scalar_writes b with
|Some l,Some h=>Some(l++h)%list|_,_=>None end
|panLang.Store addr (Var Local k)=>Some[(addr,k)]
|panLang.Return _|panLang.Skip=>Some []|_=>None end.

Theorem scalar_writes_sound {F} p:
forall writes,scalar_writes p=Some writes ->forall(s t:state 64 F) r (P:word 64->word 64->Prop),
(forall (u:state 64 F) a k,locals u=locals s ->List.In(a,k) writes ->
exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\P dest w) ->
evaluate(p,s)=(r,t) ->
(forall cell,memory t cell=memory s cell \/exists w,memory t cell=Word w /\ P cell w) /\
(r=None ->locals t=locals s).
Proof.
induction p;cbn [scalar_writes];intros writes Q st fin out P Facts Run;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as <- <-;split;[intro;left;reflexivity|auto].
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as <-.
destruct(Facts st e _ eq_refl (or_introl eq_refl)) as (addr & w & A & W & Allowed).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite A,W in Run.
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _);injection Run as <- <-;split;try(intro;reflexivity).
+ intro cell;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Eq|Diff];[subst;right;exists w;auto|left;reflexivity].
+ intro;left;reflexivity.
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [rr u] eqn:L.
destruct(IHp1 l eq_refl st u rr P ltac:(intros;apply Facts;[assumption|apply List.in_or_app;auto]) L) as (First & Loc).
destruct rr as [v|];[injection Run as <- <-;auto|specialize(Loc eq_refl)].
destruct(IHp2 h eq_refl u fin out P ltac:(intros;apply Facts;[congruence|apply List.in_or_app;auto]) Run) as (Last & More).
split;[intro cell;destruct(Last cell) as [E|W];[rewrite E;apply First|right;exact W]|intro E;rewrite(More E);exact Loc].
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval st e) as [[[w]| | ]|];try(injection Run as <- <-;split;[intro;left;reflexivity|auto]).
destruct(negb _);[apply(IHp1 l eq_refl st fin out P)|apply(IHp2 h eq_refl st fin out P)];try exact Run;
intros;apply Facts;[assumption|apply List.in_or_app;auto|assumption|apply List.in_or_app;auto].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;split;[intro;left;reflexivity|auto|intro;left;reflexivity|auto|intro;left;reflexivity|auto].
all:discriminate.
Qed.
End Qz511.

Module Qz512.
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
Definition relink_write_terms:list(exp 64*mlstring):=[
(node_field_address (strlit "ni")(n2w 0),strlit "p");
(node_field_address (strlit "nl")(n2w 0),strlit "ni");
(node_field_address (strlit "n")(n2w 0),strlit "ni");
(node_field_address (strlit "ni")(n2w 8),strlit "nl");
(node_field_address (strlit "ni")(n2w 16),strlit "n");
(node_field_address (strlit "ni")(n2w 8),strlit "n");
(node_field_address (strlit "ni")(n2w 16),strlit "nl");
(Qz1.increment (strlit "t")(n2w 56),strlit "ni");
(node_field_address (strlit "p")(n2w 8),strlit "ni");
(node_field_address (strlit "p")(n2w 16),strlit "ni")].
Example checked_relink_terms:scalar_writes relink_fields=Some relink_write_terms.
Proof. vm_compute;reflexivity. Qed.

Definition relink_word_pairs (tab nodes ni nl n p:word 64):list(word 64*word 64):=[
(node_field_word nodes ni(n2w 0),p);
(node_field_word nodes nl(n2w 0),ni);
(node_field_word nodes n(n2w 0),ni);
(node_field_word nodes ni(n2w 8),nl);
(node_field_word nodes ni(n2w 16),n);
(node_field_word nodes ni(n2w 8),n);
(node_field_word nodes ni(n2w 16),nl);
((tab+n2w 56)%w,ni);
(node_field_word nodes p(n2w 8),ni);
(node_field_word nodes p(n2w 16),ni)].
Theorem relink_value_footprint {F} (s t:state 64 F) tab nodes ni nl n p r:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(relink_fields,s)=(r,t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(relink_word_pairs tab nodes ni nl n p).
Proof.
intros T Nodes I Leaf Sub Parent Run.
refine(proj1(scalar_writes_sound relink_fields _ checked_relink_terms s t r _ _ Run)).
intros u a k Loc In;unfold relink_write_terms in In;cbn [List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [List.In];tauto]].
Qed.
End Qz512.

Module Qz513.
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
Import Qz507 Qz50f Qz151.
Theorem in_capacity_leaf_fields {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes next 24 (n2w(size*8)) /\ memory t (order_slot order pos)=panSem.Word next /\ node_link t nodes next 16 pos.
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
pose proof(constructed_leaf_fields pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
rewrite word_mul_n2w in Result;exact Result.
Qed.
End Qz513.

Module Qz514.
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
Import Qz503 Qz151.
Import Qz507 Qz508.
Import Qz509 Qz513 Qz50f Qz505.
Definition ready_singleton {F} (t:state 64 F) tab keys nodes order pos idx size stride cap :=
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap /\
node_header t tab (n2w 0) (idx+n2w 1)%w cap stride /\ leaf_table_slot t tab 56 idx /\
ordered_nodes t nodes (n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)) /\
memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
Lemma publish_ready {F} (s t:state 64 F) tab keys nodes order pos idx size stride cap ret :
has_word s(strlit "t")tab -> has_word s(strlit "nl")idx -> w2n idx<=cap -> w2n pos<=cap ->
insertion_table_layout s tab keys nodes order (pos+n2w 1)%w size stride cap ->
node_header s tab (n2w 0) (idx+n2w 1)%w cap stride ->
valid_field s nodes idx 24 (n2w(size*8)) ->memory s(order_slot order pos)=panSem.Word idx -> node_link s nodes idx 16 pos ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
Proof.
intros T I Ix P Layout Head Tag Entry Back Run.
destruct Layout as (R & KL & KR & PC & Width & L & S & K & N & C & O).
destruct(publish_allocated_leaf s t tab idx nodes order pos size cap cap ret ltac:(lia) R Ix P T I C N O Tag Entry Run)
as (ns & ord & capacity & _ & _ & _ & _ & _ & NewN & NewO & Root & Order & Tree).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot u tab off w).
{ intros off w B D [Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold gas_cell;rewrite Other;[exact Old|]].
intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity) ltac:(discriminate) N)) as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity) ltac:(discriminate) O)) as CO.
change (leaf_table_slot u tab 40 ns) in NewN;change (leaf_table_slot u tab 48 ord) in NewO.
destruct NewN as [_ EN];destruct NewO as [_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as <-;injection EO as <-.
split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
assert(Apart:(tab+n2w 56)%w<>node_field_word nodes idx (n2w 16)).
{ apply(header_outside_nodes tab nodes cap idx (n2w 16) 56);[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity]. }
assert(BackU:node_link u nodes idx 16 pos) by (unfold node_link;rewrite Other by congruence;exact Back).
split;[|exact(conj Root (conj Tree (conj Order BackU)))].
intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
Qed.
Lemma first_insert_ready {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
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
destruct(in_capacity_leaf_fields entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Tag & Order & Back).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
destruct(publish_ready pre u tab keys nodes order pos idx size stride cap ret ltac:(apply bind_other;[discriminate|exact T]) (bind_same _ _ _) Ix ltac:(lia) Lay H Tag Order Back Tail) as (Out & All).
split;[change(globals u=globals s);rewrite Out;exact G|exact All].
Qed.
End Qz514.

Module Qz515.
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
Theorem empty_table_set_ready {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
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
destruct(first_insert_ready st0 fin tab idx size stride keys nodes order pos cap value ret
(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R) as (Globals & Result).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|exact Result].
Qed.
End Qz515.

Module Qz516.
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
Definition skips_count (tab nodes i:word 64) off:=(tab+n2w 24)%w<>node_field_word nodes i(n2w off).
Lemma node_scalar_skips {F} (entry:state 64 F) tab nodes key i off src v:
skips_count tab nodes i off ->has_word entry(strlit "nodes")nodes ->has_word entry key i ->has_word entry src v ->
keeps_count entry tab (panLang.Store(node_field_address key(n2w off))(Var Local src)).
Proof.
intros Diff Nodes Index Value s t Loc Put;split;[exact(eq_trans(proj1(store_keeps_bindings _ _ _ _ Put))Loc)|].
assert(N:has_word s(strlit "nodes")nodes) by(unfold has_word;rewrite Loc;exact Nodes).
assert(K:has_word s key i) by(unfold has_word;rewrite Loc;exact Index).
assert(V:eval s(Var Local src)=Some(ValWord v)) by(cbn [eval];rewrite Loc;exact Value).
destruct(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ _ N K) V Put) as (_ & _ & Other).
apply Other;exact Diff.
Qed.
Lemma node_copy_skips {F} (entry:state 64 F) tab nodes key i off p:
skips_count tab nodes i off ->has_word entry(strlit "nodes")nodes ->has_word entry key i ->
keeps_count entry tab (panLang.Store(node_field_address key(n2w off))(panLang.Load One p)).
Proof.
intros Diff Nodes Index s t Loc Put;split;[exact(eq_trans(proj1(store_keeps_bindings _ _ _ _ Put))Loc)|].
unfold gas_cell;eapply copy_slot_other;[apply(node_field_eval s key nodes i);unfold has_word;rewrite Loc;assumption|exact Put|exact Diff].
Qed.
Definition skips_repair tab nodes p g sibling:=
skips_count tab nodes sibling 0 /\skips_count tab nodes g 8 /\skips_count tab nodes g 16 /\skips_count tab nodes p 0.
Lemma repair_writes_skip {F} (entry:state 64 F) tab nodes p g sibling:
skips_repair tab nodes p g sibling ->
has_word entry(strlit "nodes")nodes ->has_word entry(strlit "t")tab ->
has_word entry(strlit "p")p ->has_word entry(strlit "g")g ->has_word entry(strlit "s")sibling ->
keeps_count entry tab repair_writes.
Proof.
intros (S & G8 & G16 & P) Nodes T Parent Grand Sibling.
apply keep_seq;[eapply node_scalar_skips;[exact S|exact Nodes|exact Sibling|exact Grand]|].
apply keep_seq;[apply keep_if|].
- eapply keep_header;[frame_offsets|exact T|exact Sibling].
- apply keep_if;eapply node_scalar_skips;[exact G8|exact Nodes|exact Grand|exact Sibling|exact G16|exact Nodes|exact Grand|exact Sibling].
- apply keep_seq;[eapply node_copy_skips;[exact P|exact Nodes|exact Parent]|].
eapply keep_header;[frame_offsets|exact T|exact Parent].
Qed.
End Qz516.

Module Qz517.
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
Import Qz516.
Theorem repair_skips_count {F} (s t:state 64 F) tab nodes leaf p g left right :
skips_repair tab nodes p g (if bool_decide(left=leaf) then right else left) ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
evaluate(nonroot_repair,s)=(None,t) -> gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Safe T B L Mp Mg Ml Mr E.
destruct (repair_reads _ _ _ _ _ _ _ B L Mp Mg Ml E) as (z & R & Mz).
set (pre:=sibling_entry s p g left) in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct (evaluate(choose_sibling,pre)) as [[r|] u] eqn:U in R;[discriminate R|].
assert (B0:has_word pre (strlit "nodes") nodes) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact B).
assert (T0:has_word pre (strlit "t") tab) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact T).
assert (L0:has_word pre (strlit "leaf") leaf) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact L).
assert (P0:has_word pre (strlit "p") p) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);apply bind_same).
assert (G0:has_word pre (strlit "g") g) by (unfold pre,sibling_entry;apply bind_other;[discriminate|apply bind_same]).
assert (S0:has_word pre (strlit "s") left) by apply bind_same.
pose proof (sibling_choice _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U) as ->.
destruct (bool_decide(left=leaf)).
- set (new:=set_var (strlit "s") (ValWord right) pre) in R.
assert (C:keeps_count new tab repair_writes).
{ apply (repair_writes_skip _ _ _ _ _ _ Safe);try (apply bind_other;[discriminate|assumption]);apply bind_same. }
destruct (C _ _ eq_refl R) as [_ Z];unfold gas_cell in *;rewrite <-Mz;exact Z.
- destruct (repair_writes_skip _ _ _ _ _ _ Safe B0 T0 P0 G0 S0 _ _ eq_refl R) as [_ Z].
unfold gas_cell in *;rewrite <-Mz;exact Z.
Qed.
Theorem release_skips_count {F} (s t:state 64 F) tab nodes leaf p g left right test val :
skips_count tab nodes leaf 0 ->skips_repair tab nodes p g (if bool_decide(left=leaf) then right else left) ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
eval s root_test=Some(ValWord test) -> negb(bool_decide(test=n2w 0))=false ->
evaluate(delete_links,s)=(Some(panSem.Return val),t) -> gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Leaf Safe T B L Mp Mg Ml Mr Guard No E.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite Guard in E;cbn [ValWord] in E;rewrite No in E.
destruct (evaluate(nonroot_repair,s)) as [[r|] u] eqn:Rep in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound nonroot_repair eq_refl _ _ _ Rep)). }
pose proof (repair_skips_count _ _ _ _ _ _ _ _ _ Safe T B L Mp Mg Ml Mr Rep) as Count.
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (framed_sound (strlit "t") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact T).
assert (Lu:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite (framed_sound (strlit "leaf") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact L).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite (framed_sound (strlit "nodes") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact B).
unfold gas_cell;rewrite (release_leaf_memory _ _ _ _ _ _ Tu Lu (node_field_eval u _ _ _ (n2w 0) Bu Lu) E).
- exact Count.
- exact Leaf.
- frame_offsets.
Qed.
End Qz517.

Module Qz518.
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
Import Qz516 Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Lemma test_current_root {F} (s:state 64 F) tab idx:
has_word s(strlit "t")tab -> has_word s(strlit "leaf")idx ->leaf_table_slot s tab 56 idx ->
eval s root_test=Some(ValWord(n2w 1)).
Proof.
intros T I [D R];change(eval s (Cmp Equal (Var Local(strlit "leaf")) (table_arg 56))=Some(ValWord(n2w 1))).
cbn [eval];rewrite I,(header_read_at s tab 56 idx T D R);cbn [ValWord word_cmp].
assert(Same:bool_decide(idx=idx)=true) by (apply bool_decide_spec;reflexivity);rewrite Same;reflexivity.
Qed.

Theorem release_current_root {F} (s t:state 64 F) tab nodes idx free cap ret:
nodes_separate tab nodes cap ->w2n idx<=cap -> has_word s(strlit "t")tab ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")idx ->
leaf_table_slot s tab 56 idx ->leaf_table_slot s tab 72 free ->
evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 56 (n2w 0) /\ leaf_table_slot t tab 72 idx /\
node_link t nodes idx 0 free /\
(forall addr, addr<>(tab+n2w 56)%w -> addr<>(tab+n2w 72)%w ->addr<>node_field_word nodes idx(n2w 0) ->
memory t addr=memory s addr).
Proof.
intros Sep Ix T B I Root Free Run.
pose proof(test_current_root s tab idx T I Root) as Test.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run;rewrite Test in Run.
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(evaluate(panLang.Store (increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)),s)) as [[r|] u] eqn:Clear in Run.
{ injection Run as -> ->;exfalso;exact(falls_through_sound (panLang.Store (increment(strlit "t")(n2w 56))(panLang.Const(n2w 0))) eq_refl _ _ _ Clear). }
destruct(stored_word s u _ (panLang.Const(n2w 0)) _ (n2w 0) (increment_eval s _ _ (n2w 56) T) eq_refl Clear) as (_ & RootU & OtherU).
destruct(return_after_store _ _ _ _ _ _ Run) as (v & Chain & Tail).
pose proof(proj1(store_keeps_bindings _ _ _ _ Clear)) as Lu.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu;exact T).
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite Lu;exact B).
assert(Iu:has_word u(strlit "leaf")idx) by(unfold has_word;rewrite Lu;exact I).
assert(Du:memaddrs u=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Clear)).
assert(Fu:eval u (table_arg 72)=Some(ValWord free)).
{ apply(header_read_at u tab 72 free Tu);[rewrite Du;exact(proj1 Free)|unfold gas_cell;rewrite OtherU;[exact(proj2 Free)|frame_offsets]]. }
destruct(stored_word _ _ _ _ _ _ (node_field_eval u _ _ _ (n2w 0) Bu Iu) Fu Chain) as (_ & Link & OtherV).
pose proof(proj1(store_keeps_bindings _ _ _ _ Chain)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Iv:has_word v(strlit "leaf")idx) by(unfold has_word;rewrite Lv;exact Iu).
destruct(return_after_store _ _ _ _ _ _ Tail) as (z & Head & End).
destruct(stored_word v z _ (Var Local(strlit "leaf")) _ _ (increment_eval v _ _ (n2w 72) Tv) Iv Head) as (_ & New & OtherZ).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Dom:memaddrs z=memaddrs u) by (rewrite(proj1(evaluate_invariants _ _ _ _ Head)),(proj1(evaluate_invariants _ _ _ _ Chain));reflexivity).
assert(F56:(tab+n2w 56)%w<>node_field_word nodes idx(n2w 0)) by exact(header_outside_nodes tab nodes cap idx (n2w 0) 56 Sep Ix ltac:(reflexivity) ltac:(reflexivity)).
assert(F72:(tab+n2w 72)%w<>node_field_word nodes idx(n2w 0)) by exact(header_outside_nodes tab nodes cap idx (n2w 0) 72 Sep Ix ltac:(reflexivity) ltac:(reflexivity)).
split;[split;[change(memaddrs z (tab+n2w 56)%w);rewrite Dom,Du;exact(proj1 Root)|change(memory z (tab+n2w 56)%w=panSem.Word(n2w 0));rewrite OtherZ,OtherV;[exact RootU|exact F56|frame_offsets]]|].
split;[split;[change(memaddrs z (tab+n2w 72)%w);rewrite Dom,Du;exact(proj1 Free)|exact New]|].
split;[change(memory z (node_field_word nodes idx(n2w 0))=panSem.Word free);rewrite OtherZ by congruence;exact Link|].
intros addr A B' C;change(memory z addr=memory s addr);rewrite OtherZ,OtherV,OtherU by assumption;reflexivity.
Qed.
End Qz518.

Module Qz519.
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
Import Qz516 Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Lemma last_position_skips_shuffle {F} (s:state 64 F) pos :
has_word s(strlit "pos")pos ->has_word s(strlit "count")pos ->
evaluate(count_shuffle,s)=(None,s).
Proof.
intros P C;rewrite evaluate_eqn;cbn [count_shuffle count_stage site function_body guestFn_htab_del panLang.body evaluate_body eval].
rewrite P,C;cbn [ValWord word_cmp].
assert(Same:bool_decide(pos=pos)=true) by (apply bool_decide_spec;reflexivity);rewrite Same.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem remove_last_root {F} (s t:state 64 F) tab nodes idx free cap ret :
nodes_separate tab nodes cap -> w2n idx<=cap ->has_word s(strlit "t")tab ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")idx ->has_word s(strlit "pos")(n2w 0) ->
leaf_table_slot s tab 24 (n2w 1) ->leaf_table_slot s tab 56 idx ->leaf_table_slot s tab 72 free ->
evaluate(count_stage,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (n2w 0) /\ leaf_table_slot t tab 56 (n2w 0) /\
leaf_table_slot t tab 72 idx /\ node_link t nodes idx 0 free /\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w -> a<>node_field_word nodes idx(n2w 0) -> memory t a=memory s a).
Proof.
intros Sep Ix T B I P Count Root Free Run.
pose proof (header_read_at s tab 24 (n2w 1) T (proj1 Count) (proj2 Count)) as Read.
rewrite count_site_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & V & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;change (Some(ValWord(n2w 0))=Some v) in V;injection V as <-.
set(start:=set_var(strlit "count")(ValWord(n2w 0))s) in *.
assert(C:has_word start(strlit "count")(n2w 0)) by apply bind_same.
assert(Ts:has_word start(strlit "t")tab) by (apply bind_other;[discriminate|exact T]).
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(last_position_skips_shuffle start (n2w 0) ltac:(apply bind_other;[discriminate|exact P]) C) in Rest.
destruct(return_after_store _ _ _ _ _ _ Rest) as (u & Put & Repair).
destruct(stored_word start u _ (Var Local(strlit "count")) _ _ (increment_eval _ _ _ (n2w 24) Ts) C Put) as (_ & New & Frame).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as L.
pose proof(proj1(evaluate_invariants _ _ _ _ Put)) as D.
assert(R:leaf_table_slot u tab 56 idx) by (split;[rewrite D;exact(proj1 Root)|unfold gas_cell;rewrite Frame by frame_offsets;exact(proj2 Root)]).
assert(F0:leaf_table_slot u tab 72 free) by (split;[rewrite D;exact(proj1 Free)|unfold gas_cell;rewrite Frame by frame_offsets;exact(proj2 Free)]).
destruct(release_current_root u last tab nodes idx free cap ret Sep Ix ltac:(unfold has_word;rewrite L;exact Ts)
ltac:(unfold has_word;rewrite L;apply bind_other;[discriminate|exact B])
ltac:(unfold has_word;rewrite L;apply bind_other;[discriminate|exact I]) R F0 Repair)
as (Zero & Head & Link & Other).
split;[split;[change(memaddrs last (tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),D;exact(proj1 Count)|]|split;[exact Zero|split;[exact Head|split;[exact Link|]]]].
- change(memory last (tab+n2w 24)%w=panSem.Word(n2w 0));rewrite Other;[exact New|frame_offsets|frame_offsets|exact(count_outside_nodes tab nodes cap idx (n2w 0) Sep Ix ltac:(reflexivity))].
- intros a A B' C' N;change(memory last a=memory s a);rewrite Other,Frame by assumption;reflexivity.
Qed.
End Qz519.

Module Qz51a.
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

Lemma leaf_break_binding {F} (s t:state 64 F) key :
key<>strlit "b" -> evaluate(leaf_body,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t) key=FLOOKUP(locals s) key.
Proof.
intros Diff E.
let p:=eval cbv [leaf_body function_body guestFn_htab_find_leaf panLang.body] in leaf_body in change leaf_body with p in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e) as [v|] end;try discriminate E.
destruct (bool_decide _) in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st) in *;destruct(evaluate(Seq p q,inner)) as [r u] eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in R;cbn [evaluate_body] in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g) as [[[w]| | ]|] in R end;try discriminate R.
destruct(negb _) in R.
- rewrite (evaluate_eqn panLang.Break) in R;injection R as <-.
change (FLOOKUP (res_var (locals inner) (strlit "b",FLOOKUP (locals s) (strlit "b"))) key=FLOOKUP (locals s) key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite (evaluate_eqn panLang.Skip) in R;cbn [evaluate_body] in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ R) end.
Qed.

Lemma leaf_walk_live {F} (s t:state 64 F) nodes bits live tag i :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "keybits") bits -> has_word s (strlit "n") i -> live i ->
evaluate(leaf_loop,s)=(None,t) -> exists leaf,has_word t (strlit "n") leaf /\ live leaf.
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard(strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> exists child,live child /\ has_word u (strlit "n") child /\
ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|exact Live].
Qed.

Import Qz14a Qz18a Qz158 Qz8f Qz4d Qz184.
Theorem lookup_live_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i.
Proof.
intros T [D0 H0] [D40 H40] [D56 H56] O Live E.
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
destruct(leaf_walk_live entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz51a.

Module Qz51b.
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
Import Qz516 Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz519 Qz51a Qz151 Qz54.
Lemma passed_delete_guard {F} g p (s t:state 64 F):
evaluate(Seq(If g (panLang.Return(panLang.Const(n2w 0))) panLang.Skip)p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;
cbn [evaluate_body] in E;destruct (eval s g) as [[[v]| | ]|];try discriminate E;destruct(negb _) in E.
- rewrite(evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.

Theorem singleton_deletion_site {F} (s t:state 64 F) tab nodes root bytes pos:
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes (bytes*n2w 8)%w (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16 pos ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists (entry fin:state 64 F),state_frame entry=state_frame s /\ state_frame fin=state_frame t /\
has_word entry(strlit "t")tab /\has_word entry(strlit "leaf")root /\has_word entry(strlit "nodes")nodes /\
has_word entry(strlit "pos")pos /\evaluate(count_stage,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Pos Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert(Tb:has_word before(strlit "t")tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st) in * end.
destruct(lookup_live_result findst z tab bytes nodes root (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) val eq_refl Len Ns Root Tree eq_refl Call) as (i & -> & ->).
pose proof(leaf_preserves_frame findst z _ Code Call) as F1.
apply passed_delete_guard in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st) in * end.
assert(Tk:has_word keyed(strlit "t")tab) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:has_word keyed(strlit "leaf")root) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ K) as (args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
assert(Ck:code keyed=guest_table) by (change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st) in * end.
pose proof(comparison_preserves_frame cmpentry cmp _ Ck Compare) as F2.
apply passed_delete_guard in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st) in * end.
assert(Fr:state_frame compared=state_frame s) by (change(state_frame cmp=state_frame s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs compared=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Tc:has_word compared(strlit "t")tab) by (apply bind_other;[discriminate|exact Tk]).
assert(Ic:has_word compared(strlit "leaf")root) by (apply bind_other;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & last & Read & More & ->).
change(eval compared (table_arg 40)=Some ptr) in Read.
assert(Ptr:leaf_table_slot compared tab 40 nodes) by (unfold leaf_table_slot,gas_cell;rewrite Mem,Dom;exact Ns).
rewrite(header_read_at _ _ _ _ Tc (proj1 Ptr) (proj2 Ptr)) in Read;injection Read as <-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared) in *.
destruct(returned_decl _ _ _ _ _ _ _ More) as (p & fin & ReadPosition & Final & ->).
assert(Ip:has_word pre(strlit "leaf")root) by (apply bind_other;[discriminate|exact Ic]).
assert(P:node_link pre nodes root 16 pos) by (unfold node_link;change(memory pre) with (memory compared);rewrite Mem;exact Pos).
destruct p as [[w]| | ];[| |];pose proof(loaded_link pre (strlit "leaf") nodes root 16 pos _ (bind_same _ _ _) Ip P ReadPosition) as Eq;try discriminate Eq.
injection Eq as ->.
exists(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Fr|split;[reflexivity|]].
split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Tc]]|split;[apply bind_other;[discriminate|exact Ip]|split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact Final]]]].
Qed.
End Qz51b.

Module Qz51c.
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
Import Qz516 Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz519 Qz51a Qz151 Qz54.
Import Qz51b.
Theorem public_singleton_removed {F} (s t:state 64 F) tab nodes root bytes free cap:
code s=guest_table ->has_word s(strlit "t")tab ->nodes_separate tab nodes cap ->w2n root<=cap ->
leaf_table_slot s tab 0 bytes ->leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
leaf_table_slot s tab 24 (n2w 1) ->leaf_table_slot s tab 72 free ->
ordered_nodes s nodes (bytes*n2w 8)%w (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16 (n2w 0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24 (n2w 0) /\leaf_table_slot t tab 56 (n2w 0) /\leaf_table_slot t tab 72 root /\
node_link t nodes root 0 free /\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w ->a<>node_field_word nodes root(n2w 0) ->memory t a=memory s a).
Proof.
intros Code T Sep Ix Len Ns Root Count Free O Pos Run.
destruct(singleton_deletion_site s t tab nodes root bytes (n2w 0) Code T Len Ns Root O Pos Run)
as (entry & fin & FE & FT & Te & Le & Ne & Pe & Stage).
pose proof(f_equal (@memory 64 F) FE:memory entry=memory s) as ME.
pose proof(f_equal (@memaddrs 64 F) FE:memaddrs entry=memaddrs s) as DE.
pose proof(f_equal (@memory 64 F) FT:memory fin=memory t) as MT.
pose proof(f_equal (@memaddrs 64 F) FT:memaddrs fin=memaddrs t) as DT.
assert(At:forall off w,leaf_table_slot s tab off w -> leaf_table_slot entry tab off w)
by(unfold leaf_table_slot,gas_cell;intros;rewrite ME,DE;assumption).
pose proof(remove_last_root entry fin tab nodes root free cap _ Sep Ix Te Ne Le Pe
(At _ _ Count) (At _ _ Root) (At _ _ Free) Stage) as Removed.
unfold leaf_table_slot,node_link,gas_cell in *;rewrite MT,DT,ME in Removed;exact Removed.
Qed.
End Qz51c.

Module Qz51d.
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
Import Qz516 Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz153 Qz519.
Definition order_index_expr key:exp 64:=Op Add [Var Local(strlit "order");Panop Mul [Var Local key;panLang.Const(n2w 8)]].
Lemma order_index_eval {F} (s:state 64 F) order key i:
has_word s(strlit "order")order ->has_word s key i ->
eval s(order_index_expr key)=Some(ValWord(order_slot order i)).
Proof.
intros O I;cbn [order_index_expr eval extra.OPT_MMAP];rewrite O,I;
change(Some(ValWord(order+((i*n2w 8)+n2w 0))%w)=Some(ValWord(order_slot order i)));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition shuffle_updates:=match count_shuffle with If _ (Dec _ _ _ (Dec _ _ _ p)) _=>p|_=>panLang.Skip end.
Definition shuffle_moved:=Dec (strlit "moved") One (panLang.Load One (order_index_expr (strlit "count"))) shuffle_updates.
Definition shuffle_arm:=Dec (strlit "order") One (table_arg 48) shuffle_moved.
Lemma shuffle_shape:count_shuffle=If (Cmp NotEqual (Var Local(strlit "pos"))(Var Local(strlit "count"))) shuffle_arm panLang.Skip.
Proof. reflexivity. Qed.

Lemma shuffle_table_words {F} (s t:state 64 F) tab nodes order pos last moved:
has_word s(strlit "t")tab -> has_word s(strlit "nodes")nodes -> has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->leaf_table_slot s tab 48 order ->
memory s(order_slot order last)=panSem.Word moved ->
evaluate(count_shuffle,s)=(None,t) ->
forall addr,(addr<>order_slot order pos ->addr<>node_field_word nodes moved(n2w 16) ->memory t addr=memory s addr) /\
(memory t addr=memory s addr \/memory t addr=panSem.Word pos \/memory t addr=panSem.Word moved).
Proof.
intros T B P C [D Ord] Old Run cell.
destruct(decide(pos=last)) as [->|Ne].
{ rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-;auto. }
rewrite shuffle_shape,evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite P,C in Run;cbn [ValWord word_cmp] in Run.
destruct(bool_decide(pos=last)) eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(shuffle_arm,s)=(None,t)) in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (ptr & fin & Read & Next & ->).
change(eval s(table_arg 48)=Some ptr) in Read;rewrite(header_read_at _ _ _ _ T D Ord) in Read;injection Read as <-.
set(one:=set_var(strlit "order")(ValWord order)s) in *.
destruct(normal_decl _ _ _ _ _ _ Next) as (v & out & Read & Stores & ->).
assert(Co:has_word one(strlit "count")last) by(apply bind_other;[discriminate|exact C]).
change(eval one (panLang.Load One(order_index_expr(strlit "count")))=Some v) in Read.
cbn [eval] in Read;rewrite(order_index_eval one order _ last (bind_same _ _ _) Co) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;try discriminate Read.
change(memory one) with (memory s) in Read;rewrite Old in Read;injection Read as <-.
set(two:=set_var(strlit "moved")(ValWord moved)one) in *.
assert(O:has_word two(strlit "order")order) by(apply bind_other;[discriminate|apply bind_same]).
assert(P2:has_word two(strlit "pos")pos) by(repeat (apply bind_other;[discriminate|]);exact P).
assert(B2:has_word two(strlit "nodes")nodes) by(repeat (apply bind_other;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn [shuffle_updates count_shuffle count_stage site function_body guestFn_htab_del panLang.body evaluate_body] in Stores;rewrite fix_clock_evaluate in Stores.
change (set_var(strlit "moved")(Val(Word moved))one) with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two)) as [[rr|] u] eqn:First in Stores end;try discriminate Stores.
destruct(stored_word two u _ (Var Local(strlit "moved")) _ _ (order_index_eval two order _ pos O P2) (bind_same _ _ _) First) as (_ & Written & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as L.
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite L;exact B2).
assert(Mu:has_word u(strlit "moved")moved) by(unfold has_word;rewrite L;exact(bind_same one _ _)).
assert(Pu:has_word u(strlit "pos")pos) by(unfold has_word;rewrite L;exact P2).
destruct(stored_word u out _ (Var Local(strlit "pos")) _ _ (node_field_eval u _ _ _ (n2w 16) Bu Mu) Pu Stores) as (_ & Second & Frame).
split;[intros A B';change(memory out cell=memory s cell);rewrite Frame,Rest by assumption;reflexivity|].
change(memory out cell=memory s cell \/memory out cell=Word pos \/memory out cell=Word moved).
destruct(decide(cell=node_field_word nodes moved(n2w 16))) as [->|Other];[auto|rewrite Frame by exact Other].
destruct(decide(cell=order_slot order pos)) as [->|Diff];[auto|rewrite Rest by exact Diff;left;reflexivity].
Qed.
End Qz51d.

Module Qz51e.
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
Import Qz516 Qz517.
Definition node_word {F} (s:state 64 F) nodes i off:word 64:=
match memory s(node_field_word nodes i(n2w off)) with Word w=>w end.
Lemma node_word_link {F} (s:state 64 F) nodes i off:
node_link s nodes i off (node_word s nodes i off).
Proof. unfold node_link,node_word;destruct(memory s _);reflexivity. Qed.
Definition check_skips (tab nodes i:word 64) off:=bool_decide((tab+n2w 24)%w<>node_field_word nodes i(n2w off)).
Definition check_repair {F} (s:state 64 F) tab nodes leaf (test:word 64):bool:=
check_skips tab nodes leaf 0 &&
(negb(bool_decide(test=n2w 0)) ||
let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in
let l:=node_word s nodes p 8 in let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
check_skips tab nodes sib 0 && check_skips tab nodes g 8 && check_skips tab nodes g 16 && check_skips tab nodes p 0).
Lemma check_repair_sound {F} (s t:state 64 F) tab nodes leaf test v:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord test) ->check_repair s tab nodes leaf test=true ->
evaluate(delete_links,s)=(Some(panSem.Return v),t) ->gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros T B L G Safe Run;unfold check_repair in Safe;apply Bool.andb_true_iff in Safe as [Leaf Other].
unfold check_skips in Leaf;apply bool_decide_spec in Leaf.
destruct(negb(bool_decide(test=n2w 0))) eqn:D.
- exact(root_repair_count s t tab leaf _ test v T L (node_field_eval s _ _ _ (n2w 0) B L) Leaf G D Run).
- cbn [orb] in Other.
eapply release_skips_count;[exact Leaf| |exact T|exact B|exact L|apply node_word_link|apply node_word_link|apply node_word_link|apply node_word_link|exact G|exact D|exact Run].
repeat rewrite Bool.andb_true_iff in Other;unfold check_skips in Other;repeat rewrite bool_decide_spec in Other.
unfold skips_repair;tauto.
Qed.
End Qz51e.

Module Qz51f.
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
Import Qz51e Qz516.
Lemma bounded_skip_check tab nodes cap i off:nodes_separate tab nodes cap ->w2n i<=cap ->off<32 ->
check_skips tab nodes i off=true.
Proof.
intros Sep I O;apply bool_decide_spec;apply(count_outside_nodes tab nodes cap);[exact Sep|exact I|].
rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia].
Qed.
Theorem bounded_links_check {F} (s:state 64 F) tab nodes leaf test cap:
nodes_separate tab nodes cap ->w2n leaf<=cap ->
(test=n2w 0 ->let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in
let l:=node_word s nodes p 8 in let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
w2n p<=cap /\w2n g<=cap /\w2n sib<=cap) ->check_repair s tab nodes leaf test=true.
Proof.
intros Sep Leaf Bounds;unfold check_repair;apply Bool.andb_true_iff;split;[apply(bounded_skip_check _ _ cap);[exact Sep|exact Leaf|lia]|].
destruct(bool_decide(test=n2w 0)) eqn:E;[apply bool_decide_spec in E|reflexivity].
cbn [negb orb];destruct(Bounds E) as (P & G & S).
repeat rewrite Bool.andb_true_iff;repeat split;apply(bounded_skip_check _ _ cap);assumption || lia.
Qed.
End Qz51f.

Module Qz520.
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
Import Qz51e.
Definition repair_choice:=match delete_links with Seq p _=>p|_=>panLang.Skip end.
Lemma successful_repair_inputs {F} (s t:state 64 F) v:evaluate(delete_links,s)=(Some(panSem.Return v),t) ->
exists nodes leaf test,has_word s(strlit "nodes")nodes /\has_word s(strlit "leaf")leaf /\eval s root_test=Some(ValWord test).
Proof.
intros Run;change(evaluate(Seq repair_choice release_leaf,s)=(Some(panSem.Return v),t)) in Run.
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(repair_choice,s)) as [[out|] u] eqn:C in Run.
{ injection Run as -> <-;exfalso;exact(falls_through_sound repair_choice eq_refl _ _ _ C). }
assert(G:exists w,eval s root_test=Some(ValWord w)).
{ change(evaluate(If root_test (panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))nonroot_repair,s)=(None,u)) in C.
rewrite(evaluate_eqn(If _ _ _)) in C;cbn [evaluate_body] in C.
destruct(eval s root_test) as [[[w]| | ]|] eqn:G;try discriminate C;exists w;reflexivity. }
destruct G as [test G];destruct(return_after_store _ _ _ _ _ _ Run) as (x & Store & _).
assert(Inputs:exists nodes leaf,has_word u(strlit "nodes")nodes /\has_word u(strlit "leaf")leaf).
{ change(evaluate(panLang.Store(node_field_address (strlit "leaf")(n2w 0))(table_arg 72),u)=(None,x)) in Store.
rewrite evaluate_eqn in Store;cbn [evaluate_body node_field_address eval extra.OPT_MMAP] in Store.
destruct(FLOOKUP(locals u)(strlit "nodes")) as [[[nodes]| | ]|] eqn:N;
destruct(FLOOKUP(locals u)(strlit "leaf")) as [[[leaf]| | ]|] eqn:L;try discriminate Store.
exists nodes,leaf;auto. }
destruct Inputs as (nodes & leaf & N & L);exists nodes,leaf,test;split;[|split;[|exact G]];
unfold has_word in *;[rewrite <-(framed_sound(strlit "nodes") repair_choice eq_refl s u None C I)|rewrite <-(framed_sound(strlit "leaf") repair_choice eq_refl s u None C I)];assumption.
Qed.
End Qz520.

Module Qz521.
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
Import Qz516 Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz153 Qz519.
Import Qz4f Qz51d Qz51f Qz51e.
Lemma order_slot_unsigned (order pos:word 64) cap:
w2n order+(cap+1)*8<=w2n heap_limit ->w2n pos<=cap ->
w2n(order_slot order pos)=w2n order+w2n pos*8.
Proof.
intros Room Ix;change(w2n order+(cap+1)*8<=2952790016) in Room.
unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64)) with 8;
change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma compacted_node_separate tab nodes order cap i moved pos off:
array_ranges tab nodes order cap ->w2n i<=cap ->w2n moved<=cap ->w2n pos<=cap ->off<32 ->
node_field_word nodes i(n2w off)<>order_slot order pos /\
(off<>16 ->node_field_word nodes i(n2w off)<>node_field_word nodes moved(n2w 16)).
Proof.
intros (Lo & NR & OR) Ix M P O.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(A:w2n(node_field_word nodes i(n2w off))=w2n nodes+w2n i*32+off) by(rewrite(bounded_node_field nodes i(n2w off) cap Fit Ix ltac:(lia)),Of;reflexivity).
split.
- intro Eq;apply(f_equal w2n) in Eq;rewrite A,(order_slot_unsigned order pos cap OR P) in Eq;lia.
- intros Ne Eq;apply(f_equal w2n) in Eq;rewrite A,(bounded_node_field nodes moved(n2w 16) cap Fit M ltac:(reflexivity)) in Eq.
change(w2n(n2w 16:word 64)) with 16 in Eq;destruct(N.lt_trichotomy (w2n i) (w2n moved)) as [Less|[Same|More]];lia.
Qed.
Definition selected_links_fit {F} (s:state 64 F) nodes leaf cap :=
let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in let l:=node_word s nodes p 8 in
let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
w2n p<=cap /\ w2n g<=cap /\ w2n sib<=cap.
Theorem compacted_links_fit {F} (s t:state 64 F) tab nodes order pos last moved leaf cap:
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "pos")pos ->has_word s(strlit "count")last ->
leaf_table_slot s tab 48 order ->memory s(order_slot order last)=panSem.Word moved ->
selected_links_fit s nodes leaf cap -> evaluate(count_shuffle,s)=(None,t) ->
selected_links_fit t nodes leaf cap.
Proof.
intros R P M I T B L C Ord Last Old Run.
pose proof(shuffle_table_words s t tab nodes order pos last moved T B L C Ord Last Run) as Changed.
assert(Same:forall i off,w2n i<=cap ->off<32 ->off<>16 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off Ix Small Ne;destruct(compacted_node_separate _ _ _ _ _ _ _ _ R Ix M P Small) as (A & D).
unfold node_word;rewrite(proj1(Changed _) A (D Ne));reflexivity. }
unfold selected_links_fit in *;cbv zeta in *.
rewrite(Same leaf 0 I ltac:(reflexivity) ltac:(discriminate)).
set(p:=node_word s nodes leaf 0) in *;destruct Old as (Parent & Grand & Sibling).
rewrite(Same p 0 Parent ltac:(reflexivity) ltac:(discriminate)),(Same p 8 Parent ltac:(reflexivity) ltac:(discriminate)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(node_word s nodes p 8=leaf));[|exact Sibling].
destruct(proj2(Changed(node_field_word nodes p(n2w 16)))) as [Eq|[Eq|Eq]];unfold node_word in *;rewrite Eq;assumption.
Qed.
End Qz521.

Module Qz522.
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




Fixpoint bounded_write_block (keys:list mlstring)(p:prog 64):bool:=
match p with Seq a b|If _ a b=>bounded_write_block keys a && bounded_write_block keys b
|panLang.Store _ (Var Local k)=>List.existsb(fun x=>bool_decide(k=x))keys
|panLang.Return _|panLang.Skip=>true|_=>false end.
End Qz522.

Module Qz523.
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
Import Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz153 Qz519.
Import Qz4f Qz51d Qz51f Qz51e.
Import Qz520 Qz521 Qz522 Qz516.
Theorem multi_entry_count_stage {F} (s t:state 64 F) tab nodes order pos current moved leaf root cap ret:
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->has_word s(strlit "pos")pos ->
leaf_table_slot s tab 48 order ->leaf_table_slot s tab 56 root ->leaf_table_slot s tab 24 current ->
memory s(order_slot order (current-n2w 1)%w)=panSem.Word moved ->
(leaf<>root ->selected_links_fit s nodes leaf cap) ->
evaluate(count_stage,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (current-n2w 1)%w.
Proof.
intros R P M I T B L Pos Ord Root Count Last Bounds Run.
pose proof R as (Lo & NR & OR).
assert(Sep:nodes_separate tab nodes cap) by (unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
pose proof(header_read_at s tab 24 current T (proj1 Count) (proj2 Count)) as Read.
rewrite count_site_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & V & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;injection V as <-.
set(last:=(current-n2w 1)%w) in *;set(start:=set_var(strlit "count")(ValWord last)s) in *.
assert(Ts:has_word start(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Bs:has_word start(strlit "nodes")nodes) by(apply bind_other;[discriminate|exact B]).
assert(Ps:has_word start(strlit "pos")pos) by(apply bind_other;[discriminate|exact Pos]).
assert(Cs:has_word start(strlit "count")last) by apply bind_same.
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(count_shuffle,start)) as [[r|] u] eqn:Sh in Rest.
{ injection Rest as -> ->;exfalso;exact(falls_through_sound count_shuffle eq_refl _ _ _ Sh). }
assert(Kept:forall k w,has_word start k w -> framed k count_shuffle=true ->has_word u k w).
{ intros k w H Safe;unfold has_word;rewrite(framed_sound k count_shuffle Safe _ _ _ Sh Logic.I);exact H. }
assert(Tu:has_word u(strlit "t")tab) by exact(Kept _ _ Ts eq_refl).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & Put & Repair).
destruct(stored_word u z _ (Var Local(strlit "count")) _ _ (increment_eval u _ _ (n2w 24) Tu) (Kept _ _ Cs eq_refl) Put) as (_ & Written & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Loc.
assert(Tz:has_word z(strlit "t")tab) by (unfold has_word;rewrite Loc;exact Tu).
assert(Bz:has_word z(strlit "nodes")nodes) by (unfold has_word;rewrite Loc;exact(Kept _ _ Bs eq_refl)).
assert(Lz:has_word z(strlit "leaf")leaf) by (unfold has_word;rewrite Loc;exact(Kept (strlit "leaf") leaf ltac:(apply bind_other;[discriminate|exact L]) eq_refl)).
assert(Dz:memaddrs z=memaddrs s) by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Sh));reflexivity).
assert(Rz:leaf_table_slot z tab 56 root).
{ split;[rewrite Dz;exact(proj1 Root)|unfold gas_cell;rewrite Other by frame_offsets].
rewrite(proj1(shuffle_table_words start u tab nodes order pos last moved Ts Bs Ps Cs Ord Last Sh _)).
- exact(proj2 Root).
- intro Eq;apply(f_equal w2n) in Eq;rewrite (order_slot_unsigned order pos cap OR P) in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64)) with 56 in Eq;
change(dimword 64) with 18446744073709551616 in *;pose proof(w2n_lt order);rewrite N.mod_small in Eq by lia;lia.
- exact(header_outside_nodes tab nodes cap moved(n2w 16) 56 Sep M ltac:(reflexivity) ltac:(reflexivity)). }
destruct(successful_repair_inputs z fin ret Repair) as (bn & id & test & BB & LL & G).
unfold has_word in BB,LL;rewrite Bz in BB;rewrite Lz in LL;injection BB as <-;injection LL as <-.
assert(Safe:check_repair z tab nodes leaf test=true).
{ apply(bounded_links_check z tab nodes leaf test cap Sep I);intro Zero.
assert(Ne:leaf<>root) by (intros <-;rewrite(test_current_root z tab leaf Tz Lz Rz) in G;rewrite Zero in G;discriminate).
pose proof(compacted_links_fit start u tab nodes order pos last moved leaf cap R P M I Ts Bs Ps Cs Ord Last (Bounds Ne) Sh) as Old.
assert(K:forall i off,w2n i<=cap ->off<32 ->node_word z nodes i off=node_word u nodes i off).
{ intros i off Ix Small;unfold node_word;rewrite Other;[reflexivity|intro Eq;pose proof(bounded_skip_check tab nodes cap i off Sep Ix Small) as H;unfold check_skips in H;apply bool_decide_spec in H;congruence]. }
change(selected_links_fit z nodes leaf cap);unfold selected_links_fit in *;cbv zeta in *.
rewrite(K leaf 0 I ltac:(reflexivity));set(p:=node_word u nodes leaf 0) in *.
destruct Old as (Bound & GBound & SBound);rewrite(K p 0 Bound ltac:(reflexivity)),(K p 8 Bound ltac:(reflexivity)),(K p 16 Bound ltac:(reflexivity));auto. }
split;[change(memaddrs fin (tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),Dz;exact(proj1 Count)|].
change(gas_cell fin tab 24=Word last);rewrite(check_repair_sound z fin tab nodes leaf test ret Tz Bz Lz G Safe Repair);exact Written.
Qed.
End Qz523.

Module Qz524.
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
Lemma break_at_leaf_tag {F} (s t:state 64 F) nodes i bits b :
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "keybits") bits ->
valid_field s nodes i 24 b ->evaluate(leaf_body,s)=(Some panSem.Break,t) ->b=bits.
Proof.
intros B I Bits (Val & Dom) E.
pose proof (node_read s nodes i 24 _ b B I Val Dom) as Rb.
unfold leaf_body,function_body,guestFn_htab_find_leaf in E;cbn [panLang.body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Rb;rewrite Rb in E;cbn [shape_of ValWord] in E.
destruct (bool_decide _) in E;[|discriminate E].
set (u:=set_var (strlit "b") (ValWord b) s) in *.
lazymatch type of E with context [evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [res z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Bu:has_word u (strlit "b") b) by apply bind_same.
assert (Ku:has_word u (strlit "keybits") bits) by (apply bind_other;[discriminate|exact Bits]).
change (set_locals (locals s |+ (strlit "b",ValWord b)) s) with u in Body;rewrite Bu,Ku in Body;cbn [ValWord word_cmp] in Body;destruct (bool_decide(b=bits)) eqn:Same.
- now apply bool_decide_spec in Same.
- change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ Body) end.
Qed.
Lemma leaf_walk_terminal {F} (s t:state 64 F) nodes bits live tag i :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "keybits") bits -> has_word s (strlit "n") i -> live i ->
evaluate(leaf_loop,s)=(None,t) -> exists leaf,has_word t (strlit "n") leaf /\ live leaf /\ (leaf=n2w 0 \/ tag leaf=bits).
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct (bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists (n2w 0);auto. }
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> exists child,live child /\ has_word u (strlit "n") child /\
ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|right;exact(break_at_leaf_tag (dec_clock s) u nodes i bits (tag i) B I K (proj1(O _ Live)) E)]].
Qed.

Import Qz14a Qz18a Qz158 Qz8f Qz4d Qz184.
Theorem lookup_terminal_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ (i=n2w 0 \/ tag i=(bytes*n2w 8)%w).
Proof.
intros T [D0 H0] [D40 H40] [D56 H56] O Live E.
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
destruct(leaf_walk_terminal entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz524.

Module Qz525.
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
Import Qz516 Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz519 Qz51a Qz151 Qz54.
Import Qz51b Qz524 Qz51e.
Theorem ordered_deletion_site {F} (s t:state 64 F) tab nodes root bytes live tag:
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf (entry fin:state 64 F),live leaf /\ leaf<>n2w 0 /\ tag leaf=(bytes*n2w 8)%w /\ state_frame entry=state_frame s /\ state_frame fin=state_frame t /\
has_word entry(strlit "t")tab /\has_word entry(strlit "leaf")leaf /\has_word entry(strlit "nodes")nodes /\
has_word entry(strlit "pos")(node_word s nodes leaf 16) /\evaluate(count_stage,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Live Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert(Tb:has_word before(strlit "t")tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st) in * end.
destruct(lookup_terminal_result findst z tab bytes nodes root live tag val eq_refl Len Ns Root Tree Live Call) as (i & -> & Valid & Terminal).
pose proof(leaf_preserves_frame findst z _ Code Call) as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st) in Tail end.
assert(ReadZero:has_word checked(strlit "leaf")(n2w 0)) by apply bind_same.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Tail.
cbn [evaluate_body eval] in Tail;rewrite ReadZero in Tail;cbn [ValWord word_cmp] in Tail.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
rewrite (evaluate_eqn (panLang.Return _)) in Tail;cbn [evaluate_body eval] in Tail;destruct(_<=?_) in Tail;discriminate Tail. }
destruct Terminal as [Z|Terminal];[contradiction|].
apply passed_delete_guard in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st) in * end.
assert(Tk:has_word keyed(strlit "t")tab) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:has_word keyed(strlit "leaf")i) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ K) as (args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
assert(Ck:code keyed=guest_table) by (change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st) in * end.
pose proof(comparison_preserves_frame cmpentry cmp _ Ck Compare) as F2.
apply passed_delete_guard in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st) in * end.
assert(Fr:state_frame compared=state_frame s) by (change(state_frame cmp=state_frame s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs compared=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Tc:has_word compared(strlit "t")tab) by (apply bind_other;[discriminate|exact Tk]).
assert(Ic:has_word compared(strlit "leaf")i) by (apply bind_other;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & last & Read & More & ->).
change(eval compared (table_arg 40)=Some ptr) in Read.
assert(Ptr:leaf_table_slot compared tab 40 nodes) by (unfold leaf_table_slot,gas_cell;rewrite Mem,Dom;exact Ns).
rewrite(header_read_at _ _ _ _ Tc (proj1 Ptr) (proj2 Ptr)) in Read;injection Read as <-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared) in *.
destruct(returned_decl _ _ _ _ _ _ _ More) as (p & fin & ReadPosition & Final & ->).
assert(Ip:has_word pre(strlit "leaf")i) by (apply bind_other;[discriminate|exact Ic]).
set(pos:=node_word s nodes i 16).
assert(P:node_link pre nodes i 16 pos) by (unfold node_link;change(memory pre) with (memory compared);rewrite Mem;apply node_word_link).
destruct p as [[w]| | ];[| |];pose proof(loaded_link pre (strlit "leaf") nodes i 16 pos _ (bind_same _ _ _) Ip P ReadPosition) as Eq;try discriminate Eq.
injection Eq as ->.
exists i,(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Valid|split;[exact Nonzero|split;[exact Terminal|]]];split;[exact Fr|split;[reflexivity|]].
split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Tc]]|split;[apply bind_other;[discriminate|exact Ip]|split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact Final]]]].
Qed.
End Qz525.

Module Qz526.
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
Import Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz153 Qz519.
Import Qz4f Qz51d Qz51f Qz51e.
Import Qz520 Qz521 Qz522 Qz516.
Import Qz523 Qz525 Qz151.
Definition deletion_table_layout {F} (s:state 64 F) tab current:Prop:=
exists nodes order root bytes cap live tag moved,
array_ranges tab nodes order cap /\ leaf_table_slot s tab 0 bytes /\leaf_table_slot s tab 40 nodes /\
leaf_table_slot s tab 48 order /\leaf_table_slot s tab 56 root /\
memory s(order_slot order (current-n2w 1)%w)=panSem.Word moved /\w2n moved<=cap /\
live root /\ordered_nodes s nodes (bytes*n2w 8)%w live tag /\
forall leaf,live leaf ->leaf<>n2w 0 ->tag leaf=(bytes*n2w 8)%w ->
w2n leaf<=cap /\ w2n(node_word s nodes leaf 16)<=cap /\ (leaf<>root ->selected_links_fit s nodes leaf cap).

Lemma deletion_layout_frame {F} (s t:state 64 F) tab current :
memory t=memory s ->memaddrs t=memaddrs s ->deletion_table_layout s tab current ->deletion_table_layout t tab current.
Proof.
intros M D;unfold deletion_table_layout,leaf_table_slot,gas_cell,ordered_nodes,valid_field,node_link,selected_links_fit,node_word;rewrite M,D;auto.
Qed.
Theorem successful_table_count {F} (s t:state 64 F) tab current :
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 24 current ->
deletion_table_layout s tab current ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24 (current-n2w 1)%w.
Proof.
intros Code T Count (nodes & order & root & bytes & cap & live & tag & moved & R & Len & Ns & Ord & Root & Last & M & Live & O & Indices) Run.
destruct(ordered_deletion_site s t tab nodes root bytes live tag Code T Len Ns Root O Live Run)
as (leaf & entry & fin & Valid & NZ & Terminal & Fe & Ft & Te & Le & Ne & Pe & Stage).
destruct(Indices leaf Valid NZ Terminal) as (I & P & Links).
pose proof(f_equal (@memory 64 F) Fe:memory entry=memory s) as Mem.
pose proof(f_equal (@memaddrs 64 F) Fe:memaddrs entry=memaddrs s) as Dom.
assert(Slot:forall off value,leaf_table_slot s tab off value ->leaf_table_slot entry tab off value)
by (unfold leaf_table_slot,gas_cell;intros;rewrite Mem,Dom;assumption).
pose proof(multi_entry_count_stage entry fin tab nodes order (node_word s nodes leaf 16) current moved leaf root cap _
R P M I Te Ne Le Pe (Slot _ _ Ord) (Slot _ _ Root) (Slot _ _ Count) ltac:(rewrite Mem;exact Last)
ltac:(unfold selected_links_fit,node_word in *;rewrite Mem;exact Links) Stage) as Result.
unfold leaf_table_slot,gas_cell in Result;
rewrite(f_equal (@memory 64 F) Ft:memory fin=memory t),(f_equal (@memaddrs 64 F) Ft:memaddrs fin=memaddrs t) in Result;exact Result.
Qed.
End Qz526.

Module Qz527.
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
Definition rollback_tree {F} (s:state 64 F) nodes root bits cap live tag :=
ordered_nodes s nodes bits live tag /\live root /\(forall i,live i ->w2n i<=cap) /\
forall i,live i ->tag i=bits ->w2n(node_word s nodes i 16)<=cap /\
(i<>root ->let p:=node_word s nodes i 0 in live p /\tag p<>bits /\w2n(node_word s nodes p 0)<=cap).

Lemma rollback_tree_links {F} (s:state 64 F) nodes root bits cap live tag leaf :
rollback_tree s nodes root bits cap live tag ->live leaf ->tag leaf=bits ->leaf<>root ->
selected_links_fit s nodes leaf cap.
Proof.
intros (O & _ & B & Parents) L Leaf Diff;destruct(Parents leaf L Leaf) as (_ & P).
destruct(P Diff) as (V & Internal & Grand).
set(p:=node_word s nodes leaf 0) in *;destruct(O p V) as (_ & _ & Edges).
destruct(Edges Internal) as (l & h & (Left & _) & (Right & _) & VL & VH & _).
unfold selected_links_fit;fold p;split;[exact(B _ V)|split;[exact Grand|]].
unfold node_word,node_link in *;rewrite Left;destruct(bool_decide(l=leaf));[rewrite Right;exact(B _ VH)|exact(B _ VL)].
Qed.

Definition indexed_rollback_table {F} (s:state 64 F) tab nodes order root bytes current cap live tag :=
array_ranges tab nodes order cap /\w2n current<=cap /\
leaf_table_slot s tab 0 bytes /\leaf_table_slot s tab 24 current /\leaf_table_slot s tab 40 nodes /\
leaf_table_slot s tab 48 order /\leaf_table_slot s tab 56 root /\
rollback_tree s nodes root (bytes*n2w 8)%w cap live tag /\
forall j,w2n j<w2n current ->exists i,memory s(order_slot order j)=Word i /\ live i.

Theorem indexed_table_deletion {F} (s:state 64 F) tab nodes order root bytes current cap live tag :
0<w2n current ->indexed_rollback_table s tab nodes order root bytes current cap live tag ->
deletion_table_layout s tab current.
Proof.
intros Pos (R & C & Len & Count & N & Ord & Root & Tree & Index).
pose proof Tree as (O & V & B & Leaf).
destruct(Index (current-n2w 1)%w ltac:(rewrite word_sub_w2n by (apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1<w2n current);lia)) as (moved & Last & Valid).
exists nodes,order,root,bytes,cap,live,tag,moved.
split;[exact R|split;[exact Len|split;[exact N|split;[exact Ord|split;[exact Root|]]]]].
split;[exact Last|split;[exact(B _ Valid)|split;[exact V|split;[exact O|]]]].
intros i Li NZ Tag;split;[exact(B _ Li)|split;[exact(proj1(Leaf _ Li Tag))|apply(rollback_tree_links _ _ _ _ _ _ _ _ Tree Li Tag)]].
Qed.
End Qz527.

Module Qz528.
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
Import Qz527.
Inductive indexed_cell (tab nodes order:word 64) (cap:N):word 64->Prop :=
| indexed_header off: off<88 ->indexed_cell tab nodes order cap (tab+n2w off)%w
| indexed_node i off: w2n i<=cap ->off<32 ->indexed_cell tab nodes order cap (node_field_word nodes i(n2w off))
| indexed_order j: w2n j<=cap ->indexed_cell tab nodes order cap (order_slot order j).

Theorem indexed_table_frame {F} (s t:state 64 F) tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
(forall a,indexed_cell tab nodes order cap a ->
memory t a=memory s a /\ (memaddrs s a -> memaddrs t a)) ->
indexed_rollback_table t tab nodes order root bytes current cap live tag.
Proof.
intros (Ranges & Count & Len & C & N & Ord & Top & (Tree & Root & B & Parents) & Index) Frame.
assert(Header:forall off w,off<88 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small (D & V);destruct(Frame _ (indexed_header _ _ _ _ off Small)) as (E & Dom).
split;[auto|unfold gas_cell in *;rewrite E;exact V]. }
assert(Field:forall i off w,live i ->off<32 ->valid_field s nodes i off w ->valid_field t nodes i off w).
{ intros i off w L Small (V & D);destruct(Frame _ (indexed_node _ _ _ _ i off (B i L) Small)) as (E & Dom).
split;[unfold node_link in *;rewrite E;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off L Small;unfold node_word;rewrite(proj1(Frame _ (indexed_node _ _ _ _ i off (B i L) Small)));reflexivity. }
split;[exact Ranges|split;[exact Count|]].
split;[apply Header;[reflexivity|exact Len]|split;[apply Header;[reflexivity|exact C]|]].
split;[apply Header;[reflexivity|exact N]|split;[apply Header;[reflexivity|exact Ord]|]].
split;[apply Header;[reflexivity|exact Top]|split].
- split.
+ intros i L;destruct(Tree i L) as (Tag & Bound & Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff) as (l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
+ split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf) as (Pos & Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff) as (P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
- intros j Small;destruct(Index j Small) as (i & E & L);exists i;split;[|exact L].
rewrite(proj1(Frame _ (indexed_order _ _ _ _ j (N.le_trans _ _ _ (N.lt_le_incl _ _ Small) Count))));exact E.
Qed.
End Qz528.

Module Qz529.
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
Import Qz511 Qz50.
Definition store_term:Type:=(exp 64*mlstring)%type.
Definition write_path:Type:=(bool*list store_term)%type.
Definition join_paths (left right:list write_path):list write_path :=
flat_map (fun (row:write_path)=>let '(stops,terms):=row in if stops then [(true,terms)] else
map(fun tail=>(fst tail,(terms++snd tail)%list))right)left.
Fixpoint scalar_paths (p:prog 64):list write_path :=
match p with
|panLang.Return _=>[(true,[])]|panLang.Skip=>[(false,[])]
|panLang.Store addr (Var Local k)=>[(false,[(addr,k)])]
|Seq a b=>join_paths(scalar_paths a)(scalar_paths b)
|If _ a b=>(scalar_paths a++scalar_paths b)%list|_=>[] end.
Definition returned {A:Type} (r:option A):=match r with None=>false|Some _=>true end.
Definition apply_word (dst v:word 64) (m:word 64->word_lab 64) cell:=
if decide(cell=dst) then Word v else m cell.
Fixpoint replay_words (decode:store_term->word 64*word 64) (path:list store_term)
(m:word 64->word_lab 64):word 64->word_lab 64 :=
match path with []=>m|step::tl=>let '(addr,w):=decode step in replay_words decode tl (apply_word addr w m) end.
Lemma replay_words_app decode a b m:replay_words decode (a++b) m=replay_words decode b(replay_words decode a m).
Proof. revert m;induction a as [|step tl IH];intros m;cbn;[reflexivity|destruct(decode step);apply IH]. Qed.

Theorem returned_scalar_path {F} p terms:
scalar_writes p=Some terms ->forall (s t:state 64 F) r decode,
(forall (u:state 64 F) a k,locals u=locals s ->List.In(a,k)terms ->
eval u a=Some(ValWord(fst(decode(a,k)))) /\has_word u k (snd(decode(a,k)))) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->
exists path,List.In(returned r,path)(scalar_paths p) /\
memory t=replay_words decode path(memory s) /\(r=None ->locals t=locals s).
Proof.
revert terms;induction p;intros terms Q st fin out decode Read Run Ok;cbn [scalar_writes] in Q;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as <- <-;exists [];cbn;auto.
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as <-.
destruct(Read st e _ eq_refl (or_introl eq_refl)) as (Addr & V).
destruct(decode(e,_)) as [dst w] eqn:DE;cbn in Addr,V.
destruct Ok as [->|(v & ->)].
+ destruct(stored_word st fin e (Var Local m) dst w Addr V Run) as (_ & Hit & Miss).
eexists [(e,_)];split;[left;reflexivity|split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))]].
apply functional_extensionality;intros cell;cbn [replay_words];rewrite DE;unfold apply_word;destruct(decide _) as [->|D];auto.
+ rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Addr,V in Run;cbn [ValWord flatten mem_stores] in Run;
unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [[v|] u] eqn:L.
+ injection Run as <- <-;destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) L Ok) as (path & In & M & Loc).
exists path;split;[apply List.in_flat_map;exists(true,path);split;[exact In|left;reflexivity]|auto].
+ destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) L (or_introl eq_refl)) as (first & In & M & Loc).
specialize(Loc eq_refl);destruct(IHp2 h eq_refl u fin out decode ltac:(intros;apply Read;[congruence|apply List.in_or_app;auto]) Run Ok) as (last & In' & M' & Loc').
exists(first++last)%list;split;[apply List.in_flat_map;exists(false,first);split;[exact In|apply List.in_map_iff;exists(returned out,last);auto]|].
rewrite replay_words_app,<-M;split;[exact M'|intro E;rewrite(Loc' E);exact Loc].
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e) as [[[w]| | ]|];try solve[injection Run as <- <-;destruct Ok as [Bad|(v & Bad)];discriminate Bad].
destruct(negb _);
[destruct(IHp1 l eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) Run Ok) as (path & In & Rest)
|destruct(IHp2 h eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) Run Ok) as (path & In & Rest)];
exists path;split;[apply List.in_or_app;auto|exact Rest|apply List.in_or_app;auto|exact Rest].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;
try solve[destruct Ok as [Bad|(v & Bad)];discriminate Bad];exists [];cbn;auto.
all:try discriminate.
all:intuition discriminate.
Qed.
End Qz529.

Module Qz52a.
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
Import Qz529 Qz512.
Definition read_word {F} (s:state 64 F) e:word 64 :=
match eval s e with Some(Val(Word w))=>w|_=>n2w 0 end.
Definition read_term {F} (s:state 64 F) (step:store_term):word 64*word 64:=
(read_word s(fst step),read_word s(Var Local(snd step))).
Definition relink_variants {A} (a b c d e f g h i j:A):list(list A):=
[[a;b;c;d;e;h];[a;b;c;d;e;i];[a;b;c;d;e;j];
[a;b;c;f;g;h];[a;b;c;f;g;i];[a;b;c;f;g;j]].
Definition variants_from {A} (rows:list A):list(list A):=
match rows with
|[a;b;c;d;e;f;g;h;i;j]=>relink_variants a b c d e f g h i j|_=>[] end.
Definition relink_traces (tab nodes ni nl n p:word 64):=variants_from(relink_word_pairs tab nodes ni nl n p).
Lemma symbolic_relink_traces:map snd(scalar_paths relink_fields)=variants_from relink_write_terms.
Proof. vm_compute;reflexivity. Qed.
Lemma map_variants {A B} (f:A->B) rows:map(map f)(variants_from rows)=variants_from(map f rows).
Proof. do 10 (destruct rows as [|? rows];[reflexivity|]);destruct rows;reflexivity. Qed.
Fixpoint replay_links (path:list(word 64*word 64))(m:word 64->word_lab 64) :=
match path with []=>m|(dst,w)::tl=>replay_links tl(apply_word dst w m) end.
Lemma replay_read_terms decode path m:
replay_words decode path m=replay_links(map decode path)m.
Proof. revert m;induction path;intros m;cbn;[reflexivity|destruct(decode a);apply IHpath]. Qed.

Theorem relink_fields_path {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists path,List.In path(relink_traces tab nodes ni nl n p) /\
memory t=replay_links path(memory s).
Proof.
intros T Ns I Leaf Sub Parent Run.
assert(Stable:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)relink_write_terms ->
eval u a=Some(ValWord(fst(read_term s(a,k)))) /\has_word u k(snd(read_term s(a,k)))).
{ intros u a k Loc In;unfold relink_write_terms in In;cbn [List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:unfold read_term,read_word;cbn [fst snd];rewrite ?(node_field_eval s _ _ _ _ Ns I),?(node_field_eval s _ _ _ _ Ns Leaf),?(node_field_eval s _ _ _ _ Ns Sub),?(node_field_eval s _ _ _ _ Ns Parent),?(increment_eval s _ _ _ T);
cbn [eval];rewrite ?I,?Leaf,?Sub,?Parent;split;[first[apply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|apply B;eassumption]. }
destruct(returned_scalar_path _ _ checked_relink_terms s t _ (read_term s) Stable Run (or_intror(ex_intro _ ret eq_refl))) as (terms & In & Mem & _).
exists(map(read_term s)terms);split;[|rewrite <-replay_read_terms;exact Mem].
assert(Symbolic:List.In terms (variants_from relink_write_terms)).
{ rewrite <-symbolic_relink_traces;apply List.in_map_iff;exists(true,terms);auto. }
assert(Concrete:map(read_term s)relink_write_terms=relink_word_pairs tab nodes ni nl n p).
{ unfold relink_write_terms,relink_word_pairs,read_term,read_word;cbn [map fst snd].
rewrite !(node_field_eval s _ _ _ _ Ns I),!(node_field_eval s _ _ _ _ Ns Leaf),!(node_field_eval s _ _ _ _ Ns Sub),!(node_field_eval s _ _ _ _ Ns Parent),(increment_eval s _ _ _ T).
cbn [eval];rewrite I,Leaf,Sub,Parent;reflexivity. }
unfold relink_traces;rewrite <-Concrete,<-map_variants;apply List.in_map;exact Symbolic.
Qed.
End Qz52a.

Module Qz52b.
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

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52a Qz529.
Theorem relink_result_shape {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
exists left right addr,
((left=nl /\ right=n) \/ (left=n /\ right=nl)) /\
(addr=(tab+n2w 56)%w \/ addr=node_field_word nodes p(n2w 8) \/ addr=node_field_word nodes p(n2w 16)) /\
memory t=replay_links [(node_field_word nodes ni(n2w 0),p);(node_field_word nodes nl(n2w 0),ni);
(node_field_word nodes n(n2w 0),ni);(node_field_word nodes ni(n2w 8),left);
(node_field_word nodes ni(n2w 16),right);(addr,ni)](memory s).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
destruct(relink_fields_path mid t tab nodes ni nl n p _ ltac:(apply bind_other;[discriminate|exact T])
ltac:(apply bind_same) ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Leaf])
ltac:(apply bind_other;[discriminate|exact Sub]) ltac:(apply bind_other;[discriminate|exact Parent]) Run) as (path & In & Mem).
unfold relink_traces,variants_from,relink_variants,relink_word_pairs in In;cbn [List.In] in In.
repeat destruct In as [Eq|In];try contradiction;subst path.
all:do 3 eexists;split;[|split;[|exact Mem]];auto.
Qed.
End Qz52b.

Module Qz52c.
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

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52b Qz52a Qz529.
Lemma node_address_unique nodes (order:word 64) cap i j x y:
w2n nodes+(cap+1)*32<=w2n order ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
node_field_word nodes i(n2w x)=node_field_word nodes j(n2w y) ->i=j /\ x=y.
Proof.
intros Room I J X Y E;pose proof(w2n_lt order) as Lim;apply(f_equal w2n) in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off) by
(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes i (n2w x) cap),(bounded_node_field nodes j (n2w y) cap) in E;
try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j) by lia;split;[rewrite <-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.

Theorem installed_split_links {F} (s t:state 64 F) tab nodes order cap ni nl n p ret :
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ni<>nl ->ni<>n ->nl<>n ->ni<>p ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
node_link t nodes ni 0 p /\node_link t nodes nl 0 ni /\node_link t nodes n 0 ni /\
((node_link t nodes ni 8 nl /\node_link t nodes ni 16 n) \/
(node_link t nodes ni 8 n /\node_link t nodes ni 16 nl)) /\
(gas_cell t tab 56=Word ni \/node_link t nodes p 8 ni \/node_link t nodes p 16 ni).
Proof.
intros (Low & Room & Limit) BI BL BN BP D1 D2 D3 D4 T R I L S P Run.
destruct(relink_result_shape _ _ _ _ _ _ _ _ _ T R I L S P Run) as (lo & hi & dst & Pair & Target & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/ x<>y) ->
node_field_word nodes i(n2w x)<>node_field_word nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(node_address_unique _ _ _ _ _ _ _ Room Bi Bj Bx By Eq);tauto. }
assert(Away:forall i x,w2n i<=cap ->x<32 ->(i<>p \/ (x<>8 /\ x<>16)) ->node_field_word nodes i(n2w x)<>dst).
{ intros i x B X D;destruct Target as [->|[->| ->]].
- intro Eq;apply (header_outside_nodes tab nodes cap i (n2w x) 56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|reflexivity|symmetry;exact Eq].
- apply NoAlias;try assumption;try reflexivity;tauto.
- apply NoAlias;try assumption;try reflexivity;tauto. }
assert(Hit:memory t dst=Word ni) by(rewrite Mem;cbn [replay_links];unfold apply_word at 1;destruct(decide _);congruence).
assert(Fields:node_link t nodes ni 0 p /\node_link t nodes nl 0 ni /\node_link t nodes n 0 ni /\
node_link t nodes ni 8 lo /\node_link t nodes ni 16 hi).
{ unfold node_link;rewrite Mem;cbn [replay_links];unfold apply_word;repeat split;
repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
first[is_var b;let D:=fresh in assert(D:a<>b) by(apply Away;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]
|constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b) by(apply NoAlias;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]] end;reflexivity. }
destruct Fields as (F1 & F2 & F3 & F4 & F5);repeat split;try assumption.
- destruct Pair as [(-> & ->)|(-> & ->)];auto.
- unfold node_link,gas_cell;destruct Target as [->|[->| ->]];auto.
Qed.
End Qz52c.

Module Qz52d.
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
Definition internal_cells (nodes idx cell:word 64):=exists off,List.In off [0;8;16;24] /\cell=node_field_word nodes idx(n2w off).
Lemma initialized_word_elsewhere nodes idx bit cell old:
~internal_cells nodes idx cell ->initialized_word internal_fields nodes idx bit cell old=old.
Proof.
intro Outside;assert(D:forall k,List.In k [0;8;16;24] ->cell<>node_field_word nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
cbn [internal_fields initialized_word];
destruct(decide(cell=node_field_word nodes idx(n2w 24)));[exfalso;eapply D;[right;right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 16)));[exfalso;eapply D;[right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 8)));[exfalso;eapply D;[right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 0)));[exfalso;eapply D;[left;reflexivity|eassumption]|reflexivity].
Qed.
Theorem unused_internal_frame {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next(n2w cap) ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_link t nodes next 24 bit /\
(forall off,off<64 ->gas_cell t tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros Layout Next Code T Bit Head Ns Run;pose proof Layout as (Lo & NR & OR).
assert(Small:cap<dimword 64) by(change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia).
assert(Bound:w2n next<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small by exact Small;exact Next).
destruct(unused_internal_words _ _ _ _ _ _ _ _ Code T Bit Head Bound Ns Run) as (Id & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~internal_cells nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,initialized_word_elsewhere by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold node_link;rewrite Mem,checked_internal_field by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(offset_equal tab off 64 ltac:(change(off<18446744073709551616);lia) ltac:(reflexivity))) in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32) by(cbn [List.In] in In;lia).
exact(header_outside_nodes tab nodes cap next (n2w k) off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia]) ltac:(lia) Eq).
- split.
+ intros i off I Diff O;apply Keep.
* intro Eq;apply (header_outside_nodes tab nodes cap i (n2w off) 64 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia]) ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(node_address_unique nodes order cap i next off k NR I Next O ltac:(cbn [List.In] in In;lia) Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ OR J) in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64)) with 64 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k Layout Next Next J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
Qed.
End Qz52d.

Module Qz52e.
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
Import Qz52d.
Lemma leaf_mark_other {F} (s t:state 64 F) tab nodes idx bytes pos order ret :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
forall a,a<>tag ->a<>ordinal ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite leaf_mark_shape in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w 24) B I) Bits Mark) as (Mapped & Tag & Other).
destruct (store_keeps_bindings _ _ _ _ Mark) as (Lu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Mark)) as Du.
assert (Tab:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at _ _ _ _ Tab);[rewrite Du;exact Dom|unfold gas_cell;rewrite Other by exact Sep0;exact Old]. }
assert (Pu:has_word u (strlit "pos") pos) by (unfold has_word;rewrite Lu;exact P).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (stored_word _ _ _ (Var Local(strlit "n")) _ _ (order_address_eval _ _ _ Ord Pu) Iu Index) as (_ & At & NotAt).
destruct (store_keeps_bindings _ _ _ _ Index) as (Lv & _).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tab).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv;exact Pu).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & New & NotCount).
destruct (store_keeps_bindings _ _ _ _ Count) as (Lz & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Lz,Lv,Lu,I in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
intros a Dt Do Dc;change(memory z a=memory s a);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.

Lemma leaf_after_copy_other {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
forall a,~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->
memory t a=memory s a.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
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
intros a Outside DOrd DCount;assert(D:forall k,List.In k [0;8;16;24] ->a<>node_field_word nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
destruct(leaf_allocation_separation tab nodes order cap idx pos Layout Ix Bound) as (Sep & Sep1 & Sep2 & Sep3 & _).
assert(O:memory fin a=memory endst a).
{ apply(leaf_mark_other endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
try solve[apply D;cbn;auto 6];unfold has_word;rewrite Le;
first[exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first[exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;
rewrite(store_scalar_other pre endst _ (Var Local(strlit "pos")) _ (Word pos) (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16 a (D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(store_scalar_other u z _ (Var Local(strlit "value")) _ value (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8 a (D 8 ltac:(cbn;auto))).
exact(store_scalar_other one u _ (panLang.Const(n2w 0)) _ (Word(n2w 0)) (node_field_eval one _ _ _ (n2w 0) B I1) eq_refl S0 a (D 0 ltac:(cbn;auto))).
Qed.
End Qz52e.

Module Qz52f.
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
Theorem constructed_leaf_other {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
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
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
End Qz52f.

Module Qz530.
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
Lemma next_leaf_layout {F} (s:state 64 F) tab keys nodes order pos size stride cap idx:
insertion_table_layout s tab keys nodes order pos size stride cap ->w2n idx<=cap ->
leaf_array_layout s tab idx size stride keys nodes order pos cap.
Proof.
intros (Ranges & Low & Room & P & Width & Len & Str & Key & Ns & Count & Ord) I.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Times:w2n idx*stride<=cap*stride) by(apply N.mul_le_mono_r;exact I).
unfold leaf_array_layout;repeat first [assumption|split|solve[change(dimword 64) with 18446744073709551616;nia]|lia].
Qed.
Theorem unused_leaf_other {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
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
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(constructed_leaf_other pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp
(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) Tail a Above Out Entry CountDist).
Qed.
End Qz530.

Module Qz531.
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

Import Qz512 Qz505 Qz527 Qz528.
Theorem insertion_relink_values {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(relink_word_pairs tab nodes ni nl n p).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
exact(relink_value_footprint mid t tab nodes ni nl n p _ ltac:(apply bind_other;[discriminate|exact T])
ltac:(apply bind_same) ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Leaf])
ltac:(apply bind_other;[discriminate|exact Sub]) ltac:(apply bind_other;[discriminate|exact Parent]) Run).
Qed.
End Qz531.

Module Qz532.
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
Import Qz181.
Import asm.
Definition byte_bit_test (x j:exp 64):exp 64:=
Cmp NotEqual (Op And [panLang.Shift ast.Lsr x (Op Sub [panLang.Const(n2w 7);j]);panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition byte_test_word (x j:N):word 64:=
let shift:=w2n((n2w 7:word 64)-n2w j)%w in
if bool_decide(word_and(word_lsr(n2w x:word 64)shift)(n2w 1)=n2w 0) then n2w 0 else n2w 1.
Lemma byte_test_eval {F} (s:state 64 F) x j:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
eval s(byte_bit_test (Var Local(strlit "x"))(Var Local(strlit "j")))=Some(ValWord(byte_test_word x j)).
Proof.
intros Bound X J;cbn [byte_bit_test eval extra.OPT_MMAP];rewrite X,J.
assert(Cases:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7) by lia.
unfold byte_test_word;set(z:=bool_decide(word_and(word_lsr(n2w x:word 64)(w2n((n2w 7:word 64)-n2w j)%w))(n2w 1)=n2w 0)).
transitivity(Some(ValWord(if negb z then (n2w 1:word 64) else n2w 0)));[|destruct z;reflexivity].
unfold z;repeat destruct Cases as [->|Cases];try subst j;reflexivity.
Qed.

Definition byte_hit x j:=bool_decide(byte_test_word x j<>n2w 0).
Definition bit_positions:list N:=[0;1;2;3;4;5;6;7].
Example all_nonzero_bytes_hit:
forallb(fun k=>existsb(byte_hit(N.of_nat k))bit_positions)(seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nonzero_byte_position x:0<x<256 ->exists j,j<8 /\byte_test_word x j<>n2w 0.
Proof.
intros Range;pose proof all_nonzero_bytes_hit as All;apply List.forallb_forall with (x:=N.to_nat x) in All.
- rewrite N2Nat.id in All;apply List.existsb_exists in All as (j & In & Hit).
exists j;split;[unfold bit_positions in In;cbn [List.In] in In;lia|unfold byte_hit in Hit;apply bool_decide_spec in Hit;exact Hit].
- apply List.in_seq;lia.
Qed.
End Qz532.

Module Qz533.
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
Lemma bit_body_fallthrough {F} (s t:state 64 F) x j r:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(r,t) ->match r with None=>byte_test_word x j=n2w 0
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Bound X J Run.
let term:=eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
fold (byte_bit_test(Var Local(strlit "x"))(Var Local(strlit "j"))) in Run;rewrite(byte_test_eval s x j Bound X J) in Run.
cbn [ValWord] in Run;destruct(bool_decide(byte_test_word x j=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;cbn [negb] in Run;rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];injection Run as <- <-;auto.
- cbn [negb] in Run;rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body] in Run;
destruct(eval _ _);[destruct(_<=?_)|];injection Run as <- <-;exact Logic.I.
Qed.

Lemma bit_loop_reaches_hit {F} (s t:state 64 F) x j hit:
j<=hit ->hit<8 ->byte_test_word x hit<>n2w 0 ->
has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(While bit_guard bit_body,s)<>(None,t).
Proof.
remember(clock s) as fuel;revert s Heqfuel j;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> j Before End Hit X J Run.
assert(Go:j<8) by lia.
assert(G:eval s bit_guard=Some(ValWord(n2w 1))).
{ cbn [bit_guard local_arg eval];rewrite J;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8) with false;assert(K:(Z.of_N j <? Z.of_N 8)%Z=true) by(apply Z.ltb_lt;lia);change(Some(ValWord(if (Z.of_N j <? Z.of_N 8)%Z then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 1)));rewrite K;reflexivity. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;cbn [ValWord] in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
pose proof(counter_effect_sound (strlit "j") bit_body 1 eq_refl (dec_clock s) _ J) as Step.
pose proof(acts_keep (strlit "x") bit_body eq_refl (dec_clock s) _ X) as Keep.
destruct(evaluate(bit_body,dec_clock s)) as [rr u] eqn:B;pose proof(bit_body_fallthrough (dec_clock s) u x j rr Go X J B) as Fall.
destruct rr as [[]|];try discriminate Run;try contradiction.
cbn [effect_post] in Keep,Step;rewrite word_add_n2w in Step;pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(j<>hit) by(intros ->;contradiction).
exact(IH (clock u) ltac:(lia) u eq_refl (j+1) ltac:(lia) End Hit Keep Step Run).
Qed.
Corollary nonzero_bit_search {F} (s t:state 64 F) x:
0<x<256 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w 0) ->
evaluate(While bit_guard bit_body,s)<>(None,t).
Proof. intros Range X J;destruct(nonzero_byte_position x Range) as (h & End & Hit);exact(bit_loop_reaches_hit s t x 0 h (N.le_0_l h) End Hit X J). Qed.
End Qz533.

Module Qz534.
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
Lemma different_byte_exits {F} (s t:state 64 F) x:
0<x<256 ->eval s byte_diff=Some(ValWord(n2w x)) ->evaluate(diff_body,s)<>(None,t).
Proof.
intros Range Diff Run;rewrite diff_structure in Run;destruct(normal_decl _ _ _ _ _ _ Run) as (v & fin & V & SeqRun & _).
rewrite Diff in V;injection V as <-;set(mid:=set_var(strlit "x")(ValWord(n2w x))s) in *.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body] in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(If branch_guard bit_search panLang.Skip,mid)) as [[rr|] u] eqn:IfRun;[discriminate SeqRun|].
assert(X:has_word mid(strlit "x")(n2w x)) by apply bind_same.
assert(Nz:(n2w x:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq;[change(x=0) in Eq;lia|change(x<18446744073709551616);lia]).
rewrite evaluate_eqn in IfRun;cbn [evaluate_body branch_guard local_arg eval] in IfRun;rewrite X in IfRun;cbn [ValWord word_cmp] in IfRun.
destruct(bool_decide((n2w x:word 64)=n2w 0)) eqn:Test;[apply bool_decide_spec in Test;contradiction|].
change(evaluate(bit_search,mid)=(None,u)) in IfRun.
destruct(normal_decl _ _ _ _ _ _ IfRun) as (z & last & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>exact(nonzero_bit_search st last x Range ltac:(apply bind_other;[discriminate|exact X]) (bind_same _ _ _) Loop) end.
Qed.

Definition byte_witness {F} (base:state 64 F) a b index :=
forall(u:state 64 F),state_frame u=state_frame base ->has_word u(strlit "a")a ->has_word u(strlit "b")b ->
has_word u(strlit "i")(n2w index) ->exists x,0<x<256 /\eval u byte_diff=Some(ValWord(n2w x)).
Lemma different_byte_loop {F} (base s t:state 64 F) a b i hit size:
code s=guest_table ->state_frame s=state_frame base ->
byte_witness base a b hit ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=hit ->hit<size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len") i size ->
evaluate(While diff_guard diff_body,s)<>(None,t).
Proof.
remember(clock s) as fuel;revert s Heqfuel i;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Code Frame Witness A B Before End Fit (I & L) Run.
assert(G:eval s diff_guard=Some(ValWord(n2w 1))).
{ cbn [diff_guard local_arg eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;
destruct(N.ltb_spec i size);[reflexivity|lia]. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;cbn [ValWord] in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock s) _ I) as Inc.
destruct(evaluate(diff_body,dec_clock s)) as [[rr|] u] eqn:Body;[destruct rr|];try discriminate Run;try contradiction;
try solve[exact(diff_body_no_break _ _ Body)].
assert(Dist:i<>hit).
{ intros ->;destruct(Witness (dec_clock s) Frame A B I) as (x & Range & Eval);exact(different_byte_exits _ _ _ Range Eval Body). }
pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) diff_body eq_refl (dec_clock s) u _ Code Body) as Fu.
pose proof(evaluate_clock _ _ _ _ Body) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Inc.
apply(IH (clock u) ltac:(lia) u eq_refl (i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body) Code) (eq_trans Fu Frame) Witness);
try lia;try exact Run;unfold cursor,has_word in *;try split;try exact Inc;
first[rewrite(framed_sound (strlit "a") diff_body eq_refl _ _ _ Body Logic.I);exact A
|rewrite(framed_sound (strlit "b") diff_body eq_refl _ _ _ Body Logic.I);exact B
|rewrite(framed_sound (strlit "key_len") diff_body eq_refl _ _ _ Body Logic.I);exact L].
Qed.
End Qz534.

Module Qz535.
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
Definition loaded_byte {F} (s:state 64 F) a:=mem_load_byte(memory s)(memaddrs s)(be s)a.
Lemma byte_xor_range (x y:word 8):x<>y ->0<N.lxor(w2n x)(w2n y)<256.
Proof.
intro D;assert(Pos:N.lxor(w2n x)(w2n y)<>0) by
(intro Zero;apply (proj1(N.lxor_eq_0_iff _ _)) in Zero;apply D;rewrite <-(n2w_w2n x),<-(n2w_w2n y),Zero;reflexivity).
pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y.
pose proof(N.log2_lxor(w2n x)(w2n y)) as Bound.
pose proof(N.log2_le_mono (w2n x) 255 ltac:(lia)) as LX;pose proof(N.log2_le_mono (w2n y) 255 ltac:(lia)) as LY.
change(N.log2 255) with 7 in LX,LY.
set(v:=N.lxor(w2n x)(w2n y)) in *;assert(G:0<v) by lia;pose proof(N.log2_spec v G) as Spec.
pose proof(N.pow_le_mono_r 2 (N.succ(N.log2 v)) 8 ltac:(lia) ltac:(lia));change(2^8) with 256 in H;lia.
Qed.
Lemma mismatching_loaded_bytes {F} (s:state 64 F) a b index x y:
loaded_byte s (a+n2w index)%w=Some x ->loaded_byte s (b+n2w index)%w=Some y ->x<>y ->
byte_witness s a b index.
Proof.
intros AX BY Dist u Fr A B I;exists(N.lxor(w2n x)(w2n y));split;[apply byte_xor_range,Dist|].
assert(M:memory u=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs u=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Endian:be u=be s) by exact(f_equal (@be 64 F) Fr).
assert(Probe:forall key addr w,has_word u key addr ->loaded_byte s(addr+n2w index)%w=Some w ->
eval u(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=Some(ValWord(w2w w))).
{ intros key addr w V R;cbn [eval extra.OPT_MMAP];rewrite V,I.
change(match mem_load_byte(memory u)(memaddrs u)(be u)(addr+(n2w index+n2w 0))%w with
|Some z=>Some(ValWord(w2w z:word 64))|None=>None end=Some(ValWord(w2w w))).
rewrite (proj1 WORD_ADD_0),M,Dom,Endian;unfold loaded_byte in R;rewrite R;reflexivity. }
unfold byte_diff,probe,read_address,local_arg;cbn [eval extra.OPT_MMAP] in Probe |- *.
rewrite(Probe _ _ _ A AX),(Probe _ _ _ B BY).
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some(ValWord(n2w(N.lxor(w2n x)(w2n y)))):Prop).
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64)) with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
End Qz535.

Module Qz536.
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
Import alignment.
Import Qz52d Qz512 Qz531 Qz535.
Definition away_from_links tab nodes cap (cell:word 64):=
(forall off,off<=64 ->cell<>(tab+n2w off)%w) /\
(forall idx off,w2n idx<=cap ->off<32 ->cell<>node_field_word nodes idx(n2w off)).
Lemma key_byte_away tab nodes order cap a:array_ranges tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->away_from_links tab nodes cap(byte_align a).
Proof.
intros (_ & Room & _) Lo Hi;assert(Lane:w2n(byte_align a)=w2n a/8*8) by(unfold byte_align;rewrite w2n_align;reflexivity).
split.
- intros off Fit E;apply(f_equal w2n) in E;rewrite(frame_slot_offset tab off ltac:(pose proof(w2n_lt a);lia)) in E;lia.
- intros idx off B O E;apply(f_equal w2n) in E;
assert(Small:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia) B ltac:(lia)) in E;lia.
Qed.
Lemma frame_byte_from_cell {F} prog (s t:state 64 F) r a:evaluate(prog,s)=(r,t) ->
memory t(byte_align a)=memory s(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof. intros Run Keep;destruct(evaluate_invariants _ _ _ _ Run) as (D & _ & E & _);unfold loaded_byte,mem_load_byte;rewrite Keep,D,E;reflexivity. Qed.
Theorem unused_internal_bytes {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next(n2w cap) ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof.
intros (_ & _ & OR) Next Code T Bit Head Ns Run a (Header & Nodes).
assert(Small:cap<dimword 64) by(change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia).
destruct(unused_internal_words _ _ _ _ _ _ _ _ Code T Bit Head ltac:(rewrite w2n_n2w,N.mod_small by exact Small;exact Next) Ns Run) as (_ & Mem).
apply(frame_byte_from_cell _ _ _ _ _ Run);rewrite Mem,initialized_word_elsewhere.
- destruct(decide _) as [Eq|];[exfalso;apply(Header 64 ltac:(lia));exact Eq|reflexivity].
- intros (off & In & Eq);apply(Nodes next off Next ltac:(cbn [List.In] in In;lia));exact Eq.
Qed.
Theorem relink_bytes {F} (s t:state 64 F) tab nodes cap ni nl n p ret:
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof.
intros BI BL BN BP T B I L N P Run a (Header & Nodes);apply(frame_byte_from_cell _ _ _ _ _ Run).
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T B I L N P Run(byte_align a)) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:first[match type of Eq with node_field_word _ ?idx(n2w ?off)=_=>apply(Nodes idx off ltac:(assumption) ltac:(lia));symmetry;exact Eq end|apply(Header 56 ltac:(lia));symmetry;exact Eq].
Qed.
End Qz536.

Module Qz537.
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
Import Qz533 Qz535.
Definition matches_testbit (x j:N) :=
Bool.eqb (byte_hit x j) (N.testbit x (7-j)).
Example reflected_byte_bits:
forallb(fun x=>forallb(matches_testbit(N.of_nat x))bit_positions)(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma byte_hit_testbit x j:x<256 -> j<8 ->
byte_hit x j=N.testbit x (7-j).
Proof.
intros X J;pose proof reflected_byte_bits as All.
apply List.forallb_forall with (x:=N.to_nat x) in All;[|apply List.in_seq;lia].
apply List.forallb_forall with (x:=j) in All.
- unfold matches_testbit in All;rewrite N2Nat.id in All;apply Bool.eqb_prop;exact All.
- unfold bit_positions;cbn [List.In];lia.
Qed.
Theorem xor_byte_discriminator (x y:word 8) j:
j<8 -> (byte_test_word (N.lxor(w2n x)(w2n y)) j<>n2w 0 <->
byte_hit(w2n x)j<>byte_hit(w2n y)j).
Proof.
intro J;pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y.
assert(Small:N.lxor(w2n x)(w2n y)<256).
{ destruct(decide(x=y)) as [->|D];[rewrite N.lxor_nilpotent;reflexivity|exact(proj2(byte_xor_range x y D))]. }
rewrite <-(bool_decide_spec (byte_test_word (N.lxor(w2n x)(w2n y)) j<>n2w 0));fold(byte_hit(N.lxor(w2n x)(w2n y))j).
rewrite !byte_hit_testbit by assumption;rewrite N.lxor_spec.
destruct(N.testbit(w2n x)(7-j)),(N.testbit(w2n y)(7-j));cbn;intuition congruence.
Qed.
End Qz537.

Module Qz538.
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
Lemma returning_bit_is_set {F} (s t:state 64 F) x j v:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(Some(panSem.Return v),t) ->byte_test_word x j<>n2w 0.
Proof.
intros Bound X J Run.
let term:=eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
fold (byte_bit_test(Var Local(strlit "x"))(Var Local(strlit "j"))) in Run;rewrite(byte_test_eval s x j Bound X J) in Run.
cbn [ValWord] in Run;destruct(bool_decide(byte_test_word x j=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;cbn [negb] in Run;rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- intro Bad;rewrite Bad in Zero;discriminate Zero.
Qed.
Lemma first_set_bit_result {F} (s t:state 64 F) x i j v:
j<=8 ->has_word s(strlit "x")(n2w x) -> has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
evaluate(While bit_guard bit_body,s)=(Some(panSem.Return v),t) -> exists b,j<=b<8 /\ v=ValWord(n2w(i*8+b)) /\ byte_test_word x b<>n2w 0 /\ forall k,j<=k<b ->byte_test_word x k=n2w 0.
Proof.
remember (clock s) as fuel;revert s Heqfuel j;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> j Bound X I J E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (G:eval s bit_guard=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn [bit_guard local_arg eval];rewrite J;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by (change (dimword 64) with 18446744073709551616;lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 j);[lia|].
change (9223372036854775808<=?8) with false.
destruct (N.ltb_spec j 8), (Z.ltb_spec (Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct (N.ltb_spec j 8) as [Go|];[|discriminate E].
cbn [ValWord] in E;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof (counter_effect_sound (strlit "i") bit_body 0 eq_refl (dec_clock s) _ I) as Keep.
pose proof (counter_effect_sound (strlit "j") bit_body 1 eq_refl (dec_clock s) _ J) as Step.
pose proof(acts_keep (strlit "x") bit_body eq_refl (dec_clock s) _ X) as Xnext.
destruct (evaluate(bit_body,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E;cbn [effect_post] in Keep,Step,Xnext;try contradiction.
- assert (v0=v) by congruence;subst v0;exists j;split;[lia|split;[exact(bit_body_return (dec_clock s) u i j v I J B)|split;[exact(returning_bit_is_set (dec_clock s) u x j v Go X J B)|intros;lia]]].
- pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite (proj1 WORD_ADD_0) in Keep;rewrite word_add_n2w in Step;
destruct(IH (clock u) ltac:(lia) u eq_refl (j+1) ltac:(lia) Xnext Keep Step E) as (b & Bounds & Ret & Hit & Before).
exists b;split;[lia|split;[exact Ret|split;[exact Hit|]]];intros k Range;destruct(N.eq_dec k j) as [->|Dif];[exact(bit_body_fallthrough (dec_clock s) u x j None Go X J B)|apply Before;lia].
Qed.
End Qz538.

Module Qz539.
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
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Lemma diff_loaded_pair {F} (s:state 64 F) a b i val:
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "i")(n2w i) ->
eval s byte_diff=Some val ->exists x y,loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\
val=ValWord(n2w(N.lxor(w2n x)(w2n y))).
Proof.
intros A B I V.
assert(Read:forall key addr,has_word s key addr ->
eval s(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=
match loaded_byte s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
{ intros key addr K;cbn [eval extra.OPT_MMAP];rewrite K,I.
change(match loaded_byte s(addr+(n2w i+n2w 0))%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end=match loaded_byte s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold byte_diff,probe,read_address,local_arg in V;cbn [eval extra.OPT_MMAP] in Read,V.
rewrite(Read _ _ A),(Read _ _ B) in V.
destruct(loaded_byte s(a+n2w i)%w) as [x|] eqn:X;destruct(loaded_byte s(b+n2w i)%w) as [y|] eqn:Y;try discriminate V.
exists x,y;split;[reflexivity|split;[reflexivity|]].
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some val) in V;injection V as <-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64)) with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x) as U;pose proof(w2n_lt y) as W;change(dimword 8) with 256 in U,W;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma returning_byte_split {F} (s t:state 64 F) a b i v :
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s (strlit "i") (n2w i) -> evaluate(diff_body,s)=(Some(panSem.Return v),t) ->
exists x y j,loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\j<8 /\
v=ValWord(n2w(i*8+j)) /\byte_hit(w2n x)j<>byte_hit(w2n y)j /\
forall k,k<j ->byte_hit(w2n x)k=byte_hit(w2n y)k.
Proof.
intros A Base I E;rewrite diff_structure in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (val & final & Read & Run & _).
destruct(diff_loaded_pair _ _ _ _ _ A Base I Read) as (x & y & X & Y & ->).
set (pre:=set_var (strlit "x") (ValWord(n2w(N.lxor(w2n x)(w2n y)))) s) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(If branch_guard bit_search panLang.Skip,pre)) as [[r|] u] eqn:B;
[injection Run as -> _|unfold advance_byte in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _) in Run;try discriminate Run;destruct (is_valid_value _ _ _ _) in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;destruct (eval pre branch_guard) as [[[w]| | ]|] in B;try discriminate B.
destruct (negb _) in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct (returned_decl _ _ _ _ _ _ _ B) as (zero & z & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>destruct(first_set_bit_result st z (N.lxor(w2n x)(w2n y)) i 0 v ltac:(lia)
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|exact I]])
(bind_same _ _ _) Loop) as (j & Bounds & Ret & Hit & Earlier) end.
exists x,y,j;repeat split;try assumption;try lia.
- apply(proj1(xor_byte_discriminator x y j ltac:(lia)));exact Hit.
- intros k Small;destruct(decide(byte_hit(w2n x)k=byte_hit(w2n y)k)) as [Same|Diff];[exact Same|].
exfalso;apply(proj2(xor_byte_discriminator x y k ltac:(lia)) Diff);apply Earlier;lia.
Qed.
End Qz539.

Module Qz53a.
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
Theorem strictly_different_bit {F} (s t:state 64 F) a b hit size ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->hit<size ->byte_witness s a b hit ->
has_word s (strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\ w2n d<size*8.
Proof.
intros Code A B Hit Witness L Fit E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & Body & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (Cur:cursor entry (strlit "i") (strlit "key_len") 0 size) by
(unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (evaluate(Seq(While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct (evaluate(While diff_guard diff_body,entry)) as [[o|] v] eqn:Loop.
- injection Body as -> _;destruct (diff_loop_range entry v size 0 _ ltac:(lia) ltac:(lia) Cur Loop) as (index & Small & ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- exfalso;eapply(different_byte_loop s entry v a b 0 hit size Code eq_refl Witness);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
Corollary first_diff_strict {F} (s t:state 64 F) a b hit size x y ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "key_len")(n2w size) ->
hit<size ->size*8<dimword 64 ->loaded_byte s(a+n2w hit)%w=Some x ->loaded_byte s(b+n2w hit)%w=Some y ->x<>y ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\w2n d<size*8.
Proof. intros C A B L Hit Fit X Y Diff Run;exact(strictly_different_bit _ _ _ _ _ _ _ C A B Hit (mismatching_loaded_bytes _ _ _ _ _ _ X Y Diff) L Fit Run). Qed.
End Qz53a.

Module Qz53b.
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
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Import byte alignment.
Lemma distinct_lane (a b:word 64):a<>b ->byte_align a=byte_align b ->w2n a mod 8<>w2n b mod 8.
Proof.
intros Diff Eq Off;apply Diff;apply word_eq_w2n;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite !w2n_align in Eq.
change(w2n a/8*8=w2n b/8*8) in Eq;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));pose proof(N.div_mod(w2n b)8 ltac:(discriminate));lia.
Qed.
Theorem byte_copy_effect {F} (s t:state 64 F) dst src a b:
eval s dst=Some(ValWord a) ->eval s src=Some(ValWord b) ->
evaluate(StoreByte dst (LoadByte src),s)=(None,t) ->
exists w,loaded_byte s b=Some w /\loaded_byte t a=Some w /\
forall other,other<>a ->loaded_byte t other=loaded_byte s other.
Proof.
intros D S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite D,S in Run;
cbn [ValWord] in Run;fold(loaded_byte s b) in Run;destruct(loaded_byte s b) as [w|] eqn:Read;[|discriminate Run].
unfold mem_store_byte in Run;destruct(memory s(byte_align a)) as [old] eqn:Old.
destruct(classical_dec(pred_set.IN (byte_align a)(memaddrs s))) as [Dom|];[|discriminate Run].
injection Run as <-;exists w;split;[reflexivity|].
assert(W:(w2w(w2w w:word 64):word 8)=w).
{ unfold w2w;rewrite w2n_n2w,N.mod_small;[apply n2w_w2n|pose proof(w2n_lt w) as W;change(dimword 8) with 256 in W;change(dimword 64) with 18446744073709551616;lia]. }
unfold loaded_byte,mem_load_byte;cbn [memory set_memory be memaddrs];rewrite W.
split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [|Bad];[|contradiction];destruct(classical_dec _) as [|Bad];[rewrite get_byte_set_byte by (change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Same|];[|reflexivity];rewrite <-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply distinct_lane;congruence]]|reflexivity].
Qed.
End Qz53b.

Module Qz53c.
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
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Import byte alignment.
Import Qz53b.
Definition byte_offset (base:word 64)(j:N):=(base+n2w j)%w.
Definition copy_prefix {F} (initial now:state 64 F) dst src count:=
(forall j,j<count ->loaded_byte now(byte_offset dst j)=loaded_byte initial(byte_offset src j)) /\
(forall addr,(forall j,j<count ->addr<>byte_offset dst j) ->loaded_byte now addr=loaded_byte initial addr).
Lemma copy_prefix_empty {F} (s:state 64 F) dst src:copy_prefix s s dst src 0.
Proof. split;intros;[lia|reflexivity]. Qed.
Lemma byte_offset_value base j:w2n base+j<dimword 64 ->w2n(byte_offset base j)=w2n base+j.
Proof.
intro Fit;unfold byte_offset,word_add;rewrite !w2n_n2w;rewrite (N.mod_small j) by lia;apply N.mod_small;lia.
Qed.
Theorem advance_copy_prefix {F} (initial s t:state 64 F) dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i<size ->copy_prefix initial s dst src i ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(StoreByte de(LoadByte se),s)=(None,t) ->copy_prefix initial t dst src (i+1).
Proof.
intros D S Sep Small (Copied & Other) DE SE Run.
destruct(byte_copy_effect s t de se _ _ DE SE Run) as (w & Read & Write & Kept).
assert(Original:loaded_byte s(byte_offset src i)=loaded_byte initial(byte_offset src i)).
{ apply Other;intros j J E;apply(f_equal w2n) in E;rewrite !byte_offset_value in E by lia;lia. }
split.
- intros j J;destruct(N.eq_dec j i) as [->|Diff];[congruence|].
rewrite Kept;[apply Copied;lia|intro E;apply(f_equal w2n) in E;rewrite !byte_offset_value in E by lia;lia].
- intros addr Away;rewrite Kept;[apply Other;intros j J;apply Away;lia|apply Away;lia].
Qed.
End Qz53c.

Module Qz53d.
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

Lemma insert_break_binding {F} (s t:state 64 F) key :
key<>strlit "b" -> evaluate(insert_body,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t) key=FLOOKUP(locals s) key.
Proof.
intros Diff E.
let p:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with p in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e) as [v|] end;try discriminate E.
destruct (bool_decide _) in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st) in *;destruct(evaluate(Seq p q,inner)) as [r u] eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in R;cbn [evaluate_body] in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g) as [[[w]| | ]|] in R end;try discriminate R.
destruct(negb _) in R.
- rewrite (evaluate_eqn panLang.Break) in R;injection R as <-.
change (FLOOKUP (res_var (locals inner) (strlit "b",FLOOKUP (locals s) (strlit "b"))) key=FLOOKUP (locals s) key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite (evaluate_eqn panLang.Skip) in R;cbn [evaluate_body] in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ R) end.
Qed.

Definition walk_positions {F} (s:state 64 F) (live:word 64->Prop) := exists i p,
has_word s (strlit "n") i /\ live i /\ has_word s (strlit "p") p /\ (p=n2w 0 \/ live p).

Theorem insertion_walk_positions {F} (s t:state 64 F) nodes bits live tag d :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d -> w2n d<=w2n bits -> walk_positions s live ->
evaluate(insert_loop,s)=(None,t) -> walk_positions t live.
Proof.
remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> O B D Cut (i & p & I & Live & P & Parent) Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard (strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i,p;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> walk_positions u live /\ ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "d") d).
{ intro Rep;destruct(O _ Live) as (Tag & Width & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i res B I D Tag ltac:(rewrite Eq;lia) E Rep) as (Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) l h res B I D Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:split;[lazymatch goal with |-walk_positions (set_var _ (ValWord ?child) _) _ =>exists child,i end;
split;[apply bind_same|split;[assumption|split;[apply bind_other;[discriminate|apply bind_same]|auto]]]|].
all:split;[exact O|split];repeat (apply bind_other;[discriminate|]);assumption. }
assert (Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try (destruct(Repeat eq_refl) as (Positions & Ou & Bu & Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I.
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P.
Qed.

Import Qz18a Qz182 Qz4d Qz8f Qz54.
End Qz53d.

Module Qz53e.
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
Import Qz16c.
Import Qz188.
Lemma heap_bind_frames {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\ globals final=globals t.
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
Lemma relocation_frames {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ (forall field,field+8<=88 -> field<>off -> gas_cell w tab field=gas_cell s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t /\ globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_frames key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert (U:has_word u (strlit "t") tab /\ growth_locals u cap stride /\ has_word u (strlit "ncap") (n2w(2*cap)) /\ has_word u key heap).
{ destruct Loc as (Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct (decide P) end;congruence. }
destruct U as (Tu & Locu & Nu & Dest).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert (Room:w2n heap+(cap+1)*d<=dimword 64) by (pose proof(w2n_lt next);nia).
destruct (copy_call_range u v (Var Local key) (table_arg off) _ heap ((cap+1)*d) Cu Dest (grow_amount_eval _ _ _ _ (proj1 Locu) (Width _ Locu)) Small Room Copy) as (Lv & Outside).
assert (Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tu).
assert (Dv:has_word v key heap) by (unfold has_word;rewrite Lv;exact Dest).
destruct (return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct (stored_word _ _ _ (Var Local key) _ _ (increment_eval v _ _ (n2w off) Tv) Dv Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert (Tw:has_word w (strlit "t") tab) by (unfold has_word;rewrite Lw;exact Tv).
assert (Locw:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert (Nw:has_word w (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lw,Lv;exact Nu).
assert (Hw:heap_ptr_at w next) by (unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert (Cw:code w=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold growth_stage_entry;repeat first [assumption|solve [lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold gas_cell;rewrite Other,Outside,Mu;[reflexivity|left;rewrite frame_slot_offset by (pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply offset_equal in Eq;[lia|change (field<18446744073709551616);lia|change (off<18446744073709551616);lia].
Qed.
Lemma relocated_stages_heap {F} (s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
(relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Entry Fit Large E;unfold grow_arrays in E.
pose proof Entry as (_ & _ & _ & _ & _ & Low & _).
destruct (relocation_frames (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry E)
as (nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result & G1).
destruct (relocation_frames (strlit "nodes") 40 (Const(n2w 32)) _ cap stride 32 w fin tab nodes ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew Run)
as (order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2 & G2).
destruct (relocation_frames (strlit "order") 48 (Const(n2w 8)) _ cap stride 8 x z tab order ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex Run2)
as (stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3 & G3).
assert (Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> gas_cell t tab f=gas_cell y tab f).
{ intros f Cases;pose proof(growth_finish_header cap stride f ltac:(lia) ltac:(lia) y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3) as H.
unfold growth_header_post,gas_cell in *;rewrite <-Result,<-Result2,<-Result3,H;destruct (N.eqb_spec f 80);[lia|reflexivity]. }
assert (Heap:exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit).
{ exists stop;split;[|auto]. unfold heap_ptr_at in *;rewrite <-G1,<-G2,<-G3.
rewrite (globals_check_sound _ copy_globals_env grow_finish eq_refl y last _ Cy Run3);exact Hp. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold array_ranges;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite (Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite (Last 40 ltac:(auto)),KeepO by lia;rewrite (Last 48 ltac:(auto));auto.
- rewrite (Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem grow_relocation_heap {F} (s t:state 64 F) tab heap cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (relocated_stages_heap st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz53e.

Module Qz53f.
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
Import Qz189 Qz53e.
Lemma grow_call_heap {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> (relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_relocation_heap entry u tab heap cap stride _ C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma grow_call_layout_heap {F} (s t:state 64 F) tab heap size stride pos cap :
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
growth_leaf_slots s tab size pos -> w2n pos<=2*cap -> size<=stride ->
evaluate(grow_call,s)=(None,t) ->
exists nodes order stop,insertion_table_layout t tab heap nodes order pos size stride (2*cap) /\
heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Head Low Lim Fit Large ((Dl & Len) & (Dp & Pos) & Dom) P Width Run.
destruct(grow_call_heap s t tab heap cap stride Code T Head Low Lim Fit Large Run) as
(((nodes & order & Ranges & Start & Room & K & N & O) & Count) & stop & Hstop).
pose proof (grow_call_length _ _ _ _ _ _ Code T Head Low Lim Fit Large Run) as L.
pose proof (grow_call_header _ _ _ _ _ _ 8 ltac:(auto) Code T Head Low Lim Fit Large Run) as Str.
pose proof (proj1(evaluate_invariants _ _ _ _ Run)) as Dt.
destruct Head as (_ & _ & _ & Ds & S);change (gas_cell t tab 8=gas_cell s tab 8) in Str.
exists nodes,order,stop;split;[|exact Hstop].
unfold insertion_table_layout,leaf_table_slot;repeat first [assumption|solve [rewrite Dt;apply Dom;auto]|solve [rewrite Dt;assumption]|solve [congruence]|split].
Qed.
Theorem grown_node_table_layout {F} (s t:state 64 F) tab heap idx size stride pos cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> node_header s tab (n2w 0) idx cap stride ->
heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride -> growth_leaf_slots s tab size pos ->
cap<w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes order stop,insertion_table_layout t tab heap nodes order pos size stride (2*cap) /\
heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots (Grow & Ix) P Width Size Run.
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
set (two:=set_var (strlit "next") (ValWord idx) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qzf0.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_layout_heap two u tab heap size stride pos cap Code T2 H Low Lim Fit Large Slots P Width Guard) as
(nodes & order & stop & Layout & Hstop & Lstop & Limit).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (proj1(discard_done _ _ _ _ Guard));exact T2).
assert(Cu:code u=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Guard) (Code:code two=guest_table)).
assert(Gl:globals finish=globals u) by exact(globals_check_sound _ copy_globals_env node_finish eq_refl u finish _ Cu End).
exists nodes,order,stop;split;[|split;[change(heap_ptr_at finish stop);unfold heap_ptr_at;rewrite Gl;exact Hstop|auto]].
pose proof Layout as (Ranges & Start & Room & Bound & W & Len & Str & K & N & Pos & O).
assert(Keep:forall f w,f<64 -> leaf_table_slot u tab f w -> leaf_table_slot finish tab f w).
{ intros f w B [Dom Old];split;[rewrite (proj1(evaluate_invariants _ _ _ _ End));exact Dom|rewrite(node_finish_keeps u finish tab ret f B Tu End);exact Old]. }
change(insertion_table_layout finish tab heap nodes order pos size stride (2*cap)).
unfold insertion_table_layout;repeat first [assumption|solve[eapply Keep;[lia|assumption]]|split].
Qed.
End Qz53f.

Module Qz540.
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
Import Qz50f Qz53f.
Theorem growing_leaf_layout {F} (s t:state 64 F) tab heap next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
2<=cap -> cap<w2n next<=cap+1 -> insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists ns ord stop,ret=ValWord next /\ heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit /\
node_header t tab (n2w 0) (next+n2w 1)%w (2*cap) stride /\
insertion_table_layout t tab heap ns ord (pos+n2w 1)%w size stride (2*cap).
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.


assert (Fit:growth_fits cap stride /\ allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros d [->|[->| ->]];change (dimword 64) with 18446744073709551616;nia. }
destruct Fit as [Fit Large].
assert(Slots:growth_leaf_slots entry tab size pos) by (split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(grown_node_table_layout entry z tab heap next size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap next cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n next));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).

destruct(finish_leaf_layout pre fin tab next (n2w 0) (next+n2w 1)%w size stride heap ns ord pos (2*cap) value ret
Cp Tp (bind_same _ _ _) Vp Header Lz ltac:(lia) ltac:(lia) Tail) as (Id & Gl & Hf & Lf).
exists ns,ord,stop;split;[exact Id|split;[change(heap_ptr_at fin stop);unfold heap_ptr_at;rewrite Gl;exact Hz|auto]].
Qed.
End Qz540.

Module Qz541.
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
Definition different_keys {F} (s:state 64 F) (a b:word 64) size :=
exists i x y,i<size /\ loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\x<>y.
Lemma aligned_byte_read {F} (s:state 64 F) p w j:
aligned 3 p ->memaddrs s p ->memory s p=Word w ->j<8 ->
loaded_byte s(p+n2w j)%w=Some(get_byte(n2w j)w(be s)).
Proof.
intros Align Dom Cell J.
assert(A:byte_align(p+n2w j)%w=p).
{ apply(align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact J|change(j<18446744073709551616);lia]]. }
apply aligned_iff in Align;change(w2n p mod 8=0) in Align.
assert(L:w2n(p+n2w j)%w mod 8=j).
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64) with 18446744073709551616.
pose proof(w2n_lt p) as Fit;change(w2n p<18446744073709551616) in Fit.
rewrite (N.mod_small j) by lia;rewrite(N.mod_small (w2n p+j)) by lia;rewrite N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
unfold loaded_byte,mem_load_byte;rewrite A,Cell;destruct(classical_dec _);[|contradiction].
f_equal;rewrite <-(get_byte_cycle (p+n2w j)%w _ _ ltac:(change(8<=64);lia));change(dimindex 64/8) with 8;rewrite L;reflexivity.
Qed.
Theorem different_aligned_words {F} (s:state 64 F) a b off size x y:
let p:=(a+n2w off)%w in let q:=(b+n2w off)%w in
off+8<=size ->aligned 3 p ->aligned 3 q ->memaddrs s p ->memaddrs s q ->
memory s p=Word x ->memory s q=Word y ->x<>y ->different_keys s a b size.
Proof.
intros p q Room AP AQ DP DQ X Y Diff.
assert(W:exists j,j<8 /\get_byte(n2w j)x(be s)<>get_byte(n2w j)y(be s)).
{ apply NNPP;intro None;apply Diff;apply(word_eq_of_get_byte _ _ (be s));[split;[change(8<=64);lia|exists 8;reflexivity]|].
intros j B;apply NNPP;intros Neq;apply None;exists j;auto. }
destruct W as (j & Small & Ne);exists(off+j),(get_byte(n2w j)x(be s)),(get_byte(n2w j)y(be s));rewrite <-word_add_n2w,!WORD_ADD_ASSOC;fold p q.
split;[lia|split;[exact(aligned_byte_read _ _ _ _ AP DP X Small)|split;[exact(aligned_byte_read _ _ _ _ AQ DQ Y Small)|exact Ne]]].
Qed.
End Qz541.

Module Qz542.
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
Lemma mapped_word_aligned w:ordinaryDomain w ->aligned 3 w.
Proof.
unfold ordinaryDomain;intros D;apply pan_globalsProof.in_addresses in D as (i & E & Bound).
change(i<3888119741) in Bound;change(w=(n2w sourceBase+n2w i*n2w 8)%w) in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change(((2701131776+i*8) mod 18446744073709551616) mod 8=0).
rewrite (N.mod_small (2701131776+i*8)) by lia;lia.
Qed.

Definition comparison_load (single:bool)(a:exp 64):=if single then LoadByte a else panLang.Load One a.
Lemma compared_load_mismatch {F} (s:state 64 F) a b size off (single:bool) lhs rhs x y:
memaddrs s=ordinaryDomain ->off+(if single then 1 else 8)<=size ->
eval s lhs=Some(ValWord(a+n2w off)%w) ->eval s rhs=Some(ValWord(b+n2w off)%w) ->
eval s(comparison_load single lhs)=Some(ValWord x) ->eval s(comparison_load single rhs)=Some(ValWord y) ->
x<>y ->different_keys s a b size.
Proof.
intros Dom Room A B X Y Neq;destruct single;cbn [comparison_load eval] in X,Y;rewrite A in X;rewrite B in Y.
- cbn [ValWord] in X,Y;fold(loaded_byte s(a+n2w off)%w) in X;fold(loaded_byte s(b+n2w off)%w) in Y.
destruct(loaded_byte s(a+n2w off)%w) as [u|] eqn:U;[|discriminate X].
destruct(loaded_byte s(b+n2w off)%w) as [v|] eqn:V;[|discriminate Y].
exists off,u,v;split;[lia|split;[exact U|split;[exact V|]]];intros ->;apply Neq;injection X as <-;injection Y as <-;reflexivity.
- cbn [ValWord mem_load mem_load_f is_wf_shape] in X,Y.
destruct(classical_dec _) as [DA|] in X;[|discriminate X];destruct(classical_dec _) as [DB|] in Y;[|discriminate Y].
assert(C:memory s(a+n2w off)%w=Word x) by (destruct(memory s(a+n2w off)%w);injection X as <-;reflexivity);assert(D:memory s(b+n2w off)%w=Word y) by (destruct(memory s(b+n2w off)%w);injection Y as <-;reflexivity).
exact(different_aligned_words _ _ _ _ _ _ _ Room (mapped_word_aligned _ (eq_ind _ (fun f=>f (a+n2w off)%w) DA _ Dom))
(mapped_word_aligned _ (eq_ind _ (fun f=>f (b+n2w off)%w) DB _ Dom)) DA DB C D Neq).
Qed.
End Qz542.

Module Qz543.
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
Definition reject_if_unequal (x y:exp 64):prog 64:=
If(Cmp NotEqual x y)(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Lemma mismatch_or_tail {F} x y q (s t:state 64 F):
evaluate(Seq(reject_if_unequal x y)q,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
(exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\a<>b) \/
evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(reject_if_unequal _ _)) in Run;
cbn [reject_if_unequal evaluate_body eval] in Run.
destruct(eval s x) as [[[a]| | ]|] eqn:X, (eval s y) as [[[b]| | ]|] eqn:Y;try discriminate Run.
cbn [ValWord word_cmp] in Run;destruct(bool_decide(a=b)) eqn:Eq.
- right;change(evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run;exact Run.
- left;exists a,b;repeat split;intro Same;apply(proj2(bool_decide_spec _)) in Same;congruence.
Qed.
Definition fixed_key_address k off:=if off=?0 then Var Local k else Qz1.increment k(n2w off).
Lemma fixed_key_address_eval {F} (s:state 64 F) k a off:has_word s k a ->
eval s(fixed_key_address k off)=Some(ValWord(a+n2w off)%w).
Proof.
intros A;unfold fixed_key_address;destruct(N.eqb_spec off 0) as [->|D];[rewrite(proj1 WORD_ADD_0);exact A|apply increment_eval,A].
Qed.
Fixpoint fixed_comparisons (rows:list(bool*N)):prog 64:=
match rows with []=>panLang.Return(panLang.Const(n2w 1))|(single,off)::tl=>
Seq(reject_if_unequal(comparison_load single(fixed_key_address(strlit "a")off))
(comparison_load single(fixed_key_address(strlit "b")off)))(fixed_comparisons tl) end.
Definition rows_fit size rows:=forall (single:bool) off,List.In(single,off)rows ->off+(if single then 1 else 8)<=size.
Theorem fixed_comparisons_reject {F} rows (s t:state 64 F) a b size:
rows_fit size rows ->memaddrs s=ordinaryDomain ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
evaluate(fixed_comparisons rows,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction rows as [|[single off] tl IH];intros Fit Dom A B Run.
- cbn [fixed_comparisons] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ exact(compared_load_mismatch _ _ _ _ _ _ _ _ _ _ Dom (Fit _ _ (or_introl eq_refl))
(fixed_key_address_eval s _ a off A)(fixed_key_address_eval s _ b off B) X Y Ne).
+ apply IH;try assumption;intros k idx In;exact(Fit k idx (or_intror In)).
Qed.
End Qz543.

Module Qz544.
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
Definition account_checks:list(bool*N):=[(false,0);(false,8);(true,16);(true,17);(true,18);(true,19)].
Definition storage_checks:list(bool*N):=[(false,0);(false,8);(false,16);(false,24);(false,32);(false,40);(true,48);(true,49);(true,50);(true,51)].
Definition size_guard size:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w size)):exp 64.
Example account_comparison_shape:cmp20=If(size_guard 20)(fixed_comparisons account_checks)panLang.Skip.
Proof. reflexivity. Qed.
Example storage_comparison_shape:cmp52=If(size_guard 52)(fixed_comparisons storage_checks)panLang.Skip.
Proof. reflexivity. Qed.
Lemma fixed_comparisons_exit {F} rows(s t:state 64 F):evaluate(fixed_comparisons rows,s)<>(None,t).
Proof.
induction rows as [|[single off] tl IH];cbn [fixed_comparisons];intro Run.
- rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(reject_if_unequal _ _)) in Run;cbn [evaluate_body reject_if_unequal] in Run.
destruct(eval s _) as [[[w]| | ]|];try discriminate Run;destruct(negb _).
+ rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
+ exact(IH Run).
Qed.
Lemma exit_ignores_tail {F} p q(s:state 64 F):
(forall t,evaluate(p,s)<>(None,t)) ->evaluate(Seq p q,s)=evaluate(p,s).
Proof.
intros Done;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate;
destruct(evaluate(p,s)) as [[r|] u] eqn:E;[reflexivity|contradiction(Done u eq_refl)].
Qed.
Lemma if_one {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 1)) ->evaluate(If g p q,s)=evaluate(p,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body];rewrite E;reflexivity. Qed.
Lemma if_zero {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p q,s)=evaluate(q,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body];rewrite E;reflexivity. Qed.
Lemma seq_from_left {F} p q (s:state 64 F) v:
evaluate(p,s)=v ->(forall t,v<>(None,t)) ->evaluate(Seq p q,s)=v.
Proof. intros E Exit;rewrite exit_ignores_tail;[exact E|rewrite E;exact Exit]. Qed.
Lemma seq_from_skip {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->evaluate(Seq p q,s)=evaluate(q,s).
Proof. intros E;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,E;reflexivity. Qed.
Lemma size_check {F} (s:state 64 F) w k:has_word s(strlit "n")w ->
eval s(size_guard k)=Some(ValWord(if bool_decide(w=n2w k) then n2w 1 else n2w 0)).
Proof. intros N;cbn [size_guard eval];rewrite N;reflexivity. Qed.
Definition aligned_comparisons:=Seq cmp20(Seq cmp32(Seq cmp52
(Seq(chunk ci cn 32(wide_block cmp_parts))(chunk ci cn 8(word_block cmp_parts))))).
Lemma aligned_account_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 20) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons account_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
Lemma aligned_storage_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 52) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons storage_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
change cmp32 with (If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
rewrite storage_comparison_shape;apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
End Qz544.

Module Qz545.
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
Definition indexed_key_address k off:exp 64:=Op Add
(if off=?0 then [Var Local k;Var Local ci] else [Var Local k;Var Local ci;panLang.Const(n2w off)]).
Lemma indexed_key_eval {F} (s:state 64 F) k a i off:has_word s k a ->has_word s ci(n2w i) ->
eval s(indexed_key_address k off)=Some(ValWord(a+n2w(i+off))%w).
Proof.
intros A I;unfold indexed_key_address;destruct(N.eqb_spec off 0) as [->|NZ];cbn [eval extra.OPT_MMAP];rewrite A,I.
- change(Some(ValWord(a+(n2w i+n2w 0))%w)=Some(ValWord(a+n2w(i+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(a+(n2w i+(n2w off+n2w 0)))%w)=Some(ValWord(a+n2w(i+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint streaming_checks (offs:list N) (d:N):prog 64:=
match offs with []=>Assign Local ci (Qz1.increment ci(n2w d))
|off::tl=>Seq(reject_if_unequal(LoadByte(indexed_key_address(strlit "a")off))
(LoadByte(indexed_key_address(strlit "b")off)))(streaming_checks tl d) end.
Definition byte_group:list N:=[0;1;2;3;4;5;6;7].




Lemma streaming_rejection {F} offs (s t:state 64 F) a b d i size:
(forall off,List.In off offs ->off<d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s ci(n2w i) ->
evaluate(streaming_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction offs as [|off tl IH];intros Fit Room Dom A B I Run.
- cbn [streaming_checks] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(is_valid_value _ _ _ _) in Run|];discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ assert(O:off<d) by(apply Fit;left;reflexivity).
exact(compared_load_mismatch s a b size (i+off) true _ _ x y Dom ltac:(change(i+off+1<=size);lia)
(indexed_key_eval _ _ _ _ _ A I)(indexed_key_eval _ _ _ _ _ B I) X Y Ne).
+ apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
End Qz545.

Module Qz546.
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
Lemma different_keys_frame {F} (s t:state 64 F) a b size:state_frame t=state_frame s ->
different_keys t a b size ->different_keys s a b size.
Proof.
intros Fr;unfold different_keys,loaded_byte;rewrite(f_equal (@memory 64 F) Fr:memory t=memory s),
(f_equal (@memaddrs 64 F) Fr:memaddrs t=memaddrs s),(f_equal (@be 64 F) Fr:be t=be s);auto.
Qed.
Lemma comparison_loop_rejection {F} (body:prog 64) offs d full(s t:state 64 F) a b i size:
body=streaming_checks offs d ->(forall off,List.In off offs ->off<d) ->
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
- injection Run as Rv End;subst;exact(streaming_rejection _ (dec_clock s) _ _ _ _ _ _ Fits Room (proj2 Map) A B I Step).
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) body RO (dec_clock s) u _ (proj1 Map) Step) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0) in Same.
eapply(IH (clock u) ltac:(lia) u eq_refl (i+d) (mapped_preserved _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+ unfold has_word;rewrite(framed_sound _ _ FA _ _ _ Step Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End Qz546.

Module Qz547.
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
Theorem memeq_suffix_reject {F} (s t:state 64 F) a b i size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->i<=size ->
size+8<dimword 64 ->cursor s ci cn i size ->
evaluate(scan_suffix ci cn cmp_parts,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Bound Fit Cur Run;destruct comparison_checks as (_ & _ & Group & Last).
set(g:=chunk ci cn 8(byte_block cmp_parts)).
pose proof(comparison_segment i size 8 true _ Bound ltac:(lia) Fit ltac:(discriminate) Group s Cur) as Post.
change(evaluate(Seq g (Seq (While(chunk_guard ci cn 1 false)(last_byte cmp_parts)) (panLang.Return(panLang.Const(n2w 1)))),s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;fold g in Post.
destruct(evaluate(g,s)) as [[r|] u] eqn:Loop.
- injection Run as R End;subst r u.
exact(comparison_loop_rejection (byte_block cmp_parts) byte_group 8 true s t a b i size eq_refl
ltac:(intros off In;cbn [byte_group List.In] in In;lia) eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) Fit M A B Bound Cur Loop).
- unfold g,chunk in Loop;rewrite Loop in Post;specialize(proj2 Post eq_refl) as Next.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While(chunk_guard ci cn 1 false)(last_byte cmp_parts),u)) as [[r|] z] eqn:Tail.
2:{ rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run. }
injection Run as R End;subst r z.
pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) g eq_refl s u _ (proj1 M) Loop) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
refine(comparison_loop_rejection (last_byte cmp_parts) [0] 1 false u t a b (chunk_end i size 8) size eq_refl
ltac:(intros off [Eq|Bad];[subst;reflexivity|contradiction]) eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(auto) ltac:(lia)
(mapped_preserved _ _ _ _ Loop M) _ _ (chunk_end_le _ _ _ Bound) Next Tail).
+ unfold has_word;rewrite(framed_sound (strlit "a") g eq_refl _ _ _ Loop Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "b") g eq_refl _ _ _ Loop Logic.I);exact B.
Qed.
End Qz547.

Module Qz548.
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
Theorem rejected_access_key {F} (s t:state 64 F) a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w size) ->
(size=20 \/size=52) ->evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
different_keys s a b size.
Proof.
intros M A B Len Width Run;rewrite <-cmp_program_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w size)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- destruct Width as [->| ->].
+ rewrite(aligned_account_arm st LS) in Body;destruct(evaluate(fixed_comparisons account_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject account_checks st u a b 20);[intros single off In;cbn [account_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
+ rewrite(aligned_storage_arm st LS) in Body;destruct(evaluate(fixed_comparisons storage_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject storage_checks st u a b 52);[intros single off In;cbn [storage_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body;
apply(memeq_suffix_reject st fin a b 0 size M AS BS (N.le_0_l _) ltac:(destruct Width as [->| ->];reflexivity) (conj(bind_same _ _ _) LS) Body).
Qed.
End Qz548.

Module Qz549.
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
Import Qz532 Qz534 Qz535.
Definition key_bit {F} (s:state 64 F) addr (d:word 64):=
option_map(fun byte=>byte_hit(w2n byte)(w2n d mod 8))(loaded_byte s(addr+n2w(w2n d / 8))%w).
End Qz549.

Module Qz54a.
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
Import Qz521 Qz530 Qz536 Qz53c Qz535 Qz549.
Definition key_above_table (order:word 64) cap key:=w2n order+(cap+1)*8<=w2n(key:word 64).
End Qz54a.

Module Qz54b.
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
Import Qz521 Qz530 Qz536 Qz53c Qz535 Qz549.
Import Qz54a Qz52e Qz84 Qzcb Qzfd Qz187 Qz501.
Lemma leaf_copy_separated {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
locals t=locals s /\ (forall off,off+8<=88 -> gas_cell t tab off=gas_cell s tab off) /\
(forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab -> memory t a=memory s a) /\
Qzcb.work_at s leaf_copy (49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,frame_slot_offset by (pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof (copy_call_fine s leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) size C Len Fit) as Price.
replace (49+96*(size/8+size mod 8)) with (11+(38+96*(size/8+size mod 8))) by lia;exact Price.
Qed.
Lemma constructed_leaf_separated {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab ->~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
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
destruct (leaf_copy_separated two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
Lemma unused_leaf_separated {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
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
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(constructed_leaf_separated pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp
(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) Tail a Above Out Entry CountDist).
Qed.

Definition separated_query (tab order:word 64) cap (key:word 64) size :=
key_above_table order cap key \/ w2n key+size+7<=w2n tab.
Lemma separated_byte_addresses tab nodes order cap key size:
array_ranges tab nodes order cap ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
forall j,j<size ->let a:=byte_align(byte_offset key j) in (w2n nodes<=w2n a \/ w2n a+8<=w2n tab) /\away_from_links tab nodes cap a /\
forall pos,w2n pos<=cap ->a<>order_slot order pos.
Proof.
intros (Header & Room & Lim) Above Fit j J a;unfold separated_query,key_above_table in Above.
assert(Cell:w2n a=(w2n key+j)/8*8) by(unfold a,byte_align;rewrite w2n_align,byte_offset_value by lia;reflexivity).
split;[lia|split;[split|]].
- intros off O Eq;apply(f_equal w2n) in Eq;rewrite(frame_slot_offset tab off ltac:(pose proof(w2n_lt nodes);lia)) in Eq;lia.
- intros idx off B O Eq;apply(f_equal w2n) in Eq;assert(Small:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia) B ltac:(lia)) in Eq;lia.
- intros pos Pos Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Lim Pos) in Eq;lia.
Qed.
Theorem unused_leaf_keeps_separated_query {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->key_bit t key d=key_bit s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(separated_byte_addresses _ _ _ _ _ _ (proj1 Layout) Above Fit j J) as (Lo & (Header & Nodes) & Ord).
pose proof(unused_leaf_separated _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run) as Frame.
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off & In & Eq);apply(Nodes next off Next ltac:(cbn [List.In] in In;lia));exact Eq.
Qed.
End Qz54b.

Module Qz54c.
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

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531.
Lemma split_field_preserved {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j off:
array_ranges tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->off<32 ->
off<>0 ->(off<>8 /\off<>16 \/j<>ni /\j<>p) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes j(n2w off))=memory s(node_field_word nodes j(n2w off)).
Proof.
intros (Low & Room & Limit) BI BL BN BP BJ Small NZ Kind T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (node_field_word nodes j(n2w off))) as [Same|(w & Val & In)];[exact Same|exfalso].
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>node_field_word nodes j(n2w off)) by
(apply(header_outside_nodes tab nodes cap j (n2w off) 56 Sep BJ);[rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]|reflexivity]).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply (f_equal fst) in Eq;cbn [fst] in Eq.
all:try contradiction.
all:match type of Eq with node_field_word _ ?i (n2w ?k)=_=>pose proof(node_address_unique nodes order cap i j k off Room ltac:(assumption) BJ ltac:(reflexivity) Small Eq) as [EI EO];intuition congruence end.
Qed.
End Qz54c.

Module Qz54d.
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




Lemma link_value {F} (s:state 64 F) nodes i off w:node_link s nodes i off w ->node_word s nodes i off=w.
Proof. unfold node_link,node_word;intros E;rewrite E;reflexivity. Qed.
End Qz54d.

Module Qz54e.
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

Import Qz512 Qz505 Qz527 Qz528.
Import Qzdf Qz42.
Definition root_bindings {F} (s:state 64 F) tab ni:=
has_word s(strlit "t")tab /\has_word s(strlit "ni")ni /\has_word s(strlit "p")(n2w 0).
Definition publishes_root {F} p tab ni:=forall(s t:state 64 F) ret,root_bindings s tab ni ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 56=Word ni.
Lemma root_seq_prefix {F} head tail tab ni:
all_returns(fun _=>false)head=true ->
framed(strlit "t")head=true ->framed(strlit "ni")head=true ->framed(strlit "p")head=true ->
@publishes_root F tail tab ni ->@publishes_root F (Seq head tail) tab ni.
Proof.
intros No FT FI FP Post s t ret (T & I & P) Run.
destruct(seq_return_after head tail s t ret (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) head No) Run)
as (u & H & E);apply(Post u t ret);[|exact E].
unfold root_bindings,has_word in *;rewrite(framed_sound _ _ FT s u None H Logic.I),
(framed_sound _ _ FI s u None H Logic.I),(framed_sound _ _ FP s u None H Logic.I);auto.
Qed.
Definition publish_choice:=site [right_seq;right_seq;right_seq;right_seq] relink_fields.
Lemma publish_choice_root {F} tab ni:@publishes_root F publish_choice tab ni.
Proof.
intros s t ret (T & I & P) Run.
change(evaluate(Seq (site [left_seq] publish_choice) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(seq_return_after _ _ _ _ _ (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) (site [left_seq] publish_choice) eq_refl) Run)
as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;destruct(_<=?_) in Done;[injection Done as _ <-|discriminate Done].
change(evaluate(If (Cmp Equal (Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(Qz1.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site [left_seq] publish_choice with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u)) in Write.
rewrite evaluate_eqn in Write;cbn [evaluate_body eval] in Write;rewrite P in Write.
change(evaluate(Store(Qz1.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")),s)=(None,u)) in Write.
exact(proj1(proj2(stored_word s u _ (Var Local(strlit "ni")) _ _ (increment_eval _ _ _ (n2w 56) T) I Write))).
Qed.
Lemma returning_relink_fields_root {F} tab ni:@publishes_root F relink_fields tab ni.
Proof.
let p:=eval cbv [relink_fields insertion_relink insertion_internal insertion_allocations site function_body guestFn_htab_set panLang.body] in relink_fields in change(@publishes_root F p tab ni).
do 4 (apply root_seq_prefix;[reflexivity|reflexivity|reflexivity|reflexivity|]).
apply publish_choice_root.
Qed.
Theorem returning_root_relink {F} (s t:state 64 F) tab nodes ni ret:
root_bindings s tab ni ->eval s(table_arg 40)=Some(ValWord nodes) ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 56=Word ni.
Proof.
intros (T & I & P) Read Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
eapply returning_relink_fields_root;[|exact Run];unfold root_bindings;repeat split;apply bind_other;[discriminate|exact T|discriminate|exact I|discriminate|exact P].
Qed.
End Qz54e.

Module Qz54f.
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
Import Qz52c.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz521 Qz531.
Lemma relink_order_frame {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(order_slot order j)=memory s(order_slot order j).
Proof.
intros Layout BI BL BN BP BJ T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (order_slot order j)) as [Same|(w & Val & In)];[exact Same|exfalso].
pose proof Layout as (Low & Room & Limit).
assert(Hdr:(tab+n2w 56)%w<>order_slot order j).
{ intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Limit BJ) in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64)) with 56 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia. }
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:first[contradiction|match type of Eq with node_field_word _ ?i (n2w ?k)=_=>exact(proj1(compacted_node_separate tab nodes order cap i i j k Layout ltac:(assumption) ltac:(assumption) BJ ltac:(reflexivity)) Eq) end].
Qed.
End Qz54f.

Module Qz550.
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
Lemma initialize_node_domains {F} fields (s t:state 64 F) nodes idx bit ret:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k(map fst fields) ->memaddrs s(node_field_word nodes idx(n2w k)).
Proof.
revert s;induction fields as [|[off use_bit] tl IH];intros s Ns I Bit Run k In;[contradiction|].
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Body).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Lu.
destruct In as [<-|In].
- assert(V:eval s(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0))) by(destruct use_bit;[exact Bit|reflexivity]).
exact(proj1(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w off) Ns I) V Put)).
- rewrite <-(proj1(evaluate_invariants _ _ _ _ Put)).
apply(IH u ltac:(unfold has_word;rewrite Lu;exact Ns) ltac:(unfold has_word;rewrite Lu;exact I) ltac:(unfold has_word;rewrite Lu;exact Bit) Body k In).
Qed.
Theorem unused_internal_domains {F} (s t:state 64 F) tab nodes next cap bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next cap ->w2n next<=w2n cap ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes next(n2w k)).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocate_unused_node entry z tab next cap id eq_refl Head Bound Call) as (-> & Count & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w) by(intro Eq;pose proof(proj1(offset_equal tab 40 64 ltac:(reflexivity) ltac:(reflexivity)) Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->);change(eval pre(table_arg 40)=Some v) in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")next) by apply bind_same.
intros k In;change(memaddrs entry(node_field_word nodes next(n2w k)));rewrite <-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(node_field_word nodes next(n2w k))).
apply(initialize_node_domains internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init k In).
Qed.
End Qz550.

Module Qz551.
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
Import Qz530 Qz52c Qz521 Qz505.
Theorem unused_leaf_old_records {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros M T V H B P Lay Run;pose proof(unused_leaf_other _ _ _ _ _ _ _ _ _ _ _ _ _ M T V H B P Lay Run) as Keep.
pose proof(proj1 Lay) as R;pose proof R as (Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off) by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64) with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w) by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(node_field_word nodes i(n2w off))) by(rewrite(bounded_node_field nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(compacted_node_separate tab nodes order cap i i pos off R I I ltac:(lia) Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros (k & In & Eq);apply D;exact(proj1(node_address_unique nodes order cap i next off k NR I B Small ltac:(cbn [List.In] in In;lia) Eq)).
- intros j Earlier;assert(J:w2n j<=cap) by lia.
assert(Adr:w2n(order_slot order j)=w2n order+w2n j*8) by exact(order_slot_unsigned _ _ _ OR J).
assert(A:w2n nodes<=w2n(order_slot order j)) by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+ intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k R B B J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
+ intro Eq;apply(f_equal w2n) in Eq;rewrite Adr,(order_slot_unsigned _ pos _ OR ltac:(lia)) in Eq;lia.
Qed.
End Qz551.

Module Qz552.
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
Theorem unused_leaf_header_slot {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall off w,off+8<=88 ->off<>24 ->off<>64 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w.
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
intros off w Limit CountOff NextOff Slot.
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) as Lp.
destruct(leaf_construction_header_result pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Lp Tail) as (_ & Frame).
destruct(Post off w Limit NextOff Slot) as (Domain & Cell).
split;[change(memaddrs fin (tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Domain|change(gas_cell fin tab off=Word w);rewrite Frame by assumption;exact Cell].
Qed.
End Qz552.

Module Qz553.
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
Lemma old_splice_edge {F} (s t:state 64 F) tab nodes order cap ni nl n p ret i off child:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n i<=cap ->
i<>ni ->(off=8 \/off=16) ->valid_field s nodes i off child ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes i off child \/(i=p /\valid_field t nodes i off ni).
Proof.
intros (Hdr & Room & Lim) BI BL BN BP Index Fresh O (V & D) T Read I L N P Run.
assert(D':memaddrs t(node_field_word nodes i(n2w off))) by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run(node_field_word nodes i(n2w off))) as [Same|(w & Hit & In)].
{ left;split;[unfold node_link;rewrite Same;exact V|exact D']. }
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;pose proof(f_equal snd Eq) as W;apply(f_equal fst) in Eq;cbn [snd] in W;cbn [fst] in Eq;subst w.
all:try match type of Eq with node_field_word _ ?idx(n2w ?k)=_ =>
destruct(node_address_unique nodes order cap idx i k off Room ltac:(assumption) Index ltac:(reflexivity) ltac:(lia) Eq) as (Same & Offset);
first[solve[exfalso;intuition congruence]|right;split;[symmetry;exact Same|split;assumption]] end.
exfalso;apply(header_outside_nodes tab nodes cap i(n2w off)56 Sep Index);[destruct O as [->| ->];reflexivity|reflexivity|exact Eq].
Qed.
End Qz553.

Module Qz554.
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
Import Qz553.
Definition inserted_live (live:word 64->Prop) ni nl i:=live i \/i=ni \/i=nl.
Definition inserted_tag (tag:word 64->word 64) ni nl d bits i:=
if decide(i=ni) then d else if decide(i=nl) then bits else tag i.
Theorem general_splice_ordered {F} (s t:state 64 F) tab nodes order cap ni nl n p d bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->ordered_nodes s nodes bits live tag ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
ordered_nodes t nodes bits(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP Fresh Free Sub Bound Parent Strict Tree NT LT D8 D16 T Read I L N P Run.
pose proof(Bound n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as End.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
assert(Tags:forall i v,w2n i<=cap ->valid_field s nodes i 24 v ->valid_field t nodes i 24 v).
{ intros i v B (Val & M);split;[unfold node_link;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 24 Range BI BL BN BP B eq_refl ltac:(discriminate) ltac:(left;split;discriminate) T Read I L N P Run);exact Val|rewrite Dom;exact M]. }
set(live':=inserted_live live ni nl);set(tag':=inserted_tag tag ni nl d bits).
assert(Old:forall i,live i ->tag' i=tag i) by(intros i V;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(Leaf:tag' nl=bits) by(unfold tag',inserted_tag;repeat destruct(decide _);congruence).
assert(VI:live' ni) by(unfold live',inserted_live;auto).
assert(VL:live' nl) by(unfold live',inserted_live;auto).
assert(VN:live' n) by(unfold live',inserted_live;auto).
intros i [Live|[->| ->]].
- rewrite Old by exact Live;destruct(Tree i Live) as (Tag & Upper & Children).
split;[apply Tags;[apply Bound;exact Live|exact Tag]|split;[exact Upper|]].
intro Branch;destruct(Children Branch) as (l & h & EL & EH & LL & LH & LtL & LtH).
assert(Child:forall off c,off=8 \/off=16 ->valid_field s nodes i off c ->live c ->w2n(tag i)<w2n(tag c) ->
exists child,valid_field t nodes i off child /\ live' child /\w2n(tag i)<w2n(tag' child)).
{ intros off c Port Field LC Lt;destruct(old_splice_edge s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP (Bound i Live)
ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact Live) Port Field T Read I L N P Run) as [Same|(-> & Replacement)].
- exists c;rewrite Old by exact LC;unfold live',inserted_live;auto.
- exists ni;rewrite New;auto. }
destruct(Child 8 l (or_introl eq_refl) EL LL LtL) as (l' & Left & LLive & Lrank).
destruct(Child 16 h (or_intror eq_refl) EH LH LtH) as (h' & Right & HLive & Hrank).
exists l',h';auto 8.
- rewrite New;split;[exact(Tags _ _ BI NT)|split;[lia|intros _]].
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist
ltac:(intro Eq;apply Fresh;rewrite Eq;exact Sub) ltac:(intro Eq;apply Free;rewrite Eq;exact Sub) NP T Read I L N P Run) as (_ & _ & _ & Branches & _).
destruct Branches as [(A & B)|(A & B)];[exists nl,n|exists n,nl];rewrite Leaf,(Old n Sub);unfold valid_field;rewrite Dom;intuition lia.
- rewrite Leaf;split;[exact(Tags _ _ BL LT)|split;[reflexivity|contradiction]].
Qed.
End Qz554.

Module Qz555.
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

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531.
Lemma split_parent_preserved {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j:
array_ranges tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->j<>ni ->j<>nl ->j<>n ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes j(n2w 0))=memory s(node_field_word nodes j(n2w 0)).
Proof.
intros (Low & Room & Limit) BI BL BN BP BJ DI DL DN T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (node_field_word nodes j(n2w 0))) as [Same|(w & Val & In)];[exact Same|exfalso].
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>node_field_word nodes j(n2w 0)) by
(apply(header_outside_nodes tab nodes cap j (n2w 0) 56 Sep BJ);reflexivity).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply (f_equal fst) in Eq;cbn [fst] in Eq.
all:try contradiction.
all:match type of Eq with node_field_word _ ?i (n2w ?k)=_=>pose proof(node_address_unique nodes order cap i j k 0 Room ltac:(assumption) BJ ltac:(reflexivity) ltac:(reflexivity) Eq) as [EI EO];intuition congruence end.
Qed.
End Qz555.

Module Qz556.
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
Import Qz553.
Import Qz554 Qz555.
Definition splice_root (p ni root:word 64):=if decide(p=n2w 0) then ni else root.
Theorem general_splice_rollback {F} (s t:state 64 F) tab nodes order root cap ni nl n p d bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->nl<>p ->~live ni ->~live nl ->live n ->
(p=n2w 0 ->n=root) ->(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->
rollback_tree s nodes root bits cap live tag ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
rollback_tree t nodes(splice_root p ni root)bits cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP LP Fresh Free Sub Top Parent Strict (Tree & Root & Bounds & Leaves) NT LT Ord D8 D16 T Read I L N P Run.
pose proof(Bounds n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as Width.
assert(DN:ni<>n) by(intro Eq;apply Fresh;rewrite Eq;exact Sub).
assert(LN:nl<>n) by(intro Eq;apply Free;rewrite Eq;exact Sub).
pose proof(general_splice_ordered s t tab nodes order cap ni nl n p d bits live tag ret Range BI BL BP Dist NP Fresh Free Sub Bounds Parent Strict Tree NT LT D8 D16 T Read I L N P Run) as NewOrder.
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist DN LN NP T Read I L N P Run) as (Pi & Pl & Pc & _).
set(tag':=inserted_tag tag ni nl d bits);set(live':=inserted_live live ni nl).
assert(Original:forall i,live i ->tag' i=tag i) by(intros i V;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(OldParent:forall i,live i ->i<>n ->node_word t nodes i 0=node_word s nodes i 0).
{ intros i V Diff;unfold node_word;rewrite(split_parent_preserved s t tab nodes order cap ni nl n p ret i Range BI BL BN BP (Bounds i V)
ltac:(intro E;apply Fresh;rewrite <-E;exact V) ltac:(intro E;apply Free;rewrite <-E;exact V) Diff T Read I L N P Run);reflexivity. }
assert(Position:forall i,w2n i<=cap ->i<>ni ->i<>p ->node_word t nodes i 16=node_word s nodes i 16).
{ intros i B Fst Snd;unfold node_word;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 16 Range BI BL BN BP B
eq_refl ltac:(discriminate) (or_intror(conj Fst Snd)) T Read I L N P Run);reflexivity. }
assert(NewParent:live' ni /\tag' ni<>bits /\w2n(node_word t nodes ni 0)<=cap).
{ rewrite New,(link_value _ _ _ _ _ Pi);split;[unfold live',inserted_live;auto|split;[intros Eq;rewrite Eq in Strict;lia|exact BP]]. }
split;[exact NewOrder|split].
- unfold live',splice_root,inserted_live;destruct(decide(p=n2w 0));auto.
- split;[intros i [V|[->| ->]];auto|].
intros i [V|[->| ->]] isLeaf.
+ rewrite(Original i V) in isLeaf;destruct(Leaves i V isLeaf) as (OrderI & Par).
assert(NotP:i<>p) by(intro Eq;subst i;specialize(Parent V);rewrite isLeaf in Parent;lia).
rewrite(Position i (Bounds i V) ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact V) NotP);split;[exact OrderI|intro Different].
destruct(decide(i=n)) as [->|Other].
* rewrite(link_value _ _ _ _ _ Pc);exact NewParent.
* assert(NotRoot:i<>root).
{ unfold splice_root in Different;destruct(decide(p=n2w 0)) as [Zero|];[rewrite <-(Top Zero);exact Other|exact Different]. }
destruct(Par NotRoot) as (VP & Branch & Grand).
rewrite(OldParent i V Other);set(pa:=node_word s nodes i 0) in *.
split;[unfold live',inserted_live;auto|split;[rewrite(Original pa VP);exact Branch|]].
destruct(decide(pa=n)) as [->|Ne];[rewrite(link_value _ _ _ _ _ Pc);exact BI|rewrite(OldParent pa VP Ne);exact Grand].
+ rewrite New in isLeaf;rewrite isLeaf in Strict;lia.
+ rewrite(Position nl BL ltac:(congruence) LP);split;[exact Ord|intro Diff;rewrite(link_value _ _ _ _ _ Pl);exact NewParent].
Qed.
End Qz556.

Module Qz557.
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
Lemma break_at_split {F} (s t:state 64 F) nodes i d b:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->valid_field s nodes i 24 b ->
evaluate(insert_body,s)=(Some panSem.Break,t) ->w2n d<=w2n b.
Proof.
intros B I D (V & Dom) E.
pose proof(node_read s nodes i 24 _ b B I V Dom) as Read.
let literal:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Read;rewrite Read in E.
destruct (bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set (inner:=st) in *;destruct (evaluate(Seq p q,inner)) as [out z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Bi:has_word inner (strlit "b") b) by apply bind_same.
assert (Di:has_word inner (strlit "d") d) by (apply bind_other;[discriminate|exact D]).
fold before_diff_test in Body;rewrite (before_diff_eval _ _ _ Bi Di) in Body.
destruct(N.ltb_spec(w2n b)(w2n d)) as [Lower|Stop];[|exact Stop].
change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body;cbn [ValWord] in Body;
change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ Body) end.
Qed.
End Qz557.

Module Qz558.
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
Definition insertion_parent (live:word 64->Prop)(tag:word 64->word 64)(edge:word 64->word 64->Prop)(root d p i:word 64):=
(p=n2w 0 /\ i=root) \/ (live p /\ w2n(tag p)<w2n d /\edge p i).
Definition known_edges {F} (s:state 64 F) nodes (bits:word 64)(live:word 64->Prop)(tag:word 64->word 64) (edge:word 64->word 64->Prop):=
forall p i,live p ->tag p<>bits ->(node_link s nodes p 8 i \/node_link s nodes p 16 i) ->edge p i.
Theorem bracketed_insert_walk {F} (s t:state 64 F) nodes root d bits live tag edge:
(forall i,live i ->i<>n2w 0) ->ordered_nodes s nodes bits live tag ->known_edges s nodes bits live tag edge ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "d")d ->w2n d<=w2n bits ->
(exists i p,has_word s(strlit "n")i /\live i /\has_word s(strlit "p")p /\insertion_parent live tag edge root d p i) ->
evaluate(insert_loop,s)=(None,t) ->exists i p,has_word t(strlit "n")i /\live i /\has_word t(strlit "p")p /\
insertion_parent live tag edge root d p i /\w2n d<=w2n(tag i).
Proof.
intros NZ;remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> Tree Edges B D Cut (i & p & I & Live & P & Parent) Run.
rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run;destruct(bool_decide(i=n2w 0)) eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;destruct(clock s=?0) eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(insert_body,dec_clock s)) as [rr u] eqn:E in Run.
destruct(Tree i Live) as (Tag & Width & Children).
assert(Repeat:repeats_loop rr=true ->exists j,live j /\edge i j /\w2n(tag i)<w2n d /\
u=set_var(strlit "n")(ValWord j)(set_var(strlit "p")(ValWord i)(dec_clock s))).
{ intros Rep;destruct(decide(tag i=bits)) as [Leaf|Branch].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i rr B I D Tag ltac:(rewrite Leaf;lia) E Rep) as (Lt & _);rewrite Leaf in Lt;lia.
- destruct(Children Branch) as (l & h & L & H & VL & VH & _).
destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) l h rr B I D Tag ltac:(auto) E Rep) as (Lt & [Left|Right]).
+ exists l;split;[exact VL|split;[apply Edges;[exact Live|exact Branch|left;exact(proj1 L)]|auto]].
+ exists h;split;[exact VH|split;[apply Edges;[exact Live|exact Branch|right;exact(proj1 H)]|auto]]. }
assert(Again:repeats_loop rr=true ->evaluate(insert_loop,u)=(None,t) ->exists i p,has_word t(strlit "n")i /\live i /\has_word t(strlit "p")p /\
insertion_parent live tag edge root d p i /\w2n d<=w2n(tag i)).
{ intros Rep Next;pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(Decrease:clock u<clock s) by lia.
destruct(Repeat Rep) as (j & V & Link & Lt & ->).
eapply(IH _ Decrease _ eq_refl Tree Edges);[apply bind_other;[discriminate|apply bind_other;[discriminate|exact B]]|apply bind_other;[discriminate|apply bind_other;[discriminate|exact D]]|exact Cut| |exact Next].
exists j,i;split;[apply bind_same|split;[exact V|split;[apply bind_other;[discriminate|apply bind_same]|right;auto]]]. }
destruct rr as [[]|];try discriminate Run;try solve[apply Again;[reflexivity|exact Run]].
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|split;[exact Parent|exact(break_at_split (dec_clock s) u nodes i d (tag i) B I D Tag E)]]]].
- unfold has_word;rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I.
- unfold has_word;rewrite(insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P.
Qed.
End Qz558.

Module Qz559.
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

Import Qz558 Qz53d Qz18a Qz182 Qz4d Qz8f Qz54.
Definition recorded_edge {F}(s:state 64 F) nodes (p i:word 64):=node_link s nodes p 8 i \/node_link s nodes p 16 i.
End Qz559.

Module Qz55a.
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

Import Qz505 Qz527 Qz528.
Import Qzdf Qz42.
Import Qz54e Qz511 Qz512.
Fixpoint sequence_prefix (k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq h t=>Seq h(sequence_prefix n t)|_,_=>panLang.Skip end.
Fixpoint sequence_rest (k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq _ t=>sequence_rest n t|_,_=>p end.
Lemma cut_sequence {F} k p (s:state 64 F):
evaluate(Seq(sequence_prefix k p)(sequence_rest k p),s)=evaluate(p,s).
Proof.
revert p s;induction k as [|k IH];intros p s.
- cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity.
- destruct p;try solve[cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity].
cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq(Seq _ _) _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Seq p1 _)),(evaluate_eqn(Seq p1 p2));cbn [evaluate_body];rewrite !fix_clock_evaluate.
destruct(evaluate(p1,s)) as [[r|] u];[reflexivity|pose proof(IH p2 u) as K;rewrite(evaluate_eqn(Seq _ _)) in K;cbn [evaluate_body] in K;rewrite fix_clock_evaluate in K;exact K].
Qed.
Definition splice_prefix:=sequence_prefix 4 relink_fields.
Theorem before_publish_choice {F} (s t:state 64 F) ret:
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(splice_prefix,s)=(None,u) /\evaluate(publish_choice,u)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite <-(cut_sequence 4 relink_fields s) in Run.
apply(seq_return_after splice_prefix publish_choice s t ret (all_returns_sound(fun _=>false)(fun _=>False)ltac:(intros;discriminate)splice_prefix eq_refl) Run).
Qed.
Example reflected_prefix_writes:scalar_writes splice_prefix=Some(firstn 7 relink_write_terms).
Proof. vm_compute;reflexivity. Qed.
End Qz55a.

Module Qz55b.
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
Theorem splice_prefix_footprint {F} (s t:state 64 F) tab nodes ni nl n p:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(splice_prefix,s)=(None,t) ->locals t=locals s /\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(firstn 7(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(firstn 7 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(firstn 7(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [firstn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [firstn List.In];tauto]].
}
destruct(scalar_writes_sound _ _ reflected_prefix_writes s t _ _ Facts Run) as (Mem & Loc);auto.
Qed.
Lemma splice_keeps_parent {F} (s u:state 64 F) tab nodes order cap ni nl n p:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->p<>ni ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(splice_prefix,s)=(None,u) ->
locals u=locals s /\ (forall off,off=8 \/off=16 ->memory u(node_field_word nodes p(n2w off))=memory s(node_field_word nodes p(n2w off))) /\
gas_cell u tab 56=gas_cell s tab 56.
Proof.
intros (Hdr & Room & Lim) BI BL BN BP Diff T Ns I L N P Run;destruct(splice_prefix_footprint _ _ _ _ _ _ _ _ T Ns I L N P Run) as (Loc & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
split;[exact Loc|split].
- intros off O;destruct(Mem(node_field_word nodes p(n2w off))) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:match type of Eq with node_field_word _ ?j(n2w ?k)=_=>destruct(node_address_unique nodes order cap j p k off Room ltac:(assumption) BP ltac:(reflexivity) ltac:(lia) Eq);intuition congruence end.
- destruct(Mem(tab+n2w 56)%w) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:match type of Eq with node_field_word _ ?j ?k=_=>apply(header_outside_nodes tab nodes cap j k 56 Sep ltac:(assumption) ltac:(reflexivity) ltac:(reflexivity));symmetry;exact Eq end.
Qed.
End Qz55b.

Module Qz55c.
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

Import Qz512 Qz505 Qz527 Qz528.
Import Qzdf Qz42.
Import Qz54e Qz55a Qz529 Qz151 Qz55b.
Definition publish_offset (left old:word 64):N:=if decide(left=old) then 8 else 16.

Lemma publish_choice_parent {F} (s t:state 64 F) nodes ni n p left ret:
p<>n2w 0 ->has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->valid_field s nodes p 8 left ->
evaluate(publish_choice,s)=(Some(panSem.Return ret),t) ->
forall cell,memory t cell=apply_word(node_field_word nodes p(n2w(publish_offset left n)))ni(memory s)cell.
Proof.
intros NZ Nodes I N P [L D] Run cell.
change(evaluate(Seq (site [left_seq] publish_choice) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(seq_return_after _ _ _ _ _ (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) (site [left_seq] publish_choice) eq_refl) Run) as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;destruct(_<=?_) in Done;[injection Done as _ <-|discriminate Done].
change(evaluate(If (Cmp Equal (Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(Qz1.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site [left_seq] publish_choice with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u)) in Write.
rewrite evaluate_eqn in Write;cbn [evaluate_body eval] in Write;rewrite P in Write;cbn [ValWord word_cmp] in Write.
assert(E:bool_decide(p=n2w 0)=false) by(unfold bool_decide;destruct(decide _);congruence);rewrite E in Write.
change(evaluate(If(Cmp Equal (panLang.Load One(node_field_address(strlit "p")(n2w 8)))(Var Local(strlit "n")))
(Store(node_field_address(strlit "p")(n2w 8))(Var Local(strlit "ni")))
(Store(node_field_address(strlit "p")(n2w 16))(Var Local(strlit "ni"))),s)=(None,u)) in Write.
rewrite evaluate_eqn in Write;cbn [evaluate_body] in Write.
pose proof(node_read s nodes p 8 _ left Nodes P L D) as Read.
cbn [eval] in Write;cbn [eval] in Read;rewrite Read,N in Write;cbn [ValWord word_cmp] in Write.
unfold publish_offset;unfold bool_decide in Write;destruct(decide(left=n)).
all:match goal with |-context[node_field_word _ _ (n2w ?off)] =>
let A:=constr:(node_field_eval s (strlit "p") nodes p (n2w off) Nodes P) in
destruct(stored_word s u _ (Var Local(strlit "ni")) _ _ A I Write) as (_ & Hit & Miss) end.
- unfold apply_word;destruct(decide(cell=node_field_word nodes p(n2w 8))) as [At|Away];[rewrite At;exact Hit|apply Miss;exact Away].
- unfold apply_word;destruct(decide(cell=node_field_word nodes p(n2w 16))) as [At|Away];[rewrite At;exact Hit|apply Miss;exact Away].
Qed.
End Qz55c.

Module Qz55d.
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

Import Qz512 Qz505 Qz527 Qz528.
Import Qzdf Qz42.
Import Qz54e Qz55a Qz529 Qz151 Qz55b.
Import Qz55c Qz52c.
Theorem returning_parent_edges {F} (s t:state 64 F) tab nodes order cap ni nl n p left ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
p<>ni ->p<>n2w 0 ->has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
valid_field s nodes p 8 left ->evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 56=gas_cell s tab 56 /\
(forall off,off=8 \/off=16 ->
memory t(node_field_word nodes p(n2w off))=
if decide(off=publish_offset left n) then Word ni else memory s(node_field_word nodes p(n2w off))).
Proof.
intros Range BI BL BN BP Fresh NZ T Ns I L N P [Link Domain] Run.
destruct(before_publish_choice _ _ _ Run) as (u & Prep & Pub).
destruct(splice_keeps_parent _ _ _ _ _ _ _ _ _ _ Range BI BL BN BP Fresh T Ns I L N P Prep) as (Loc & Fields & Root).
assert(B:forall key w,has_word s key w->has_word u key w) by(unfold has_word;intros;rewrite Loc;assumption).
assert(V:valid_field u nodes p 8 left).
{ split;[unfold node_link;rewrite Fields;auto|rewrite(proj1(evaluate_invariants _ _ _ _ Prep));exact Domain]. }
pose proof(publish_choice_parent _ _ _ _ _ _ _ _ NZ (B _ _ Ns)(B _ _ I)(B _ _ N)(B _ _ P)V Pub) as Update.
destruct Range as (Hdr & Room & Lim).
assert(Off:publish_offset left n<32) by(unfold publish_offset;destruct(decide _);reflexivity).
assert(Small:w2n(n2w(publish_offset left n):word 64)=publish_offset left n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(publish_offset left n<18446744073709551616);lia]).
split.
- unfold gas_cell in *;rewrite Update;unfold apply_word;destruct(decide _) as [Eq|];[|exact Root].
exfalso;apply(header_outside_nodes tab nodes cap p (n2w(publish_offset left n)) 56);[unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact BP|lia|reflexivity|exact Eq].
- intros off O;rewrite Update;unfold apply_word.
destruct(decide(off=publish_offset left n)) as [->|Diff].
+ destruct(decide _);congruence.
+ destruct(decide _) as [Eq|];[|apply Fields;exact O].
exfalso;apply Diff;exact(proj2(node_address_unique nodes order cap p p off (publish_offset left n) Room BP BP ltac:(lia) Off Eq)).
Qed.
End Qz55d.

Module Qz55e.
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

Import Qz512 Qz505 Qz527 Qz528.
Import Qzdf Qz42.
Import Qz54e Qz55a Qz529 Qz151 Qz55b.
Import Qz55c Qz52c.
Import Qz55d.
Theorem insertion_parent_edges {F} (s t:state 64 F) tab nodes order cap ni nl n p left ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
p<>ni ->p<>n2w 0 ->has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
valid_field s nodes p 8 left ->evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 56=gas_cell s tab 56 /\
(forall off,off=8 \/off=16 ->
memory t(node_field_word nodes p(n2w off))=
if decide(off=publish_offset left n) then Word ni else memory s(node_field_word nodes p(n2w off))).
Proof.
intros Range BI BL BN BP Fresh NZ T Read I L N P Field Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
exact(returning_parent_edges mid t tab nodes order cap ni nl n p left ret Range BI BL BN BP Fresh NZ
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact L])
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Field Run).
Qed.
End Qz55e.

Module Qz55f.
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
Import Qz556 Qz554 Qz558 Qz559 Qz55e.
Theorem general_splice_indexed {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->(forall i,live i ->i<>n2w 0) ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\(live i \/i=nl)) ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
indexed_rollback_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits (Layout & BI & Count & _ & _ & _ & Len & _ & Ns0 & Ns & C & O) Root Tree NZ BL Dist IZ LZ Fresh Free Sub Par Strict TI TL Ord D8 D16 Entries T I L N P Run.
pose proof Tree as (Ordered & Top & Bounds & _);pose proof(Bounds n Sub) as BN.
assert(Cases:(p=n2w 0 /\n=root) \/(live p /\w2n(tag p)<w2n d)) by(destruct Par as [X|(V & Cut & _)];auto).
assert(BP:w2n p<=cap) by(destruct Cases as [(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p) by(destruct Cases as [(-> & _)|(V & _)];[exact IZ|intro E;apply Fresh;rewrite E;exact V]).
assert(LP:nl<>p) by(destruct Cases as [(-> & _)|(V & _)];[exact LZ|intro E;apply Free;rewrite E;exact V]).
pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) as Read.
pose proof(general_splice_rollback s t tab nodes order root cap ni nl n p d bits live tag ret Layout BI BL BP Dist NP LP Fresh Free Sub
ltac:(intro Z;destruct Cases as [(_ & ->)|(V & _)];[reflexivity|contradiction(NZ _ V Z)])
ltac:(intro V;destruct Cases as [(Z & _)|(_ & Cut)];[contradiction(NZ _ V Z)|exact Cut])
Strict Tree TI TL Ord D8 D16 T Read I L N P Run) as NewTree.
assert(Pub:gas_cell t tab 56=Word(splice_root p ni root)).
{ unfold splice_root;destruct(decide(p=n2w 0)) as [Z|Nonzero].
- apply(returning_root_relink s t tab nodes ni ret);[unfold root_bindings;rewrite <-Z;auto|exact Read|exact Run].
- destruct Cases as [(Z & _)|(V & Cut)];[contradiction|].
assert(Branch:tag p<>bits) by(intro E;rewrite E in Cut;pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(Ordered p V) as (_ & _ & Children);destruct(Children Branch) as (l & h & Left & _).
rewrite(proj1(insertion_parent_edges s t tab nodes order cap ni nl n p l ret Layout BI BL BN BP ltac:(congruence) Nonzero T Read I L N P Left Run));exact(proj2 Root). }
assert(Binds:forall k,List.In k link_indices ->exists i,has_word s k i /\w2n i<=cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction;eexists;split;[exact I|exact BI|exact L|exact BL|exact N|exact BN|exact P|exact BP]. }
assert(Header:forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Other Slot;exact(relink_table_field _ _ _ _ _ _ _ _ _ Small Other Layout T Read Slot Binds Run). }
split;[exact Layout|split;[exact Count|]];do 4(split;[apply Header;[reflexivity|discriminate|assumption]|]).
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Root)|exact Pub]|split;[exact NewTree|]].
intros j J;rewrite(relink_order_frame s t tab nodes order cap ni nl n p ret j Layout BI BL BN BP ltac:(lia) T Read I L N P Run).
destruct(Entries j J) as (i & E & V);exists i;unfold inserted_live;tauto.
Qed.
End Qz55f.

Module Qz560.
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
Import Qz527.
Theorem rollback_tree_transfer {F G} (s:state 64 F)(t:state 64 G) nodes relocated root bits cap live tag:
rollback_tree s nodes root bits cap live tag ->
(forall i off,live i ->off<32 ->
memory t(node_field_word relocated i(n2w off))=memory s(node_field_word nodes i(n2w off)) /\
(memaddrs s(node_field_word nodes i(n2w off)) ->memaddrs t(node_field_word relocated i(n2w off)))) ->
rollback_tree t relocated root bits cap live tag.
Proof.
intros (Tree & Root & B & Parents) Frame.
assert(Field:forall i off w,live i ->off<32 ->valid_field s nodes i off w ->valid_field t relocated i off w).
{ intros i off w L Small (V & D);destruct(Frame i off L Small) as (Eq & Dom);split;[unfold node_link;rewrite Eq;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->node_word t relocated i off=node_word s nodes i off).
{ intros i off L Small;unfold node_word;rewrite(proj1(Frame i off L Small));reflexivity. }
split.
- intros i L;destruct(Tree i L) as (Tag & Bound & Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff) as (l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
- split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf) as (Pos & Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff) as (P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
Qed.
End Qz560.

Module Qz561.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qza0 Qz1bf Qz51 Qz50 Qz1c Qz64 Qz40.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz1c0 Qz1a Qzfd Qz8c Qz4a Qz8f.
Import Qz304 Qz4d Qz65 Qza1.
Lemma nonwrapping_cursor x y:x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros X Y E;apply(f_equal w2n) in E;rewrite !w2n_n2w,!N.mod_small in E by lia;exact E. Qed.
Section ArrayCopy.
Variable blocks:N.
Hypothesis Size:32*blocks+32<dimword 64.
Definition array_copied_words {F} (origin s:state 64 F) src dst count:=
(forall k,k<(4*blocks) ->memory s (src+n2w(8*k))%w=memory origin (src+n2w(8*k))%w) /\
(forall k,k<count ->memory s (dst+n2w(8*k))%w=memory origin (src+n2w(8*k))%w).
Definition disjoint_array_words (src dst:word 64):=forall j k,j<(4*blocks) ->k<(4*blocks) ->
(src+n2w(8*j))%w<>(dst+n2w(8*k))%w.
Lemma array_copy_lane {F} (origin s t:state 64 F) src dst j off:
j+off<(4*blocks) ->disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "i")(n2w(8*j)) ->
array_copied_words origin s src dst (j+off) ->evaluate(copy_lane(8*off),s)=(None,t) ->
has_word t (strlit "src") src /\has_word t (strlit "dst") dst /\has_word t (strlit "i")(n2w(8*j)) /\array_copied_words origin t src dst (j+off+1).
Proof.
intros Small Apart Room Src Dst I [S D] E.
pose proof(copy_address_eval s dst (8*j) (8*off) Dst I) as At;pose proof(copy_source_eval s src (8*j) (8*off) Src I) as Read.
rewrite <-N.mul_add_distr_l in At,Read;destruct(stored_value _ _ _ _ E) as (v & V).
destruct(load_scalar_word _ _ _ _ Read V) as (w & -> & Word).
destruct(stored_word s t _ _ _ _ At V E) as (_ & New & Old).
pose proof(proj1(store_keeps_bindings _ _ _ _ E)) as L;unfold has_word;rewrite L;repeat split;try assumption.
- intros k K;rewrite Old by (apply Apart;lia);exact(S _ K).
- intros k K;destruct(N.eq_dec k (j+off)) as [->|Ne].
+ rewrite New,<-Word;exact(S _ Small).
+ rewrite Old;[apply D;lia|intros Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
Qed.
Lemma array_copy_wide_values {F} (origin s t:state 64 F) src dst j:
j+4<=(4*blocks) ->disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "i")(n2w(8*j)) ->
array_copied_words origin s src dst j ->evaluate(wide_copy_body,s)=(None,t) ->array_copied_words origin t src dst (j+4).
Proof.
intros Cap Apart Room S D I Z E;unfold wide_copy_body in E.
let rec stores n := lazymatch type of E with evaluate(Seq(copy_lane ?offset) _,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(seq_done _ _ _ _ E) as (mid & Step & More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:array_copied_words origin st src dst (j+n)) by (replace(j+n) with ltac:(lazymatch type of Z with array_copied_words _ _ _ _ ?k=>exact k end) by lia;exact Z);
pose proof(array_copy_lane origin st mid src dst j n ltac:(lia) Apart Room S D I Next Step) as [S' [D' [I' Z']]];clear S D I Z Next Step;rename S' into S,D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in (n+1) in stores m|_=>idtac end in stores 0.
destruct(assignment_state _ _ _ _ E) as (v & _ & ->);replace(j+4) with (j+3+1) by lia;exact Z.
Qed.
Definition array_copy_progress {F} (origin:state 64 F) src dst s:=
has_word s (strlit "src") src /\has_word s (strlit "dst") dst /\exists j,j<=(4*blocks) /\has_word s (strlit "i")(n2w(8*j)) /\array_copied_words origin s src dst j.
Lemma array_copy_step {F} (origin s:state 64 F) src dst x:
x+32<=(32*blocks) ->cursor s (strlit "i")(strlit "n") x (32*blocks) ->array_copy_progress origin src dst s ->
disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
clean_post(wide_block memcpy_parts)s(fun u=>cursor u (strlit "i")(strlit "n")(x+32) (32*blocks) /\array_copy_progress origin src dst u).
Proof.
intros Limit Cur (S & D & j & Small & Index & Words) Apart Room;destruct Cur as (Ix & Len).
assert(Eq:x=8*j) by (apply nonwrapping_cursor;[lia|lia|];unfold has_word in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(stores_finish (wide_block memcpy_parts) s eq_refl) as Control.
unfold clean_post;destruct(evaluate(wide_block memcpy_parts,s)) as [[res|] u] eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:has_word u (strlit "i")(n2w(x+32))).
{ pose proof(counter_effect_sound (strlit "i")(wide_block memcpy_parts) 32 eq_refl s (n2w x) Ix) as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key (wide_block memcpy_parts)=Some 0 ->has_word s key w ->has_word u key w).
{ intros key w Effect Slot;pose proof(counter_effect_sound _ _ _ Effect s w Slot) as K;rewrite E in K;cbn [effect_post] in K;rewrite(proj1 WORD_ADD_0) in K;exact K. }
split;[split;[exact Advance|exact(Keep (strlit "n") _ eq_refl Len)]|split;[exact(Keep (strlit "src") _ eq_refl S)|split;[exact(Keep (strlit "dst") _ eq_refl D)|exists(j+4);split;[lia|split]]]].
- replace(8*(j+4)) with (x+32) by lia;exact Advance.
- rewrite actual_wide_copy in E;exact(array_copy_wide_values origin s u src dst j ltac:(lia) Apart Room S D Index Words E).
Qed.
Lemma array_copy_passes {F} (origin s:state 64 F) src dst:
cursor s (strlit "i")(strlit "n") 0 (32*blocks) ->array_copy_progress origin src dst s ->disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
clean_post(Seq(chunk(strlit "i")(strlit "n")32(wide_block memcpy_parts))
(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts)))s
(fun u=>cursor u (strlit "i")(strlit "n") (32*blocks) (32*blocks) /\array_copied_words origin u src dst (4*blocks)).
Proof.
intros C Start Apart Room;apply clean_sequence;eapply clean_mono.
- exact(chunk_footprint _ _ 32 (wide_block memcpy_parts) (32*blocks) (array_copy_progress origin src dst) (fun st H=>H)
ltac:(lia) ltac:(lia) (fun x st Cap Cur Z=>array_copy_step _ _ _ _ _ Cap Cur Z Apart Room) 0 s ltac:(lia) C Start).
- intros u [End (_ & _ & j & Small & I & Z)].
assert(EndEq:chunk_end 0 (32*blocks)32=32*blocks).
{ unfold chunk_end,chunk_count;rewrite N.sub_0_r,N.add_0_l,(N.mul_comm 32 blocks),N.div_mul by lia;lia. }
rewrite EndEq in End;change(cursor u (strlit "i")(strlit "n") (32*blocks) (32*blocks)) in End.
assert(J:(32*blocks)=8*j) by (apply nonwrapping_cursor;[lia|lia|];pose proof(proj1 End) as V;unfold has_word in V;rewrite I in V;unfold ValWord in V;congruence).
unfold clean_post;assert(Skip:evaluate(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts),u)=(None,u)).
{ apply skipped_loop;rewrite(chunk_guard_eval u _ _ 8 true (32*blocks) (32*blocks) End ltac:(lia) ltac:(lia) ltac:(discriminate));destruct(N.leb_spec ((32*blocks)+8)(32*blocks));[lia|reflexivity]. }
rewrite Skip;split;[exact End|replace (4*blocks) with j by lia;exact Z].
Qed.
Theorem aligned_array_copy {F} (s t:state 64 F) src dst v:
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "n")(n2w (32*blocks)) ->
aligned 3 src ->aligned 3 dst ->disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return v),t) ->array_copied_words s t src dst (4*blocks).
Proof.
intros S D N As Ad Apart Room E;change(function_body guestFn_memcpy) with (scan_program(strlit "i")(strlit "n") memcpy_parts) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (v0 & u & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in Body.
assert(C:cursor entry (strlit "i")(strlit "n") 0 (32*blocks)) by (unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:has_word entry (strlit "dst") dst) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Src:has_word entry (strlit "src") src) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
assert(Start:array_copy_progress s src dst entry) by (split;[exact Src|split;[exact Dst|exists 0;split;[lia|split;[exact(proj1 C)|split;[reflexivity|intros j J;lia]]]]]).
pose proof(array_copy_passes s entry src dst C Start Apart Room) as Pass.
destruct(after_clean (If (alignment_test memcpy_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block memcpy_parts))(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts))) panLang.Skip)
_ entry _ _ (fun u=>cursor u (strlit "i")(strlit "n") (32*blocks) (32*blocks) /\array_copied_words s u src dst (4*blocks))
ltac:(unfold clean_post;rewrite take_true;[exact Pass|exact(aligned_copy_test entry src dst Src Dst As Ad)]) Body) as (mid & [Cur Data] & Tail).
unfold scan_suffix in Tail;do 2(rewrite (evaluate_eqn (Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid)) by
(apply skipped_loop;first[rewrite(chunk_guard_eval mid _ _ 8 true (32*blocks) (32*blocks) Cur ltac:(lia) ltac:(lia) ltac:(discriminate))|
rewrite(chunk_guard_eval mid _ _ 1 false (32*blocks) (32*blocks) Cur ltac:(lia) ltac:(lia) ltac:(reflexivity))];repeat match goal with |-context[?a<=??b]=>destruct(N.leb_spec a b);[lia|] | |-context[?a<??b]=>destruct(N.ltb_spec a b);[lia|] end;reflexivity);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn [result_expr memcpy_parts recover_scan guestFn_memcpy body evaluate_body eval] in Tail.
destruct (_<=?_) in Tail;[injection Tail as <- <-;exact Data|discriminate Tail].
Qed.
End ArrayCopy.
End Qz561.

Module Qz562.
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
Import Qz4a Qz561 Qz51e.
Lemma array_field_address base (idx:word 64) lane:
node_field_word base idx(n2w(8*lane))=(base+n2w(8*(4*w2n idx+lane)))%w.
Proof.
unfold node_field_word;rewrite <-(n2w_w2n idx) at 1;rewrite word_mul_n2w,word_add_n2w;f_equal;f_equal;lia.
Qed.
Lemma disjoint_node_array_words blocks src dst:
w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
disjoint_array_words blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n) in Same;rewrite !frame_slot_offset in Same by lia;lia.
Qed.
End Qz562.

Module Qz563.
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
Import Qz16c.
Import Qz188.
Import Qz53e Qz50a.
Import alignment.
Lemma relocation_memory_below {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ aligned 3 next /\ (forall cell,w2n cell+8<=w2n heap ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_exact_next key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
as (u & fin & next & Exact & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert (U:has_word u (strlit "t") tab /\ growth_locals u cap stride /\ has_word u (strlit "ncap") (n2w(2*cap)) /\ has_word u key heap).
{ destruct Loc as (Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct (decide P) end;congruence. }
destruct U as (Tu & Locu & Nu & Dest).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert (Room:w2n heap+(cap+1)*d<=dimword 64) by (pose proof(w2n_lt next);nia).
destruct (copy_call_range u v (Var Local key) (table_arg off) _ heap ((cap+1)*d) Cu Dest (grow_amount_eval _ _ _ _ (proj1 Locu) (Width _ Locu)) Small Room Copy) as (Lv & Outside).
assert (Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tu).
assert (Dv:has_word v key heap) by (unfold has_word;rewrite Lv;exact Dest).
destruct (return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct (stored_word _ _ _ (Var Local key) _ _ (increment_eval v _ _ (n2w off) Tv) Dv Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert (Tw:has_word w (strlit "t") tab) by (unfold has_word;rewrite Lw;exact Tv).
assert (Locw:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert (Nw:has_word w (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lw,Lv;exact Nu).
assert (Hw:heap_ptr_at w next) by (unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert (Cw:code w=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold growth_stage_entry;repeat first [assumption|solve [lia]|split]|].
split;[exact Space|split;[exact Slot|split;[rewrite Exact;apply aligned_align|split;[|auto]]]].
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(left;exact Low);rewrite Mu;reflexivity.
Qed.
End Qz563.

Module Qz564.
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
Import Qz16c.
Import Qz188.
Import alignment.
Import Qz53e Qz51e Qz562 Qz304.
Lemma copied_table_source {F} (s t:state 64 F) de ne tab off old:
has_word s(strlit "t")tab ->gas_cell s tab off=Word old ->
evaluate(copy_call de(table_arg off)ne,s)=(None,t) ->eval s(table_arg off)=Some(ValWord old).
Proof.
intros T Cell Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as (vs & pc & ls & sh & rv & u & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval s de) as [destv|];[|discriminate Args];destruct(eval s(table_arg off)) as [v|] eqn:Read;[|discriminate Args].
destruct(load_scalar_word s _ _ _ (increment_eval s _ tab (n2w off) T) Read) as (w & -> & M).
unfold gas_cell in Cell;rewrite Cell in M;injection M as <-;reflexivity.
Qed.
End Qz564.

Module Qz565.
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
Import Qz16c.
Import Qz188.
Import alignment.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Lemma grow_finish_outside {F} (s t:state 64 F) tab cap ret:
has_word s(strlit "t")tab ->has_word s(strlit "ncap")(n2w(2*cap)) ->
evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->
forall cell,cell<>(tab+n2w 16)%w ->cell<>(tab+n2w 80)%w ->memory t cell=memory s cell.
Proof.
intros T N E cell Dist16 Dist80.
destruct (return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct (stored_value _ _ _ _ First) as (v & V).
assert (Word:exists w,v=ValWord w).
{ cbn [eval extra.OPT_MMAP] in V;destruct (eval s (table_arg 16)) as [[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as (w & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) T) V First) as (_ & _ & Other1).
destruct (store_keeps_bindings _ _ _ _ First) as (Lu & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Nu:has_word u (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lu;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & Stored & Other2).
rewrite(return_zero_state _ _ _ Ret);change(memory z cell=memory s cell);rewrite Other2,Other1 by assumption;reflexivity.
Qed.
Lemma node_lane_bounds base (idx:word 64) lane cap:
w2n idx<=cap ->lane<4 ->w2n base+32*(cap+1)<dimword 64 ->
w2n base<=w2n(node_field_word base idx(n2w(8*lane))) /\w2n(node_field_word base idx(n2w(8*lane)))+8<=w2n base+32*(cap+1).
Proof. intros Ix L Room;rewrite array_field_address,frame_slot_offset by lia;lia. Qed.
End Qz565.

Module Qz566.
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
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Theorem copied_node_cells {F} (s t:state 64 F) src dst blocks v:
32*blocks+32<dimword 64 ->has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w(32*blocks)) ->
aligned 3 src ->aligned 3 dst ->w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return v),t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(node_field_word dst i(n2w(8*lane)))=memory s(node_field_word src i(n2w(8*lane))).
Proof.
intros Size S D N As Ad Apart Room Run i lane I L.
destruct(aligned_array_copy blocks Size s t src dst v S D N As Ad (disjoint_node_array_words blocks src dst Apart Room) Room Run) as (_ & Target).
rewrite !array_field_address,Target by lia;reflexivity.
Qed.

Lemma node_cells_copy_call {F} (s t:state 64 F) de se ne src dst blocks:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(node_field_word dst i(n2w(8*lane)))=memory s(node_field_word src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as (vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call;exact(copied_node_cells entry u src dst blocks rv Size eq_refl eq_refl eq_refl As Ad Apart Room Call) end.
Qed.

Lemma node_relocation_cells {F} (s t:state 64 F) tab heap old cap stride q ret:
growth_stage_entry s tab heap cap stride ->gas_cell s tab 40=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+32*(cap+1)<=w2n heap ->
(2*cap+1)*32<dimword 64 ->(cap+1)*32+32<dimword 64 ->
evaluate(grow_stage(strlit "nodes")40(panLang.Const(n2w 32))q,s)=(Some(panSem.Return ret),t) ->
exists (w fin:state 64 F) next,growth_stage_entry w tab next cap stride /\w2n heap+(2*cap+1)*32<=w2n next /\gas_cell w tab 40=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i lane,w2n i<=cap ->lane<4 ->memory w(node_field_word heap i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane))).
Proof.
intros (Code & T & Loc & N & Hp & Below & Limit) Old As Ad Apart Large Small E.
destruct(heap_bind_frames (strlit "nodes") _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (eq_refl:eval s(panLang.Const(n2w 32))=Some(ValWord(n2w 32)))) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:growth_locals u cap stride) by(destruct Loc as (I & K);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:has_word u(strlit "nodes")heap) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert(Room:w2n heap+32*(cap+1)<dimword 64) by(pose proof(w2n_lt next);lia).
assert(Source:eval u(table_arg 40)=Some(ValWord old)) by(eapply copied_table_source;[exact Tu|unfold gas_cell;rewrite Mu;exact Old|exact Copy]).
pose proof(grow_amount_eval u _ cap 32 (proj1 Locu) (eq_refl:eval u(panLang.Const(n2w 32))=Some(ValWord(n2w 32)))) as Bytes.
rewrite N.mul_comm in Bytes.
pose proof(node_cells_copy_call u v (Var Local(strlit "nodes")) _ _ old heap (cap+1) Cu Dest Source Bytes ltac:(lia) As Ad Apart Room Copy) as Moved.
pose proof(proj1(discard_done _ _ _ _ Copy)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v(strlit "nodes")heap) by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval v _ _ (n2w 40) Tv) Dv Put) as (_ & Slot & Other).
assert(Global:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert(Ew:growth_stage_entry w tab next cap stride).
{ unfold growth_stage_entry;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold has_word;rewrite Lw;exact Tv|split;[unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold has_word;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold heap_ptr_at;rewrite Gw,Global;exact Hu|split;lia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i lane Ix L;rewrite Other.
- specialize(Moved i lane ltac:(lia) L);rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n) in Eq;rewrite array_field_address,!frame_slot_offset in Eq by lia;lia.
Qed.

Theorem grown_array_retains_cells {F} (s t:state 64 F) tab heap old cap stride ret:
growth_stage_entry s tab heap cap stride ->gas_cell s tab 40=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
exists nodes,gas_cell t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx lane,w2n idx<=cap ->lane<4 ->memory t(node_field_word nodes idx(n2w(8*lane)))=memory s(node_field_word old idx(n2w(8*lane))).
Proof.
intros Entry Old Align Low End Fit Large Run;unfold grow_arrays in Run.
pose proof Entry as (_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_below (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as (nodes & w & fin & Ew & KeyRoom & _ & AlignNew & KeepK & R1 & F1).
assert(Hdr:gas_cell w tab 40=Word old).
{ unfold gas_cell;rewrite KeepK;[exact Old|rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);lia|frame_offsets]. }
destruct(node_relocation_cells w fin tab nodes old cap stride _ ret Ew Hdr Align AlignNew ltac:(lia)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) R1) as (x & z & order & Ex & NodeRoom & Ptr & R2 & F2 & Copied).
destruct(relocation_memory_below (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as (stop & y & last & Ey & OrderRoom & _ & _ & KeepO & R3 & F3).
destruct Ey as (_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as Finish.
assert(BelowOrder:w2n tab+88<=w2n order) by lia.
exists nodes;split.
- unfold gas_cell;rewrite <-F1,<-F2,<-F3,Finish,KeepO;try frame_offsets;[exact Ptr|rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);lia].
- split;[exact AlignNew|split;[lia|]];intros idx lane I L.
pose proof(node_lane_bounds old idx lane cap I L ltac:(pose proof(w2n_lt heap);lia)) as (OldLow & OldHigh).
pose proof(node_lane_bounds nodes idx lane cap I L ltac:(pose proof(w2n_lt order);lia)) as (NewLow & NewHigh).
assert(Header:forall (f:N),f<=80 ->w2n(tab+n2w f)%w=w2n tab+f) by(intros;apply frame_slot_offset;pose proof(w2n_lt old);lia).
specialize(Copied idx lane I L);rewrite <-F1,<-F2,<-F3,Finish,KeepO;
try solve[lia|intro E;apply(f_equal w2n) in E;rewrite Header in E by lia;lia].
rewrite Copied,KeepK;[reflexivity|lia|intro E;apply(f_equal w2n) in E;rewrite Header in E by lia;lia].
Qed.

Theorem grown_table_preserves_node_cells {F} (s t:state 64 F) tab heap old cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
gas_cell s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> exists nodes,gas_cell t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx lane,w2n idx<=cap ->lane<4 ->memory t(node_field_word nodes idx(n2w(8*lane)))=memory s(node_field_word old idx(n2w(8*lane))).
Proof.
intros Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grown_array_retains_cells st last tab heap old cap stride ret);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz566.

Module Qz567.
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
Import Qz527.
Theorem rollback_tree_lane_transfer {F G} (s:state 64 F)(t:state 64 G) nodes relocated root bits cap live tag:
rollback_tree s nodes root bits cap live tag ->
(forall i off,live i ->List.In off [0;8;16;24] ->
memory t(node_field_word relocated i(n2w off))=memory s(node_field_word nodes i(n2w off)) /\
(memaddrs s(node_field_word nodes i(n2w off)) ->memaddrs t(node_field_word relocated i(n2w off)))) ->
rollback_tree t relocated root bits cap live tag.
Proof.
intros (Tree & Root & B & Parents) Frame.
assert(Field:forall i off w,live i ->List.In off [0;8;16;24] ->valid_field s nodes i off w ->valid_field t relocated i off w).
{ intros i off w L Small (V & D);destruct(Frame i off L Small) as (Eq & Dom);split;[unfold node_link;rewrite Eq;exact V|auto]. }
assert(Read:forall i off,live i ->List.In off [0;8;16;24] ->node_word t relocated i off=node_word s nodes i off).
{ intros i off L Small;unfold node_word;rewrite(proj1(Frame i off L Small));reflexivity. }
split.
- intros i L;destruct(Tree i L) as (Tag & Bound & Edges);split;[apply Field;[exact L|cbn;auto|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff) as (l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|cbn;auto|exact Left]|split;[apply Field;[exact L|cbn;auto|exact Right]|exact Rest]].
- split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf) as (Pos & Parent).
rewrite(Read i 16 L ltac:(cbn;auto)),(Read i 0 L ltac:(cbn;auto));split;[exact Pos|intros Diff].
destruct(Parent Diff) as (P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P ltac:(cbn;auto));auto.
Qed.
End Qz567.

Module Qz568.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qza0 Qz1bf Qz51 Qz50 Qz1c Qz64 Qz40.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz1c0 Qz1a Qzfd Qz8c Qz4a Qz8f.
Import Qz304 Qz4d Qz65 Qza1.
Import Qz561.
Section SlotCopy.
Variable blocks:N.
Hypothesis Size:8*blocks+32<dimword 64.
Definition slot_copied_words {F} (origin s:state 64 F) src dst count:=
(forall k,k<(blocks) ->memory s (src+n2w(8*k))%w=memory origin (src+n2w(8*k))%w) /\
(forall k,k<count ->memory s (dst+n2w(8*k))%w=memory origin (src+n2w(8*k))%w).
Definition disjoint_slot_words (src dst:word 64):=forall j k,j<(blocks) ->k<(blocks) ->
(src+n2w(8*j))%w<>(dst+n2w(8*k))%w.
Lemma slot_copy_lane {F} (origin s t:state 64 F) src dst j off:
j+off<(blocks) ->disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "i")(n2w(8*j)) ->
slot_copied_words origin s src dst (j+off) ->evaluate(copy_lane(8*off),s)=(None,t) ->
has_word t (strlit "src") src /\has_word t (strlit "dst") dst /\has_word t (strlit "i")(n2w(8*j)) /\slot_copied_words origin t src dst (j+off+1).
Proof.
intros Small Apart Room Src Dst I [S D] E.
pose proof(copy_address_eval s dst (8*j) (8*off) Dst I) as At;pose proof(copy_source_eval s src (8*j) (8*off) Src I) as Read.
rewrite <-N.mul_add_distr_l in At,Read;destruct(stored_value _ _ _ _ E) as (v & V).
destruct(load_scalar_word _ _ _ _ Read V) as (w & -> & Word).
destruct(stored_word s t _ _ _ _ At V E) as (_ & New & Old).
pose proof(proj1(store_keeps_bindings _ _ _ _ E)) as L;unfold has_word;rewrite L;repeat split;try assumption.
- intros k K;rewrite Old by (apply Apart;lia);exact(S _ K).
- intros k K;destruct(N.eq_dec k (j+off)) as [->|Ne].
+ rewrite New,<-Word;exact(S _ Small).
+ rewrite Old;[apply D;lia|intros Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
Qed.
Lemma slot_copy_wide_values {F} (origin s t:state 64 F) src dst j:
j+4<=(blocks) ->disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "i")(n2w(8*j)) ->
slot_copied_words origin s src dst j ->evaluate(wide_copy_body,s)=(None,t) ->slot_copied_words origin t src dst (j+4).
Proof.
intros Cap Apart Room S D I Z E;unfold wide_copy_body in E.
let rec stores n := lazymatch type of E with evaluate(Seq(copy_lane ?offset) _,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(seq_done _ _ _ _ E) as (mid & Step & More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:slot_copied_words origin st src dst (j+n)) by (replace(j+n) with ltac:(lazymatch type of Z with slot_copied_words _ _ _ _ ?k=>exact k end) by lia;exact Z);
pose proof(slot_copy_lane origin st mid src dst j n ltac:(lia) Apart Room S D I Next Step) as [S' [D' [I' Z']]];clear S D I Z Next Step;rename S' into S,D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in (n+1) in stores m|_=>idtac end in stores 0.
destruct(assignment_state _ _ _ _ E) as (v & _ & ->);replace(j+4) with (j+3+1) by lia;exact Z.
Qed.
Definition slot_copy_progress {F} (origin:state 64 F) src dst s:=
has_word s (strlit "src") src /\has_word s (strlit "dst") dst /\exists j,j<=(blocks) /\has_word s (strlit "i")(n2w(8*j)) /\slot_copied_words origin s src dst j.
Lemma slot_copy_step {F} (origin s:state 64 F) src dst x:
x+32<=(8*blocks) ->cursor s (strlit "i")(strlit "n") x (8*blocks) ->slot_copy_progress origin src dst s ->
disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
clean_post(wide_block memcpy_parts)s(fun u=>cursor u (strlit "i")(strlit "n")(x+32) (8*blocks) /\slot_copy_progress origin src dst u).
Proof.
intros Limit Cur (S & D & j & Small & Index & Words) Apart Room;destruct Cur as (Ix & Len).
assert(Eq:x=8*j) by (apply nonwrapping_cursor;[lia|lia|];unfold has_word in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(stores_finish (wide_block memcpy_parts) s eq_refl) as Control.
unfold clean_post;destruct(evaluate(wide_block memcpy_parts,s)) as [[res|] u] eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:has_word u (strlit "i")(n2w(x+32))).
{ pose proof(counter_effect_sound (strlit "i")(wide_block memcpy_parts) 32 eq_refl s (n2w x) Ix) as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key (wide_block memcpy_parts)=Some 0 ->has_word s key w ->has_word u key w).
{ intros key w Effect Slot;pose proof(counter_effect_sound _ _ _ Effect s w Slot) as K;rewrite E in K;cbn [effect_post] in K;rewrite(proj1 WORD_ADD_0) in K;exact K. }
split;[split;[exact Advance|exact(Keep (strlit "n") _ eq_refl Len)]|split;[exact(Keep (strlit "src") _ eq_refl S)|split;[exact(Keep (strlit "dst") _ eq_refl D)|exists(j+4);split;[lia|split]]]].
- replace(8*(j+4)) with (x+32) by lia;exact Advance.
- rewrite actual_wide_copy in E;exact(slot_copy_wide_values origin s u src dst j ltac:(lia) Apart Room S D Index Words E).
Qed.
Lemma slot_copy_last_step {F} (origin s:state 64 F) src dst x:
x+8<=(8*blocks) ->cursor s (strlit "i")(strlit "n") x (8*blocks) ->slot_copy_progress origin src dst s ->
disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
clean_post(word_block memcpy_parts)s(fun u=>cursor u (strlit "i")(strlit "n")(x+8) (8*blocks) /\slot_copy_progress origin src dst u).
Proof.
intros Limit Cur (S & D & j & Small & Index & Words) Apart Room;destruct Cur as (Ix & Len).
assert(Eq:x=8*j) by (apply nonwrapping_cursor;[lia|lia|];unfold has_word in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(stores_finish (word_block memcpy_parts) s eq_refl) as Control.
unfold clean_post;destruct(evaluate(word_block memcpy_parts,s)) as [[res|] u] eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:has_word u (strlit "i")(n2w(x+8))).
{ pose proof(counter_effect_sound (strlit "i")(word_block memcpy_parts) 8 eq_refl s (n2w x) Ix) as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key (word_block memcpy_parts)=Some 0 ->has_word s key w ->has_word u key w).
{ intros key w Effect Slot;pose proof(counter_effect_sound _ _ _ Effect s w Slot) as K;rewrite E in K;cbn [effect_post] in K;rewrite(proj1 WORD_ADD_0) in K;exact K. }
split;[split;[exact Advance|exact(Keep (strlit "n") _ eq_refl Len)]|split;[exact(Keep (strlit "src") _ eq_refl S)|split;[exact(Keep (strlit "dst") _ eq_refl D)|exists(j+1);split;[lia|split]]]].
- replace(8*(j+1)) with (x+8) by lia;exact Advance.
- change(evaluate(Seq(copy_lane 0)(Assign Local(strlit "i")(increment(strlit "i")(n2w 8))),s)=(None,u)) in E.
destruct(seq_done _ _ _ _ E) as (v & Put & End);destruct(assignment_state _ _ _ _ End) as (w & _ & ->).
destruct(slot_copy_lane origin s v src dst j 0 ltac:(lia) Apart Room S D Index ltac:(rewrite N.add_0_r;exact Words) Put) as (_ & _ & _ & New).
now rewrite N.add_0_r in New.
Qed.
Lemma slot_copy_passes {F} (origin s:state 64 F) src dst:
cursor s (strlit "i")(strlit "n") 0 (8*blocks) ->slot_copy_progress origin src dst s ->disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
clean_post(Seq(chunk(strlit "i")(strlit "n")32(wide_block memcpy_parts))
(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts)))s
(fun u=>cursor u (strlit "i")(strlit "n") (8*blocks) (8*blocks) /\slot_copied_words origin u src dst (blocks)).
Proof.
intros C Start Apart Room;apply clean_sequence;eapply clean_mono.
- exact(chunk_footprint _ _ 32 (wide_block memcpy_parts) (8*blocks) (slot_copy_progress origin src dst) (fun st H=>H)
ltac:(lia) ltac:(lia) (fun x st Cap Cur Z=>slot_copy_step _ _ _ _ _ Cap Cur Z Apart Room) 0 s ltac:(lia) C Start).
- intros u [End Progress].
set(m:=chunk_end 0 (8*blocks)32) in *.
assert(EndRange:m<=8*blocks /\ m mod 8=0).
{ unfold m,chunk_end,chunk_count;rewrite N.sub_0_r,N.add_0_l;split;lia. }
eapply clean_mono.
+ exact(chunk_footprint _ _ 8 (word_block memcpy_parts) (8*blocks) (slot_copy_progress origin src dst) (fun st H=>H)
ltac:(lia) ltac:(lia) (fun x st Cap Cur Z=>slot_copy_last_step _ _ _ _ _ Cap Cur Z Apart Room) m u ltac:(lia) End Progress).
+ intros v [Final (_ & _ & j & Small & I & Z)].
assert(Eq:chunk_end m (8*blocks)8=8*blocks) by(unfold chunk_end,chunk_count;lia).
rewrite Eq in Final;split;[exact Final|].
assert(J:8*blocks=8*j) by(apply nonwrapping_cursor;[lia|lia|];pose proof(proj1 Final) as V;unfold has_word in V;rewrite I in V;unfold ValWord in V;congruence).
assert(j=blocks) by lia;subst j;exact Z.
Qed.
Theorem aligned_slot_copy {F} (s t:state 64 F) src dst v:
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "n")(n2w (8*blocks)) ->
aligned 3 src ->aligned 3 dst ->disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return v),t) ->slot_copied_words s t src dst (blocks).
Proof.
intros S D N As Ad Apart Room E;change(function_body guestFn_memcpy) with (scan_program(strlit "i")(strlit "n") memcpy_parts) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (v0 & u & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in Body.
assert(C:cursor entry (strlit "i")(strlit "n") 0 (8*blocks)) by (unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:has_word entry (strlit "dst") dst) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Src:has_word entry (strlit "src") src) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
assert(Start:slot_copy_progress s src dst entry) by (split;[exact Src|split;[exact Dst|exists 0;split;[lia|split;[exact(proj1 C)|split;[reflexivity|intros j J;lia]]]]]).
pose proof(slot_copy_passes s entry src dst C Start Apart Room) as Pass.
destruct(after_clean (If (alignment_test memcpy_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block memcpy_parts))(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts))) panLang.Skip)
_ entry _ _ (fun u=>cursor u (strlit "i")(strlit "n") (8*blocks) (8*blocks) /\slot_copied_words s u src dst (blocks))
ltac:(unfold clean_post;rewrite take_true;[exact Pass|exact(aligned_copy_test entry src dst Src Dst As Ad)]) Body) as (mid & [Cur Data] & Tail).
unfold scan_suffix in Tail;do 2(rewrite (evaluate_eqn (Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid)) by
(apply skipped_loop;first[rewrite(chunk_guard_eval mid _ _ 8 true (8*blocks) (8*blocks) Cur ltac:(lia) ltac:(lia) ltac:(discriminate))|
rewrite(chunk_guard_eval mid _ _ 1 false (8*blocks) (8*blocks) Cur ltac:(lia) ltac:(lia) ltac:(reflexivity))];repeat match goal with |-context[?a<=??b]=>destruct(N.leb_spec a b);[lia|] | |-context[?a<??b]=>destruct(N.ltb_spec a b);[lia|] end;reflexivity);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn [result_expr memcpy_parts recover_scan guestFn_memcpy body evaluate_body eval] in Tail.
destruct (_<=?_) in Tail;[injection Tail as <- <-;exact Data|discriminate Tail].
Qed.
End SlotCopy.
End Qz568.

Module Qz569.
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
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Qz153 Qz568.
Lemma order_slot_offset order (i:word 64):order_slot order i=(order+n2w(8*w2n i))%w.
Proof. unfold order_slot;rewrite <-(n2w_w2n i) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. Qed.
Theorem copied_order_slots {F} (s t:state 64 F) src dst blocks v:
8*blocks+32<dimword 64 ->has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w(8*blocks)) ->
aligned 3 src ->aligned 3 dst ->w2n src+8*blocks<=w2n dst ->w2n dst+8*blocks<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return v),t) ->
forall i,w2n i<blocks ->memory t(order_slot dst i)=memory s(order_slot src i).
Proof.
intros Size S D N As Ad Apart Room Run i I.
assert(Separated:disjoint_slot_words blocks src dst) by(intros j k J K Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia).
destruct(aligned_slot_copy blocks Size s t src dst v S D N As Ad Separated Room Run) as (_ & Target).
rewrite !order_slot_offset,Target by lia;reflexivity.
Qed.

Lemma order_slots_copy_call {F} (s t:state 64 F) de se ne src dst blocks:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(8*blocks))) ->8*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->w2n src+8*blocks<=w2n dst ->w2n dst+8*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i,w2n i<blocks ->memory t(order_slot dst i)=memory s(order_slot src i).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as (vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call;exact(copied_order_slots entry u src dst blocks rv Size eq_refl eq_refl eq_refl As Ad Apart Room Call) end.
Qed.

Lemma order_relocation_cells {F} (s t:state 64 F) tab heap old cap stride q ret:
growth_stage_entry s tab heap cap stride ->gas_cell s tab 48=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+8*(cap+1)<=w2n heap ->
(2*cap+1)*8<dimword 64 ->(cap+1)*8+32<dimword 64 ->
evaluate(grow_stage(strlit "order")48(panLang.Const(n2w 8))q,s)=(Some(panSem.Return ret),t) ->
exists (w fin:state 64 F) next,growth_stage_entry w tab next cap stride /\w2n heap+(2*cap+1)*8<=w2n next /\gas_cell w tab 48=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i,w2n i<=cap ->memory w(order_slot heap i)=memory s(order_slot old i).
Proof.
intros (Code & T & Loc & N & Hp & Below & Limit) Old As Ad Apart Large Small E.
destruct(heap_bind_frames (strlit "order") _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (eq_refl:eval s(panLang.Const(n2w 8))=Some(ValWord(n2w 8)))) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:growth_locals u cap stride) by(destruct Loc as (I & K);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:has_word u(strlit "order")heap) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert(Room:w2n heap+8*(cap+1)<dimword 64) by(pose proof(w2n_lt next);lia).
assert(Source:eval u(table_arg 48)=Some(ValWord old)) by(eapply copied_table_source;[exact Tu|unfold gas_cell;rewrite Mu;exact Old|exact Copy]).
pose proof(grow_amount_eval u _ cap 8 (proj1 Locu) (eq_refl:eval u(panLang.Const(n2w 8))=Some(ValWord(n2w 8)))) as Bytes.
rewrite N.mul_comm in Bytes.
pose proof(order_slots_copy_call u v (Var Local(strlit "order")) _ _ old heap (cap+1) Cu Dest Source Bytes ltac:(lia) As Ad Apart Room Copy) as Moved.
pose proof(proj1(discard_done _ _ _ _ Copy)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v(strlit "order")heap) by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "order")) _ _ (increment_eval v _ _ (n2w 48) Tv) Dv Put) as (_ & Slot & Other).
assert(Global:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert(Ew:growth_stage_entry w tab next cap stride).
{ unfold growth_stage_entry;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold has_word;rewrite Lw;exact Tv|split;[unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold has_word;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold heap_ptr_at;rewrite Gw,Global;exact Hu|split;lia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n) in Eq;rewrite order_slot_offset,!frame_slot_offset in Eq by lia;lia.
Qed.
End Qz569.

Module Qz56a.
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
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Qz569 Qz153.
Theorem grown_array_retains_slots {F} (s t:state 64 F) tab heap old cap stride ret:
growth_stage_entry s tab heap cap stride ->gas_cell s tab 48=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
exists nodes,gas_cell t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx,w2n idx<=cap ->memory t(order_slot nodes idx)=memory s(order_slot old idx).
Proof.
intros Entry Old Align Low End Fit Large Run;unfold grow_arrays in Run.
pose proof Entry as (_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_below (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as (nodes & w & fin & Ew & KeyRoom & _ & AlignNew & KeepK & R1 & F1).
destruct(relocation_memory_below (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as (order & x & z & Ex & NodeRoom & _ & AO & KeepN & R2 & F2).
assert(Header:forall (f:N),f<=80 ->w2n(tab+n2w f)%w=w2n tab+f) by(intros;apply frame_slot_offset;pose proof(w2n_lt old);lia).
assert(Hdr:gas_cell x tab 48=Word old).
{ unfold gas_cell;rewrite KeepN,KeepK;try frame_offsets;try(rewrite Header by lia;lia);exact Old. }
destruct(order_relocation_cells x z tab order old cap stride _ ret Ex Hdr Align AO ltac:(lia)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) R2) as (y & last & stop & Ey & OrderRoom & Ptr & R3 & F3 & Copied).
destruct Ey as (_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as Finish.
exists order;split.
- unfold gas_cell;rewrite <-F1,<-F2,<-F3,Finish;try frame_offsets;exact Ptr.
- split;[exact AO|split;[lia|]];intros i I.
assert(Src:w2n(order_slot old i)=w2n old+8*w2n i) by(rewrite order_slot_offset;apply frame_slot_offset;pose proof(w2n_lt heap);lia).
assert(Dst:w2n(order_slot order i)=w2n order+8*w2n i) by(rewrite order_slot_offset;apply frame_slot_offset;pose proof(w2n_lt stop);lia).
rewrite <-F1,<-F2,<-F3,Finish,(Copied i I),KeepN,KeepK;
try solve[reflexivity|lia|intro E;apply(f_equal w2n) in E;rewrite Header in E by lia;lia].
Qed.

Theorem grown_table_preserves_order_slots {F} (s t:state 64 F) tab heap old cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
gas_cell s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> exists nodes,gas_cell t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx,w2n idx<=cap ->memory t(order_slot nodes idx)=memory s(order_slot old idx).
Proof.
intros Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grown_array_retains_slots st last tab heap old cap stride ret);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz56a.

Module Qz56b.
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
Import Qz16c.
Theorem growth_root_header {F} (s t:state 64 F) tab heap cap stride field ret:
field=56 ->
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> growth_header_post s t tab cap field.
Proof.
intros Field Code T Hp Low Lim D C Ds S Fits Large E.
assert (Post:@growth_header_spec F field cap stride grow_arrays).
{ unfold grow_arrays;apply (growth_stage_header _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply (growth_stage_header _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply (growth_stage_header _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply growth_finish_header;lia. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (Post st last tab heap ret);try exact Code;try exact Hp;try assumption end;
unfold growth_locals,has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz56b.

Module Qz56c.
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
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz187 Qz507 Qz560 Qz530 Qz151 Qz50f.
Definition staged_leaf_index {F} (s:state 64 F) tab nodes order root bytes pos nl cap live tag:=
leaf_table_slot s tab 56 root /\ rollback_tree s nodes root (bytes*n2w 8)%w cap live tag /\
valid_field s nodes nl 24 (bytes*n2w 8)%w /\node_link s nodes nl 16 pos /\
forall j,w2n j<w2n(pos+n2w 1)%w ->exists i,memory s(order_slot order j)=Word i /\(live i \/i=nl).
End Qz56c.

Module Qz56d.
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
Definition branch_index:exp 64:=Var Local(strlit "b").
Definition key_probe:exp 64:=LoadByte(Op Add[Var Local(strlit "key");panLang.Shift ast.Lsr branch_index(panLang.Const(n2w 3))]).
Definition within_byte:exp 64:=Op And[branch_index;panLang.Const(n2w 7)].
Definition key_go_left:exp 64:=Cmp Equal(Op And[panLang.Shift ast.Lsr key_probe(Op Sub[panLang.Const(n2w 7);within_byte]);panLang.Const(n2w 1)])(panLang.Const(n2w 0)).
Lemma probe_eval {F} (s:state 64 F) a b:has_word s(strlit "key")a ->has_word s(strlit "b")b ->
eval s key_probe=option_map(fun x=>ValWord(w2w x:word 64))(loaded_byte s(a+n2w(w2n b/8))%w).
Proof.
intros A B;cbn [key_probe branch_index eval extra.OPT_MMAP];rewrite A,B.
change(match loaded_byte s(a+(word_lsr b 3+n2w 0))%w with Some x=>Some(ValWord(w2w x:word 64))|None=>None end=option_map(fun x=>ValWord(w2w x:word 64))(loaded_byte s(a+n2w(w2n b/8))%w)).
rewrite(proj1 WORD_ADD_0),word_lsr_n2w_div;reflexivity.
Qed.
Lemma within_byte_eval {F} (s:state 64 F) b:has_word s(strlit "b")b ->
eval s within_byte=Some(ValWord(n2w(w2n b mod 8))).
Proof.
intro B;cbn [within_byte branch_index eval extra.OPT_MMAP];rewrite B.
change(Some(ValWord(word_and b(word_and(n2w 7)word_T)))=Some(ValWord(n2w(w2n b mod 8)))).
change(word_and(n2w 7:word 64)word_T) with (n2w 7:word 64).
unfold word_and;change(w2n(n2w 7:word 64)) with (N.ones 3);rewrite N.land_ones;reflexivity.
Qed.
Lemma key_go_left_eval {F} (s:state 64 F) a b:
has_word s(strlit "key")a ->has_word s(strlit "b")b ->
eval s key_go_left=option_map(fun bit:bool=>ValWord(if bit then (n2w 0:word 64) else n2w 1))(key_bit s a b).
Proof.
intros A B;pose proof(probe_eval s a b A B) as P;pose proof(within_byte_eval s b B) as W.
unfold key_go_left;cbn [eval extra.OPT_MMAP] in P,W |- *;rewrite P,W.
unfold key_bit;destruct(loaded_byte s(a+n2w(w2n b/8))%w) as [byte|];[|reflexivity].
set(j:=w2n b mod 8);assert(J:j<8) by(apply N.mod_lt;discriminate).
assert(Ids: j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7) by lia.
unfold byte_hit,byte_test_word,w2w;cbn [option_map];destruct Ids as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]].
all:match goal with |-context[bool_decide(?w=n2w 0)]=>destruct(bool_decide(w=n2w 0)) eqn:Z end.
all:lazymatch type of Z with ?q=_=>lazymatch goal with |- @eq _ _ ?rhs =>change(Some(ValWord(if q then (n2w 1:word 64) else n2w 0))=rhs);rewrite Z;reflexivity end end.
Qed.
End Qz56d.

Module Qz56e.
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
Import Qz2d Qz14f Qz150 Qz7f Qzc7 Qzc Qzf.
Import Qz151 Qz56d Qz549.
Lemma routed_child_step {F} (s t:state 64 F) nodes i bits b l h key r :
has_word s(strlit "key")key ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "keybits") bits ->
valid_field s nodes i 24 b -> (b<>bits -> valid_field s nodes i 8 l /\ valid_field s nodes i 16 h) ->
evaluate(leaf_body,s)=(r,t) -> repeats_loop r=true ->
b<>bits /\ exists bit:bool,key_bit s key b=Some bit /\ t=set_var (strlit "n") (ValWord(if bit then h else l)) s.
Proof.
intros Key B I Bits (Val & Dom) Links E Repeats.
pose proof (node_read s nodes i 24 _ b B I Val Dom) as Rb.
unfold leaf_body,function_body,guestFn_htab_find_leaf in E;cbn [panLang.body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Rb;rewrite Rb in E;cbn [shape_of ValWord] in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
set (u:=set_var (strlit "b") (ValWord b) s) in *.
lazymatch type of E with context [evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [res z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Bu:has_word u (strlit "b") b) by apply bind_same.
assert (Ku:has_word u (strlit "keybits") bits) by (apply bind_other;[discriminate|exact Bits]).
change (set_locals (locals s |+ (strlit "b",ValWord b)) s) with u in Body;rewrite Bu,Ku in Body;cbn [ValWord word_cmp] in Body;destruct (bool_decide(b=bits)) eqn:Same.
- change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;cbn [evaluate_body] in Body.
injection Body as <- <-;discriminate Repeats.
- assert (Diff:b<>bits) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
split;[exact Diff|];destruct (Links Diff) as [(Vl & Dl) (Vh & Dh)].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
assert (N:has_word u (strlit "nodes") nodes) by (apply bind_other;[discriminate|exact B]).
assert (J:has_word u (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
lazymatch type of Body with context[eval u ?g]=>change g with key_go_left in Body end;rewrite(key_go_left_eval u key b ltac:(apply bind_other;[discriminate|exact Key]) Bu) in Body.
change(key_bit u key b) with (key_bit s key b) in Body.
destruct(key_bit s key b) as [[|]|] eqn:Bit.
+ exists true;split;[reflexivity|];change(evaluate(Assign Local(strlit "n")(panLang.Load One(node_field_address(strlit "n")(n2w 16))),u)=(r,z)) in Body;
pose proof(take_child _ _ u z _ r (node_read u nodes i 16 _ h N J Vh Dh) Body Repeats) as ->;apply restore_after_assignment;discriminate.
+ exists false;split;[reflexivity|];change(evaluate(Assign Local(strlit "n")(panLang.Load One(node_field_address(strlit "n")(n2w 8))),u)=(r,z)) in Body;
pose proof(take_child _ _ u z _ r (node_read u nodes i 8 _ l N J Vl Dl) Body Repeats) as ->;apply restore_after_assignment;discriminate.
+ injection Body as <- <-;discriminate Repeats.
Qed.
End Qz56e.

Module Qz56f.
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
Definition lookup_next {F} (s:state 64 F) nodes key (tag:word 64->word 64) i:=
option_map(fun bit:bool=>node_word s nodes i(if bit then 16 else 8))(key_bit s key(tag i)).
Inductive lookup_path (next:word 64->option(word 64))(stop:word 64->Prop):word 64->word 64->Prop:=
| path_end i:stop i ->lookup_path next stop i i
| path_edge i c leaf:~stop i ->next i=Some c ->lookup_path next stop c leaf ->lookup_path next stop i leaf.
Lemma routed_walk {F} (s t:state 64 F) nodes bits live tag key i next:
ordered_nodes s nodes bits live tag ->has_word s(strlit "nodes")nodes ->has_word s(strlit "keybits")bits ->
has_word s(strlit "n")i ->live i ->has_word s(strlit "key")key ->lookup_next s nodes key tag=next ->
evaluate(leaf_loop,s)=(None,t) ->exists leaf,has_word t(strlit "n")leaf /\live leaf /\
lookup_path next (fun j=>j=n2w 0 \/tag j=bits) i leaf.
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Key Next Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct(bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;injection Run as <-;exists i;split;[exact I|split;[exact Live|constructor;auto]]. }
assert(NZ:i<>n2w 0) by(intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert(Step:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
assert(Move:repeats_loop res=true ->evaluate(leaf_loop,u)=(None,t) ->
exists leaf,has_word t(strlit "n")leaf /\live leaf /\lookup_path next (fun j=>j=n2w 0 \/tag j=bits) i leaf).
{ intros Rep Tail;destruct(O _ Live) as (Tag & _ & Edges);destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(routed_child_step (dec_clock s) u nodes i bits (tag i) l h key res Key B I K Tag ltac:(auto) E Rep) as (_ & bit & Bit & State).
set(c:=if bit then h else l);assert(VC:live c) by(unfold c;destruct bit;assumption).
assert(Edge:next i=Some c).
{ rewrite <-Next;unfold lookup_next;change(key_bit (dec_clock s) key (tag i)) with (key_bit s key (tag i)) in Bit;rewrite Bit.
unfold c,node_word;destruct bit;cbn [option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
subst u;destruct(IH _ Step _ c eq_refl O ltac:(apply bind_other;[discriminate|exact B])
ltac:(apply bind_other;[discriminate|exact K])(bind_same _ _ _) VC ltac:(apply bind_other;[discriminate|exact Key]) Next Tail)
as (leaf & Fn & Good & Path);exists leaf;split;[exact Fn|split;[exact Good|eapply path_edge;[tauto|exact Edge|exact Path]]]. }
destruct res as [r|];[destruct r|];try discriminate Run;try solve[exact(Move eq_refl Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|apply path_end;right;exact(break_at_leaf_tag (dec_clock s) u nodes i bits (tag i) B I K (proj1(O _ Live)) E)]].
Qed.
End Qz56f.

Module Qz570.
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

Import Qz180 Qz56d Qz549.
Lemma routed_insert_step {F} (s t:state 64 F) nodes i d b l h key r :
has_word s(strlit "key")key ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "d") d ->
valid_field s nodes i 24 b -> (w2n b<w2n d -> valid_field s nodes i 8 l /\ valid_field s nodes i 16 h) ->
evaluate(insert_body,s)=(r,t) -> repeats_loop r=true ->
w2n b<w2n d /\
exists bit:bool,key_bit s key b=Some bit /\ t=set_var(strlit "n")(ValWord(if bit then h else l))(set_var(strlit "p")(ValWord i)s).
Proof.
intros Key B I D (V & Dom) Links E Repeats.
pose proof(node_read s nodes i 24 _ b B I V Dom) as Read.
let literal:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Read;rewrite Read in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set (inner:=st) in *;destruct (evaluate(Seq p q,inner)) as [out z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Bi:has_word inner (strlit "b") b) by apply bind_same.
assert (Di:has_word inner (strlit "d") d) by (apply bind_other;[discriminate|exact D]).
fold before_diff_test in Body;rewrite (before_diff_eval _ _ _ Bi Di) in Body.
destruct (N.ltb_spec (w2n b) (w2n d)) as [Lower|Stop].
all:cbn [ValWord] in Body.
2:{ change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;injection Body as <- <-;discriminate Repeats. }
split;[exact Lower|];destruct (Links Lower) as [(Vl & Dl)(Vh & Dh)].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Ii:has_word inner (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
rewrite Ii in Body;destruct (is_valid_value _ _ _ _) in Body;[|injection Body as <- <-;discriminate Repeats].
set (child:=set_var (strlit "p") (ValWord i) inner).
change (set_kvar Local (strlit "p") (ValWord i) inner) with child in Body.
assert (N:has_word child (strlit "nodes") nodes) by (apply bind_other;[discriminate|apply bind_other;[discriminate|exact B]]).
assert (J:has_word child (strlit "n") i) by (apply bind_other;[discriminate|exact Ii]).
rewrite (evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
lazymatch type of Body with context[eval ?st ?g]=>change g with key_go_left in Body end.
assert(CKey:has_word child (strlit "key")key) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Key]]).
assert(Cb:has_word child(strlit "b")b) by(apply bind_other;[discriminate|exact Bi]).
rewrite(key_go_left_eval child key b CKey Cb) in Body;change(key_bit child key b) with (key_bit s key b) in Body.
destruct(key_bit s key b) as [[|]|] eqn:Bit.
- exists true;split;[reflexivity|];pose proof(take_child _ _ child z _ r (node_read child nodes i 16 _ h N J Vh Dh) Body Repeats) as ->;apply restore_after_two;discriminate.
- exists false;split;[reflexivity|];pose proof(take_child _ _ child z _ r (node_read child nodes i 8 _ l N J Vl Dl) Body Repeats) as ->;apply restore_after_two;discriminate.
- injection Body as <- <-;discriminate Repeats.
Qed.
End Qz570.

Module Qz571.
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
Theorem insertion_keeps_lookup_suffix {F} (s t:state 64 F) nodes key i leaf bits live tag d:
ordered_nodes s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "key")key ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->
w2n d<=w2n bits ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(insert_loop,s)=(None,t) ->
exists atnode,has_word t(strlit "n")atnode /\live atnode /\w2n d<=w2n(tag atnode) /\
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf.
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s i -> Tree NZ Live B Key I D Cut Path Run.
rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run;destruct(bool_decide(i=n2w 0)) eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;destruct(clock s=?0) eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(insert_body,dec_clock s)) as [rr u] eqn:E in Run.
destruct(Tree i Live) as (Tag & Width & Children).
assert(Move:repeats_loop rr=true ->evaluate(insert_loop,u)=(None,t) ->
exists atnode,has_word t(strlit "n")atnode /\live atnode /\w2n d<=w2n(tag atnode) /\
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf).
{ intros Rep Tail;destruct(decide(tag i=bits)) as [End|More].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i rr B I D Tag ltac:(rewrite End;lia) E Rep) as (Lt & _);rewrite End in Lt;lia.
- destruct(Children More) as (l & h & L & H & VL & VH & _).
destruct(routed_insert_step (dec_clock s) u nodes i d (tag i) l h key rr Key B I D Tag ltac:(auto) E Rep) as (_ & bit & Bit & State).
set(c:=if bit then h else l);assert(VC:live c) by(unfold c;destruct bit;assumption).
assert(Edge:lookup_next s nodes key tag i=Some c).
{ unfold lookup_next;change(key_bit (dec_clock s) key (tag i)) with (key_bit s key (tag i)) in Bit;rewrite Bit.
unfold c,node_word;destruct bit;cbn [option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
assert(Suffix:lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)c leaf).
{ inversion Path as [idx Stop|idx child last Internal Selected Rest];subst.
- destruct Stop as [Stop|Stop];[exact(False_ind _ (NZ _ Live Stop))|contradiction].
- rewrite Edge in Selected;injection Selected as <-;exact Rest. }
pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(Step:clock u<clock s) by lia;subst u.
exact(IH _ Step _ c eq_refl Tree NZ VC ltac:(repeat(apply bind_other;[discriminate|]);exact B)
ltac:(repeat(apply bind_other;[discriminate|]);exact Key)(bind_same _ _ _)
ltac:(repeat(apply bind_other;[discriminate|]);exact D) Cut Suffix Tail). }
destruct rr as [[]|];try discriminate Run;try solve[apply Move;[reflexivity|exact Run]].
injection Run as <-;exists i;split;[unfold has_word;rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|split;[exact(break_at_split (dec_clock s) u nodes i d (tag i) B I D Tag E)|exact Path]]].
Qed.
End Qz571.

Module Qz572.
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
Inductive child_path (field:word 64->N->word 64) (tag:word 64->word 64)(bits:word 64):word 64->word 64->Prop:=
| below_self i:child_path field tag bits i i
| below_child i (side:bool) c leaf:tag i<>bits ->field i(if side then 16 else 8)=c ->
child_path field tag bits c leaf ->child_path field tag bits i leaf.
Definition below {F} (s:state 64 F) nodes:=child_path(node_word s nodes).
Lemma routed_below {F} (s:state 64 F) nodes key tag bits i leaf:
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->below s nodes tag bits i leaf.
Proof.
intro Path;induction Path as [i Stop|i c leaf Internal Selected Path IH];[apply below_self|].
unfold lookup_next in Selected;destruct(key_bit s key(tag i)) as [side|];[|discriminate Selected].
injection Selected as <-;eapply below_child;[intro E;apply Internal;right;exact E|reflexivity|exact IH].
Qed.
Definition partitioned_keys {F} (s:state 64 F) nodes (live:word 64->Prop)(tag stored:word 64->word 64) bits:=
forall i (side:bool) leaf,live i ->tag i<>bits ->tag leaf=bits ->
below s nodes tag bits (node_word s nodes i(if side then 16 else 8)) leaf ->
key_bit s (stored leaf)(tag i)=Some side.
Theorem strict_insert_cut {F} (s t:state 64 F) nodes key i leaf bits live tag stored d:
ordered_nodes s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "key")key ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->
key_bit s key d<>key_bit s(stored leaf)d ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(insert_loop,s)=(None,t) ->
exists cut,has_word t(strlit "n")cut /\live cut /\ w2n d<w2n(tag cut) /\below s nodes tag bits cut leaf.
Proof.
intros O NZ Live B Key I D Width Leaf Partition Diff Path Run.
destruct(insertion_keeps_lookup_suffix s t nodes key i leaf bits live tag d O NZ Live B Key I D ltac:(lia) Path Run)
as (cut & C & V & Bound & Suffix).
exists cut;split;[exact C|split;[exact V|split;[|eapply routed_below;exact Suffix]]].
destruct(N.eq_dec (w2n d)(w2n(tag cut))) as [Eq|];[|lia].
assert(EqW:d=tag cut) by(rewrite <-(n2w_w2n d),<-(n2w_w2n(tag cut)),Eq;reflexivity).
assert(Internal:tag cut<>bits) by(intro E;rewrite E in Eq;lia).
exfalso;apply Diff;rewrite EqW.
inversion Suffix as [idx Stop|idx c last NStop Selected Rest];subst.
- destruct Stop as [Z|End];[contradiction(NZ _ V Z)|contradiction].
- unfold lookup_next in Selected;destruct(key_bit s key(tag cut)) as [side|] eqn:Q;[|discriminate Selected].
injection Selected as <-;symmetry;eapply Partition;[exact V|exact Internal|reflexivity|eapply routed_below;exact Rest].
Qed.
End Qz572.

Module Qz573.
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

Import Qz558 Qz53d Qz18a Qz182 Qz4d Qz8f Qz54.
Import Qz559 Qz572 Qz549 Qz56f.
Theorem insertion_setup_strict {F} (s t:state 64 F) tail nodes root bits live tag d key stored leaf ret :
(forall i,live i ->i<>n2w 0) -> ordered_nodes s nodes bits live tag -> live root -> has_word s (strlit "d") d -> w2n d<w2n bits ->
has_word s(strlit "key")key ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->
key_bit s key d<>key_bit s(stored leaf)d ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
eval s (table_slot 40)=Some(ValWord nodes) -> eval s (table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,(exists i p,has_word u(strlit "n")i /\live i /\has_word u(strlit "p")p /\
insertion_parent live tag (recorded_edge s nodes) root d p i /\w2n d<w2n(tag i) /\below s nodes tag bits i leaf) /\ state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true -> key<>strlit "nodes" -> key<>strlit "n" -> key<>strlit "p" ->
FLOOKUP(locals u) key=FLOOKUP(locals s) key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ state_frame fin=state_frame t.
Proof.
intros NZ O Live D Cut Key Leaf Partition Dist Path Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
exists u,fin;split.
- assert(Ns:has_word entry(strlit "nodes")nodes) by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(De:has_word entry(strlit "d")d) by(repeat(apply bind_other;[discriminate|]);exact D).
assert(Ke:has_word entry(strlit "key")key) by(repeat(apply bind_other;[discriminate|]);exact Key).
destruct(bracketed_insert_walk entry u nodes root d bits live tag (recorded_edge s nodes) NZ O
ltac:(intros par i _ _ Edge;exact Edge) Ns De ltac:(lia)
ltac:(exists root,(n2w 0);split;[apply bind_same|split;[exact Live|split;[apply bind_other;[discriminate|apply bind_same]|left;auto]]]) Loop)
as (i & p & I & Li & P & Parent & Bound).
destruct(strict_insert_cut entry u nodes key root leaf bits live tag stored d O NZ Live Ns Ke (bind_same _ _ _) De Cut Leaf Partition Dist Path Loop)
as (j & J & Lj & Strict & Below).
unfold has_word in I,J;rewrite I in J;injection J as <-;exists i,p;auto 8.
- pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros name Safe Ns N P;pose proof(proj1(walk_preserves_sound name insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) name=FLOOKUP(locals entry) name) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz573.

Module Qz574.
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

Import Qz53d Qz18a Qz182 Qz4d Qz54 Qz8f.
Lemma insertion_terminal_stop {F} (s t:state 64 F) nodes idx d tag p:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "p")p ->has_word s(strlit "d")d ->
valid_field s nodes idx 24 tag ->w2n d<=w2n tag ->evaluate(insert_loop,s)=(None,t) ->
has_word t(strlit "n")idx /\has_word t(strlit "p")p.
Proof.
intros B I P D Tag Cut Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(cursor_guard(strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run;
destruct(negb _) in Run;[|injection Run as <-;auto].
destruct(clock s=?0) in Run;[discriminate Run|];destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert(No:repeats_loop res=true ->False).
{ intro Rep;destruct(insertion_child_step (dec_clock s) u nodes idx d tag idx idx res B I D Tag ltac:(lia) E Rep) as (Below & _);lia. }
destruct res as [[]|];try discriminate Run;try solve[exfalso;apply No;reflexivity].
injection Run as <-;unfold has_word;split;
[rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|rewrite(insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P].
Qed.
Theorem terminal_setup_call {F} (s t:state 64 F) tail nodes root tag d ret:
valid_field s nodes root 24 tag ->has_word s(strlit "d")d ->w2n d<=w2n tag ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,has_word u(strlit "n")root /\has_word u(strlit "p")(n2w 0) /\state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\state_frame fin=state_frame t.
Proof.
intros Tag D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
destruct(insertion_terminal_stop entry u nodes root d tag (n2w 0) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(repeat(apply bind_other;[discriminate|]);exact D) Tag Cut Loop) as (N & P).
exists u,fin;split;[exact N|split;[exact P|]].
pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns ND PD;pose proof(proj1(walk_preserves_sound key insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) key=FLOOKUP(locals entry) key) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz574.

Module Qz575.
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
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Lemma skipped_byte_equal {F} (s t:state 64 F) a b i:
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "i")(n2w i) ->
evaluate(diff_body,s)=(None,t) ->loaded_byte s(a+n2w i)%w=loaded_byte s(b+n2w i)%w.
Proof.
intros A B I Body;pose proof Body as Run;rewrite diff_structure in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (v & fin & Read & _).
destruct(diff_loaded_pair s a b i v A B I Read) as (x & y & X & Y & ->).
rewrite X,Y;destruct(decide(x=y)) as [->|D];[reflexivity|exfalso].
exact(different_byte_exits s t _ (byte_xor_range x y D) Read Body).
Qed.
Lemma frame_loaded_byte {F} (s t:state 64 F) addr:state_frame s=state_frame t ->loaded_byte s addr=loaded_byte t addr.
Proof. intro Fr;unfold loaded_byte;f_equal;[exact(f_equal (@memory 64 F) Fr)|exact(f_equal (@memaddrs 64 F) Fr)|exact(f_equal (@be 64 F) Fr)]. Qed.
Definition first_key_split {F} (s:state 64 F) a b size (v:panSem.v 64):=
exists i j x y,i<size /\ j<8 /\ loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\
v=ValWord(n2w(i*8+j)) /\ byte_hit(w2n x)j<>byte_hit(w2n y)j /\
(forall k,k<j ->byte_hit(w2n x)k=byte_hit(w2n y)k) /\
(forall k,k<i ->loaded_byte s(a+n2w k)%w=loaded_byte s(b+n2w k)%w).
Lemma scan_first_split {F} (base s t:state 64 F) a b i size ret:
code s=guest_table ->state_frame s=state_frame base ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len") i size ->
(forall k,k<i ->loaded_byte base(a+n2w k)%w=loaded_byte base(b+n2w k)%w) ->
evaluate(While diff_guard diff_body,s)=(Some(panSem.Return ret),t) ->first_key_split base a b size ret.
Proof.
remember(clock s) as fuel;revert s Heqfuel i;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Code Frame A B Bound Fit (I & L) Prefix Run.
assert(G:eval s diff_guard=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn [diff_guard local_arg eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;destruct(N.ltb_spec i size) as [Go|Stop];[|discriminate Run].
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock s) _ I) as Inc.
destruct(evaluate(diff_body,dec_clock s)) as [[rr|] u] eqn:Body;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as -> _;destruct(returning_byte_split (dec_clock s) u a b i ret A B I Body) as (x & y & j & X & Y & J & V & D & Earlier).
exists i,j,x,y;assert(Eq:forall addr,loaded_byte s addr=loaded_byte base addr) by
(intro addr;unfold loaded_byte;f_equal;[exact(f_equal (@memory 64 F) Frame)|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)]).
change(loaded_byte s(a+n2w i)%w=Some x) in X;change(loaded_byte s(b+n2w i)%w=Some y) in Y;rewrite Eq in X,Y;repeat split;assumption.
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) diff_body eq_refl (dec_clock s) u _ Code Body) as Fu.
pose proof(evaluate_clock _ _ _ _ Body) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Inc.
assert(Extended:forall k,k<i+1 ->loaded_byte base(a+n2w k)%w=loaded_byte base(b+n2w k)%w).
{ intros k K;destruct(N.eq_dec k i) as [->|];[|apply Prefix;lia].
rewrite <-!(frame_loaded_byte (dec_clock s) base _ Frame);exact(skipped_byte_equal (dec_clock s) u a b i A B I Body). }
apply(IH (clock u) ltac:(lia) u eq_refl (i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body) Code) (eq_trans Fu Frame));
try lia;try exact Extended;try exact Run;unfold cursor,has_word in *;try split;try exact Inc;
first[rewrite(framed_sound (strlit "a") diff_body eq_refl _ _ _ Body Logic.I);exact A
|rewrite(framed_sound (strlit "b") diff_body eq_refl _ _ _ Body Logic.I);exact B
|rewrite(framed_sound (strlit "key_len") diff_body eq_refl _ _ _ Body Logic.I);exact L].
Qed.
Theorem different_first_key_split {F} (s t:state 64 F) a b hit size ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->hit<size ->byte_witness s a b hit ->
has_word s (strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
first_key_split s a b size ret.
Proof.
intros Code A B Hit Witness L Fit E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & Body & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (Cur:cursor entry (strlit "i") (strlit "key_len") 0 size) by
(unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (evaluate(Seq(While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct (evaluate(While diff_guard diff_body,entry)) as [[o|] v] eqn:Loop.
- injection Body as -> _;eapply(scan_first_split s entry v a b 0 size _ Code eq_refl);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|lia|lia|exact Cur|intros;lia|exact Loop].
- exfalso;eapply(different_byte_loop s entry v a b 0 hit size Code eq_refl Witness);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
End Qz575.

Module Qz576.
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
Import Qz532 Qz534 Qz535.
Import Qz575 Qz549.
Lemma prefix_split_continuation {F} (s t:state 64 F) tail a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->size*8<dimword 64 ->different_keys s a b size ->
evaluate(first_difference_call tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8 /\ key_bit s a d<>key_bit s b d /\
(exists side:bool,key_bit s b d=Some side /\key_bit s a d=Some(negb side)) /\
(forall q,w2n q<w2n d ->key_bit s a q=key_bit s b q) /\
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
destruct(different_first_key_split entry z b a j size val (proj1 M) eq_refl eq_refl Small
(mismatching_loaded_bytes entry b a j y x Y X ltac:(congruence)) eq_refl Fit Call)
as (i & k & u & w & Inside & K & U & W & -> & Dist & Earlier & Bytes).
set(d:=n2w(i*8+k):word 64) in *.
assert(Whole:w2n d=i*8+k) by(unfold d;rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Bit:key_bit s a d<>key_bit s b d).
{ unfold key_bit;rewrite Whole;replace ((i*8+k)/8) with i by (apply N.div_unique with k;lia).
replace ((i*8+k) mod 8) with k by(apply N.mod_unique with i;lia).
change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;
rewrite U,W;cbn;congruence. }
assert(Sides:exists side:bool,key_bit s b d=Some side /\key_bit s a d=Some(negb side)).
{ exists(byte_hit(w2n u)k);unfold key_bit;rewrite Whole;replace ((i*8+k)/8) with i by(apply N.div_unique with k;lia);
replace ((i*8+k) mod 8) with k by(apply N.mod_unique with i;lia).
change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;rewrite U,W;cbn [option_map].
destruct(byte_hit(w2n u)k),(byte_hit(w2n w)k);intuition congruence. }
assert(Prefix:forall q,w2n q<w2n d ->key_bit s a q=key_bit s b q).
{ intros q Low;rewrite Whole in Low;pose proof(N.div_mod (w2n q) 8 ltac:(discriminate)) as Decomp;
pose proof(N.mod_lt(w2n q)8 ltac:(discriminate)) as SmallBit.
unfold key_bit;destruct(N.eq_dec (w2n q/8) i) as [EqI|Ne].
- rewrite EqI;change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;
rewrite W,U;cbn [option_map];f_equal;symmetry;apply Earlier;lia.
- specialize(Bytes (w2n q/8) ltac:(lia));change(loaded_byte s(b+n2w(w2n q/8))%w=loaded_byte s(a+n2w(w2n q/8))%w) in Bytes;rewrite Bytes;reflexivity. }
pose proof(@read_only_observation F _ (fun w=>w) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_htab_first_diff) eq_refl entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s)) by(apply recover_clock;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite <-Eq;split;[lia|auto 8].
Qed.
End Qz576.

Module Qz577.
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
Import Qz151.

Import Qz540.
Import Qz18b Qz181 Qz17f Qz34 Qz14b Qz25 Qz54 Qz42.
Import Qz548 Qz541 Qz53a Qz546.
Import Qz532 Qz534 Qz535.
Import Qz573 Qz572 Qz56f Qz549 Qz559 Qz558 Qz182 Qz18a Qz53d.
Import Qz576.
Definition shared_key_prefix {F} (s:state 64 F) nodes live tag stored bits:=
forall i x y,live i ->tag x=bits ->tag y=bits ->
below s nodes tag bits i x ->below s nodes tag bits i y ->
forall q,w2n q<w2n(tag i) ->key_bit s(stored x)q=key_bit s(stored y)q.
End Qz577.

Module Qz578.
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
Definition source_address k:exp 64:=Op Add ([Var Local(strlit "src");Var Local(strlit "i")]++
if k=?0 then [] else [Const(n2w k)]).
Lemma source_address_eval {F} (s:state 64 F) dst x k :
has_word s (strlit "src") dst -> has_word s (strlit "i") (n2w x) ->
eval s (source_address k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold source_address;destruct (N.eqb_spec k 0) as [->|Nz];cbn [eval extra.OPT_MMAP app];rewrite D,X.
- change (Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite (proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change (Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint byte_copy_block (remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(StoreByte(copy_address offset)(LoadByte(source_address offset)))(byte_copy_block n (offset+1) step)
end.
Lemma run_byte_block {F} count k step (initial s t:state 64 F) dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i+k+N.of_nat count<=size ->Qz53c.copy_prefix initial s dst src (i+k) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "i")(n2w i) ->
evaluate(byte_copy_block count k step,s)=(None,t) ->
Qz53c.copy_prefix initial t dst src (i+k+N.of_nat count).
Proof.
revert s k;induction count as [|count IH];intros s k D S Sep Bound Prefix DB SB I Run.
- cbn [byte_copy_block] in Run;destruct(assignment_state _ _ _ _ Run) as (val & Eq & ->);rewrite N.add_0_r;exact Prefix.
- cbn [byte_copy_block] in Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Next:Qz53c.copy_prefix initial u dst src ((i+k)+1)).
{ eapply(advance_copy_prefix initial s u dst src size (i+k));[exact D|exact S|exact Sep|lia|exact Prefix|
exact(copy_address_eval _ _ _ _ DB I)|exact(source_address_eval _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,has_word s key val ->has_word u key val).
{ intros key val Value;pose proof Store as St;rewrite evaluate_eqn in St;cbn [evaluate_body] in St;
destruct(eval s (copy_address k)) as [[[addr]| | ]|];try discriminate St;
destruct(eval s (LoadByte(source_address k))) as [[[w]| | ]|];try discriminate St;
destruct(mem_store_byte _ _ _ _ _);[|discriminate St];injection St as <-;exact Value. }
replace(i+k+N.of_nat (Datatypes.S count)) with (i+(k+1)+N.of_nat count) by lia.
apply(IH u (k+1) D S Sep ltac:(lia));[replace(i+(k+1)) with (i+k+1) by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End Qz578.

Module Qz579.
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
Lemma byte_loop_contents {F} (initial s t:state 64 F) dst src size i full count d:
d=N.of_nat count ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=byte_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz53c.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists j,j<=size /\size<j+d /\cursor t(strlit "i")(strlit "n")j size /\has_word t(strlit "dst")dst /\
has_word t(strlit "src")src /\Qz53c.copy_prefix initial t dst src j.
Proof.
intros Size Pos Unit Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i) as remaining;revert i Heqremaining s;induction remaining as [rem IH] using(well_founded_induction N.lt_wf_0).
intros i -> s Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite(chunk_guard_eval _ _ _ _ full i size Cur Bound Fit Unit) in Run.
destruct(N.leb_spec(i+d)size) as [Go|Stop].
2:{ injection Run as <-;exists i;auto 8 with arith. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as R;rewrite Body in R;destruct r;contradiction || discriminate Run. }
destruct Cur as (I & N);pose proof(run_byte_block count 0 d initial (dec_clock s) u dst src i size D S Sep ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix) DB SB I Body) as New;rewrite N.add_0_r,<-Size in New.
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite Body in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->has_word s key w ->has_word u key w).
{ intros k w C V;pose proof(counter_effect_sound _ _ _ C (dec_clock s) _ V) as Q;rewrite Body in Q;cbn [effect_post] in Q;rewrite(proj1 WORD_ADD_0) in Q;exact Q. }
exact(IH (size-(i+d)) ltac:(lia) (i+d) eq_refl u Go (conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB) New Run).
Qed.
End Qz579.

Module Qz57a.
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
Definition memcpy_bytes:=match function_body guestFn_memcpy with Dec _ _ _ (Seq _ rest)=>rest|_=>panLang.Skip end.
Theorem returning_byte_copy {F} (initial s t:state 64 F) dst src size i ret:
size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz53c.copy_prefix initial s dst src i ->evaluate(memcpy_bytes,s)=(Some(panSem.Return ret),t) ->
Qz53c.copy_prefix initial t dst src size.
Proof.
intros Fit D S Sep Bound Cur DB SB Prefix Run.
set(loop:=fun n d full=>While(chunk_guard(strlit "i")(strlit "n")d full)(byte_copy_block n 0 d)).
change(evaluate(Seq(loop 8%nat 8 true)(Seq(loop 1%nat 1 false)(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (byte_copy_block 8 0 8) eq_refl) Run) as (u & Eight & More).
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (byte_copy_block 1 0 1) eq_refl) More) as (v & One & End).
destruct(byte_loop_contents initial s u dst src size i true 8 8 eq_refl ltac:(lia) ltac:(discriminate) Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl Bound Cur DB SB Prefix Eight) as (j & J & Rest & C & DU & SU & P).
destruct(byte_loop_contents initial u v dst src size j false 1 1 eq_refl ltac:(lia) ltac:(auto) ltac:(lia) D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl J C DU SU P One) as (k & K & Last & _ & _ & _ & Copy).
assert(k=size) by lia;subst k;rewrite(return_zero_state _ _ _ End);exact Copy.
Qed.
End Qz57a.

Module Qz57b.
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
Definition both_aligned (dst src:word 64):=word_and(word_or dst src)(n2w 7)=n2w 0.
Definition memcpy_alignment:=match function_body guestFn_memcpy with Dec _ _ _ (Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0) end.
Lemma memcpy_alignment_eval {F} (s:state 64 F) dst src:has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
eval s memcpy_alignment=Some(ValWord(if bool_decide(both_aligned dst src) then (n2w 1:word 64) else n2w 0)).
Proof.
intros D S;let literal:=eval cbv [memcpy_alignment function_body guestFn_memcpy panLang.body] in memcpy_alignment in change memcpy_alignment with literal.
cbn [eval extra.OPT_MMAP];rewrite D,S;unfold both_aligned.
change(Some(ValWord(if bool_decide(word_and(word_or dst(word_or src(n2w 0)))(word_and(n2w 7)word_T)=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(if bool_decide(word_and(word_or dst src)(n2w 7)=n2w 0) then (n2w 1:word 64) else n2w 0))).
change(word_and(n2w 7:word 64)word_T) with (n2w 7:word 64).
assert(Eq:word_or src(n2w 0)=src) by(unfold word_or;change(w2n(n2w 0:word 64)) with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity).
rewrite Eq;reflexivity.
Qed.
Theorem unaligned_memcpy_contents {F} (s t:state 64 F) dst src size ret:
~both_aligned dst src ->size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "n")(n2w size) ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Qz53c.copy_prefix s t dst src size.
Proof.
intros Mis Fit D S Sep DB SB Len Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & last & [= <-] & R & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
change(evaluate(Seq(If memcpy_alignment (match function_body guestFn_memcpy with Dec _ _ _ (Seq(If _ p _)_)=>p|_=>panLang.Skip end)panLang.Skip)memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(DE:has_word entry(strlit "dst")dst) by(apply bind_other;[discriminate|exact DB]).
assert(SE:has_word entry(strlit "src")src) by(apply bind_other;[discriminate|exact SB]).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in R;cbn [evaluate_body] in R;
rewrite(memcpy_alignment_eval _ _ _ DE SE) in R.
assert(Z:bool_decide(both_aligned dst src)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite Z in R;change(evaluate(memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(C:cursor entry(strlit "i")(strlit "n")0 size) by(split;[apply bind_same|apply bind_other;[discriminate|exact Len]]).
exact(returning_byte_copy s entry last dst src size 0 ret Fit D S Sep (N.le_0_l _)
C DE SE (copy_prefix_empty s dst src) R).
Qed.
End Qz57b.

Module Qz57c.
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
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Import byte alignment.
Import Qz541 Qz50 Qz53c.
Lemma word_copy_lanes {F} (s t:state 64 F) de se dst src:
aligned 3 dst ->aligned 3 src ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->
(forall j,j<8 ->loaded_byte t(byte_offset dst j)=loaded_byte s(byte_offset src j)) /\
(forall a,byte_align a<>dst ->loaded_byte t a=loaded_byte s a).
Proof.
intros AD AS D S Run;destruct(memory s src) as [w] eqn:Cell.
assert(R:eval s(panLang.Load One se)=if classical_dec(pred_set.IN src(memaddrs s)) then Some(ValWord w) else None).
{ cbn [eval];rewrite S;cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell|];reflexivity. }
destruct(classical_dec(pred_set.IN src(memaddrs s))) as [Dom|Bad].
2:{ rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite D,R in Run;discriminate Run. }
destruct(stored_word _ _ _ _ _ _ D R Run) as (Dest & Hit & Miss).
destruct(evaluate_invariants _ _ _ _ Run) as (DM & _ & End & _).
split.
- intros j J;unfold byte_offset;rewrite(aligned_byte_read t dst w j AD ltac:(rewrite DM;exact Dest) Hit J),(aligned_byte_read s src w j AS Dom Cell J),End;reflexivity.
- intros a Away;unfold loaded_byte,mem_load_byte;rewrite Miss by exact Away;rewrite DM,End;reflexivity.
Qed.
End Qz57c.

Module Qz57d.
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
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Import byte alignment.
Import Qz541 Qz50 Qz53c.
Import Qz57c.
Lemma offset_add base i j:byte_offset (byte_offset base i)j=byte_offset base(i+j).
Proof. unfold byte_offset;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. Qed.
Lemma aligned_cell_index a base i: w2n base+i+8<=dimword 64 ->
byte_align a=byte_offset base i ->exists j,j<8 /\a=byte_offset base(i+j).
Proof.
intros Fit E;apply(f_equal w2n) in E;unfold byte_align in E;rewrite w2n_align,byte_offset_value in E by lia.
change(w2n a/8*8=w2n base+i) in E.
exists(w2n a mod 8);pose proof(N.mod_lt(w2n a)8 ltac:(discriminate)) as J;split;[exact J|].
apply word_eq_w2n;rewrite byte_offset_value by lia;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));lia.
Qed.
Theorem advance_word_prefix {F} (initial s t:state 64 F) dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i+8<=size ->copy_prefix initial s dst src i ->
aligned 3(byte_offset dst i) ->aligned 3(byte_offset src i) ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->copy_prefix initial t dst src(i+8).
Proof.
intros D S Sep Room (Old & Else) AD AS DE SE Run.
destruct(word_copy_lanes _ _ _ _ _ _ AD AS DE SE Run) as (Lanes & Outside).
assert(Cell:forall a,byte_align a=byte_offset dst i ->exists j,j<8 /\a=byte_offset dst(i+j))
by(intros;apply aligned_cell_index;lia || assumption).
split.
- intros j J;destruct(N.lt_ge_cases j i) as [Before|After].
+ rewrite Outside;[apply Old;exact Before|intro E;destruct(Cell _ E) as (k & K & Eq);apply(f_equal w2n) in Eq;rewrite !byte_offset_value in Eq by lia;lia].
+ assert(J':j=i+(j-i)) by lia;pose proof(Lanes(j-i)ltac:(lia)) as Lane;rewrite !offset_add,<-J' in Lane.
rewrite Lane;apply Else;intros k K Eq;apply(f_equal w2n) in Eq;rewrite !byte_offset_value in Eq by lia;lia.
- intros a Away;rewrite Outside;[apply Else;intros k K;apply Away;lia|intro E;destruct(Cell _ E) as (k & K & Eq);apply(Away(i+k)ltac:(lia));exact Eq].
Qed.
End Qz57d.

Module Qz57e.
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
Import alignment.
Import Qz57d Qz578 Qz511.
Lemma aligned_offset base j:aligned 3 base ->j mod 8=0 ->w2n base+j<dimword 64 ->aligned 3(byte_offset base j).
Proof. intros A J Fit;apply aligned_iff in A;apply aligned_iff;change(w2n base mod 8=0) in A;
change(w2n(byte_offset base j) mod 8=0);rewrite byte_offset_value by exact Fit;rewrite N.Div0.add_mod,A,J;reflexivity. Qed.
Fixpoint word_copy_block (remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(Store(copy_address offset)(panLang.Load One(source_address offset)))(word_copy_block n (offset+8) step)
end.
Lemma run_word_block {F} count k step (initial s t:state 64 F) dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
aligned 3 dst ->aligned 3 src ->(i+k) mod 8=0 ->i+k+8*N.of_nat count<=size ->Qz53c.copy_prefix initial s dst src (i+k) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "i")(n2w i) ->
evaluate(word_copy_block count k step,s)=(None,t) ->
Qz53c.copy_prefix initial t dst src (i+k+8*N.of_nat count).
Proof.
revert s k;induction count as [|count IH];intros s k D S Sep AD AS Off Bound Prefix DB SB I Run.
- cbn [word_copy_block] in Run;destruct(assignment_state _ _ _ _ Run) as (val & Eq & ->);change(Qz53c.copy_prefix initial s dst src(i+k+0));rewrite N.add_0_r;exact Prefix.
- cbn [word_copy_block] in Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Next:Qz53c.copy_prefix initial u dst src ((i+k)+8)).
{ eapply(advance_word_prefix initial s u dst src size (i+k));[exact D|exact S|exact Sep|lia|exact Prefix|apply aligned_offset;assumption || lia|apply aligned_offset;assumption || lia|
exact(copy_address_eval _ _ _ _ DB I)|exact(source_address_eval _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,has_word s key val ->has_word u key val).
{ intros key val Value;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store));exact Value. }
replace(i+k+8*N.of_nat (Datatypes.S count)) with (i+(k+8)+8*N.of_nat count) by lia.
apply(IH u (k+8) D S Sep AD AS ltac:(lia) ltac:(lia));[replace(i+(k+8)) with (i+k+8) by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End Qz57e.

Module Qz57f.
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
Import Qz57e.
Import alignment.
Lemma word_loop_contents {F} (initial s t:state 64 F) dst src size i count d:
d=8*N.of_nat count ->0<d ->aligned 3 dst ->aligned 3 src ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=word_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i mod 8=0 ->i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz53c.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d true)p,s)=(None,t) ->
exists j,j mod 8=0 /\j<=size /\size<j+d /\cursor t(strlit "i")(strlit "n")j size /\has_word t(strlit "dst")dst /\
has_word t(strlit "src")src /\Qz53c.copy_prefix initial t dst src j.
Proof.
intros Size Pos AD AS Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i) as remaining;revert i Heqremaining s;induction remaining as [rem IH] using(well_founded_induction N.lt_wf_0).
intros i -> s Off Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite(chunk_guard_eval _ _ _ _ true i size Cur Bound Fit ltac:(discriminate)) in Run.
destruct(N.leb_spec(i+d)size) as [Go|Stop].
2:{ injection Run as <-;exists i;split;[exact Off|auto 8 with arith]. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as R;rewrite Body in R;destruct r;contradiction || discriminate Run. }
destruct Cur as (I & N);pose proof(run_word_block count 0 d initial (dec_clock s) u dst src i size D S Sep AD AS ltac:(rewrite N.add_0_r;exact Off) ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix) DB SB I Body) as New;rewrite N.add_0_r,<-Size in New.
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite Body in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->has_word s key w ->has_word u key w).
{ intros k w C V;pose proof(counter_effect_sound _ _ _ C (dec_clock s) _ V) as Q;rewrite Body in Q;cbn [effect_post] in Q;rewrite(proj1 WORD_ADD_0) in Q;exact Q. }
exact(IH (size-(i+d)) ltac:(lia) (i+d) eq_refl u ltac:(lia) Go (conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB) New Run).
Qed.
End Qz57f.
