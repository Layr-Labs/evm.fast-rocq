From Candidate Require Import ProofBatch0002 ProofBatch0004 ProofBatch0000 ProofBatch0007 ProofBatch0039 ProofBatch0024 ProofBatch0029 ProofBatch0025 ProofBatch0010 ProofBatch0037 ProofBatch0038 ProofBatch0003 ProofBatch0012 ProofBatch0027 ProofBatch0023 ProofBatch0028 ProofBatch0014 ProofBatch0011 ProofBatch0006 ProofBatch0009 ProofBatch0005 ProofBatch0001 ProofBatch0032 ProofBatch0013 ProofBatch0021 ProofBatch0019 ProofBatch0035 ProofBatch0020 ProofBatch0015 ProofBatch0008 ProofBatch0022 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0034 ProofBatch0036 ProofBatch0030.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.

Module Qz680.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import asm.
Import Qz67a Qz656.
Import Qz67b Qz657 Qz54.
Import Qz67c Qz14a Qz55.
Import Qz67e Qz650 Qz64f Qz651 Qz14b Qz629 Qz627.
Import Qz151 Qz56f Qz67f Qz152 Qz591 Qz67 Qz184 Qz14e Qz189 Qz4a Qz62d Qz67d Qz47.
Import lemmas.
Import Qz158.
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
End Qz680.

Module Qz681.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import asm.
Import Qz67a Qz656.
Import Qz67b Qz657 Qz54.
Import Qz67c Qz14a Qz55.
Import Qz67e Qz650 Qz64f Qz651 Qz14b Qz629 Qz627.
Import Qz151 Qz56f Qz67f Qz152 Qz591 Qz67 Qz184 Qz14e Qz189 Qz4a Qz62d Qz67d Qz47.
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
End Qz681.

Module Qz682.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import asm.
Import Qz67a Qz656.
Import Qz67b Qz657 Qz54.
Import Qz67c Qz14a Qz55.
Import Qz67e Qz650 Qz64f Qz651 Qz14b Qz629 Qz627.
Import Qz151 Qz56f Qz67f Qz152 Qz591 Qz67 Qz184 Qz14e Qz189 Qz4a Qz62d Qz67d Qz47.
Import lemmas.
Import Qz680 Qz158 Qz681 Qz654 Qzef.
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
End Qz682.

Module Qz683.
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
Import Qz64d Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Import Qzd4 Qz184.

Import Qz678 Qz514 Qz515 Qz14e.
Import Qz151 Qz682 Qz65d Qz16c.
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
End Qz683.

Module Qz684.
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
Import Qz64d Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Import Qz184.

Import Qz514 Qz515 Qz14e.
Import Qz151 Qz682 Qz16c.
Import Qz683 Qz678 Qz551 Qz65d Qz169 Qz167 Qz157 Qz16b Qz188 Qz155 Qz52d Qzd4.
Import Qz52c Qz531 Qz512 Qz505 Qz183 Qz14a.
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
Import Qz64d Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Import Qz184.

Import Qz514 Qz515 Qz14e.
Import Qz151 Qz682 Qz16c.
Import Qz683 Qz678 Qz551 Qz65d Qz169 Qz167 Qz157 Qz16b Qz188 Qz155 Qz52d Qzd4.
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
End Qz685.

Module Qz686.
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
Import Qz684 Qz685 Qz683.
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
End Qz686.

Module Qz687.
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
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz502 Qz596 Qz65f Qz530.
Import Qz685 Qz683 Qz595.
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
End Qz687.

Module Qz688.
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
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz502 Qz596 Qz65f Qz530.
Import Qz685 Qz595.
Import Qz683 Qz684 Qz183.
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
End Qz688.

Module Qz689.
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
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz502 Qz596 Qz65f Qz530.
Import Qz183 Qz54d Qz66b Qz55f Qz554 Qz556.
Import Qz687 Qz688 Qz683.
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
End Qz689.

Module Qz68a.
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
Import Qz16b Qz16c.
Import Qz5a6 Qz66a Qz5a4 Qz5a5 Qz686 Qz689 Qz685 Qz683.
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
End Qz68a.

Module Qz68b.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531.
Import Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552.

Import Parameters.

Import Qz5a2.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz573 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3.
Import Qz5a4 Qz5a6.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz58a Qz17f Qz18c Qz590.

Import Qz5a7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz591 Qz524 Qz14b Qz166.

Import Qz5ae.
Import Qz5ad.
Import Qz663 Qz664.
Import Qz68a Qz685 Qz683.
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
End Qz68b.

Module Qz68c.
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
Import Qz64d Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Import Qz184.

Import Qz514 Qz515 Qz14e.
Import Qz151 Qz682 Qz16c.
Import Qz683 Qz678 Qz551 Qz65d Qz169 Qz167 Qz157 Qz16b Qz188 Qz155 Qz52d Qzd4.
Import Qz52c Qz531 Qz512 Qz505 Qz183 Qz14a.
Import Qz8c Qz584 Qz583 Qz677 Qz18c.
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
End Qz68c.

Module Qz68d.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531.
Import Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552.

Import Parameters.

Import Qz5a2.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz573 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3.
Import Qz5a4 Qz5a6.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz58a Qz17f Qz18c Qz590.

Import Qz5a7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz591 Qz524 Qz14b Qz166.

Import Qz5ae.
Import Qz5ad.
Import Qz663 Qz664.
Import Qz68a Qz685 Qz683.
Import Qz68b Qz68c.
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
End Qz68d.

Module Qz68e.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531.
Import Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552.

Import Parameters.

Import Qz5a2.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz573 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3.
Import Qz5a4 Qz5a6.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz58a Qz17f Qz18c Qz590.

Import Qz5a7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz591 Qz524 Qz14b Qz166.

Import Qz5ae.
Import Qz5ad.
Import Qz663 Qz664.
Import Qz68a Qz685 Qz683.
Import Qz68b Qz68d.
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
Import Qz65a Qz672 Qz670 Qz66f Qz662.
Import Qz188.
Import Qz678 Qz683 Qz68b Qz68e Qz676 Qz184 Qz682.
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
Import Qz65a Qz672 Qz670 Qz66f Qz662.
Import Qz673 Qz676 Qz655.
Section UnionLifecycle.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).


Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz1e.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End UnionLifecycle.
End Qz690.

Module Qz691.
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
Import Qz65a Qz672 Qz670 Qz66f Qz662.
Import Qz188.
Import Qz678 Qz68e Qz676 Qz184 Qz682.
Import Qz68f Qz690 Qz68b Qz683.



Lemma terminal_table_mono {F}(s:state 64 F) tab bits (P Q:word 64 ->Prop):
(forall ptr,P ptr ->Q ptr) ->owned_terminal_table s tab bits P ->owned_terminal_table s tab bits Q.
Proof.
intros Move(ns & next & N & H & Rows);exists ns,next;split;[exact N|split;[exact H|]].
intros i v I Tag Value;apply Move;exact(Rows i v I Tag Value).
Qed.
End Qz691.

Module Qz692.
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
Import Qz65a Qz672 Qz670 Qz66f Qz662.
Import Qz188.
Import Qz676 Qz50e.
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
End Qz692.

Module Qz693.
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
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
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
End Qz693.

Module Qz694.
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
Import Qz54b Qz158 Qz5b0 Qz515 Qz5b2 Qz5af Qz5b6 Qz5b7 Qz4a.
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
Import Qz5ae Qz5a4 Qz528 Qz521 Qz9d Qz535.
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
End Qz695.

Module Qz696.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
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

Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413.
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
End Qz696.

Module Qz697.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413 Qzfd Qz9d Qz170 Qz1c5.
Import Qz414 Qz1bf Qz1c1 Qz1c0 ProtectedGlobal Qz2b5 Qz9c Qz8c Qz51 Qz4a.
Import alignment.
Import Qz416 Qz67.
Import Qz417 Qz5.
Import Qz418 Qz696.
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
End Qz697.

Module Qz698.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413 Qzfd Qz9d Qz170 Qz1c5.
Import Qz414 Qz1bf Qz1c1 Qz1c0 ProtectedGlobal Qz2b5 Qz9c Qz8c Qz51 Qz4a.
Import alignment.
Import Qz416 Qz67.
Import Qz417 Qz5.
Import Qz418 Qz419 Qz38f Qz197 Qz389 Qz173 Qz38c Qz38d Qz378 Qz4f Qz9f Qz16a.
Import Qz697.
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
Import Qz54b Qz158 Qz5b0 Qz515 Qz5b2 Qz5af Qz5b6 Qz5b7 Qz4a.
Import Qz159 Qz184 Qz4f Qzd4.
Import Qz7 Qz416 Qz694 Qz695 Qz9d Qz698 Qz378 Qz418 Qz414 Qz41a Qz38c.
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
End Qz699.

Module Qz69a.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Definition database_rows:=match db_tail with DecCall _ _ _ _ (Dec _ _ _ (Seq (While g b) _))=>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip) end.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Definition row_work:=4621034542786344334083133964418385287093167.
Lemma database_row_work {F}:@fine_budget F statement_steps (snd database_rows) row_work.
Proof. apply(normal_quote_sound attempt_fixed_prices attempt_fixed_sound);vm_compute;reflexivity. Qed.
End Qz69a.

Module Qz69b.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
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
End Qz69b.

Module Qz69c.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Definition row_loop:=While(fst database_rows)(snd database_rows).
End Qz69c.

Module Qz69d.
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
Import Qz54b Qz158 Qz5b0 Qz515 Qz5b2 Qz5af Qz5b6 Qz5b7 Qz4a.
Import Qz159 Qz184 Qz4f Qzd4.
Import Qz7 Qz416 Qz694 Qz695 Qz9d Qz698 Qz378 Qz418 Qz414 Qz41a Qz38c.
Import Qz699 Qz8f Qz34.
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
End Qz69d.

Module Qz69e.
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
Import Qz54b Qz158 Qz5b0 Qz515 Qz5b2 Qz5af Qz5b6 Qz5b7 Qz4a.
Import Qz159 Qz184 Qz4f Qzd4.
Import Qz7 Qz416 Qz694 Qz695 Qz9d Qz698 Qz378 Qz418 Qz414 Qz41a Qz38c.
Import Qz699 Qz8f Qz34.
Import Qz69d Qz69a Qz41 Qz1c Qz17c Qz2b5 Qz1c5 Qz1 Qz150.
Import Qz64.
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
End Qz69e.

Module Qz69f.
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
Import Qz5f3.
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
Import Qz54b Qz158 Qz5b0 Qz515 Qz5b2 Qz5af Qz5b6 Qz5b7 Qz4a.
Import Qz159 Qz184 Qz4f Qzd4.
Import Qz7 Qz416 Qz694 Qz695 Qz9d Qz698 Qz378 Qz418 Qz414 Qz41a Qz38c.
Import Qz699 Qz8f Qz34.
Import Qz69d Qz69a Qz41 Qz1c Qz17c Qz2b5 Qz1c5 Qz1 Qz150.
Import Qz64.
Import Qz4c Qz69e Qz69c Qz26 Qz2 Qz5f3 Qz69f.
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
End Qz6a0.

Module Qz6a1.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37a Qz74 Qz1fe Qzc3.

Import Qz384 Qz67 Qz4f Qz154 Qz159 Qz5b8 Qz150.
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
Lemma prefix_read {F} a q:falls_through a=true ->read_only no_reads a=true ->Qz42.framed(strlit "t")a=true ->
@header_prefix F q ->@header_prefix F (Seq a q).
Proof.
intros Flow Read Frame IH s t tab ret M T Fit E;destruct(returning_sequence _ _ _ _ _ Flow E) as(u & A & B).
pose proof(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ (proj1 M) A) as MG.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Qz42.framed_sound _ _ Frame _ _ _ A Logic.I);exact T).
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
End Qz6a1.

Module Qz6a2.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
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
End Qz6a2.

Module Qz6a3.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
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
End Qz6a3.

Module Qz6a4.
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
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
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
End Qz6a4.

Module Qz6a5.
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
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a4 Qzd4 Qz184.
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
End Qz6a5.

Module Qz6a6.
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
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a4 Qzd4 Qz184.
Import Qz6a5.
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
End Qz6a6.

Module Qz6a7.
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
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677.
Import Qz6a4 Qzd4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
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
End Qz6a7.

Module Qz6a8.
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
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677.
Import Qz6a4 Qzd4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7.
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
End Qz6a8.

Module Qz6a9.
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
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677.
Import Qz6a4 Qzd4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7.
Import Qz6a8.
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
End Qz6a9.

Module Qz6aa.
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
Import Qz692 Qz679 Qz67a Qz693 Qz677.
Import Qz6a4 Qzd4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz5ba Qz335 Qzf0 Qz6a7 Qz6a8 Qz6a9 Qz64c Qz76.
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
End Qz6aa.

Module Qz6ab.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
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
buffer_range(globals start) ->forall p s,reached Qz1e.entry_call start p s ->buffer_range(globals s).
Proof.
intros M Base Initial;apply(global_at_sites [key] buffer_range).
- intros g h Same (w & W & Bound);exists w;rewrite(Same _ (or_introl eq_refl));auto.
- exact(proj1 M).
- intros p s At Simple;pose proof(excluded_reach foreign_buffer_update(fun _=>true)buffer_only_update Qz1e.entry_call start p s (proj1 M) eq_refl At) as Good.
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
End Qz6ab.

Module Qz6ac.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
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
sk_range(globals start) ->forall p s,reached Qz1e.entry_call start p s ->sk_range(globals s).
Proof. apply(reached_buffer_range sk_key 64 ltac:(change(64<=2952790016);lia) sk_only_update sk_alloc_heap_observer sk_alloc_callees). Qed.
Lemma initialized_sk_range {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->sk_range(globals t).
Proof. apply(initialized_buffer_range sk_key 64 ltac:(change(64<=2952790016);lia) eq_refl). Qed.
End Qz6ac.

Module Qz6ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Definition init_then_block (p:prog 64):=match p with Seq (Call _ f _) _=>bool_decide(f=strlit "state_init")|_=>false end.
Definition init_and_tail:=match prefix_target init_then_block [] (function_body guestFn_run_attempt)with Some q=>q|_=>Skip end.
Definition initialized_attempt_tail:=match init_and_tail with Seq _ q=>q|_=>Skip end.
Definition after_init_name f:=negb(existsb(fun n=>bool_decide(f=strlit n))["state_init";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example initialized_tail_checked:
init_then_block init_and_tail=true /\ output_tail_floor_check initialized_attempt_tail=true /\
output_flow false initialized_attempt_tail=true /\checked_output_tails initialized_attempt_tail=true /\
keeps_key sk_key after_init_name initialized_attempt_tail=true /\
forallb(entry_ok sk_key after_init_name)(functions guestAst)=true /\
forallb(excluded_entry message_entry_observer Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz6ad.

Module Qz6ae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qzde Qz42 Qz60f Qz2c1 Qz2bd Qz2bf Qz18 Qz76 Qz334 Qz67 Qz40 Qzd4 Qz5 Qz4f9.
Open Scope N_scope.
Fixpoint pointer_suffix n(p:prog 64):prog 64:=match n with O=>p|S k=>match p with
|Seq _ b|DecCall _ _ _ _ b=>pointer_suffix k b|_=>Skip end end.
Fixpoint pointer_bindings n(p:prog 64):bool:=match n with O=>true|S k=>match p with
|Seq a b=>frame_statement a && framed(strlit "e")a &&framed(strlit "msg")a &&pointer_bindings k b
|DecCall name _ _ _ b=>negb(bool_decide(strlit "e"=name)) &&negb(bool_decide(strlit "msg"=name)) &&pointer_bindings k b
|_=>false end end.
Definition pointer_result {F} p:=forall(s t:state 64 F) child msg ret,mapped s ->
scratch_order(w2n child)(globals s) ->has_word s(strlit "e")child ->has_word s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t child 112=panSem.Word msg.
Local Opaque evaluate guest_table constructor_routines.
Lemma pointer_prefix {F} n p:pointer_bindings n p=true ->arena_check constructor_routines p=true ->
@pointer_result F (pointer_suffix n p) ->@pointer_result F p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit & E) & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:First;[injection Run as -> ->;exfalso;exact(frame_statement_exit p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret (mapped_preserved _ _ _ _ First M));try assumption.
+ exact(credit_check_sound _ (order_unrelated _) _ (constructor_routines_order _) _ L _ _ _ M Ord First Logic.I).
+ unfold has_word;rewrite(framed_sound _ _ E _ _ _ First Logic.I);exact Base.
+ unfold has_word;rewrite(framed_sound _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as((E & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & Look & Call & Rest & ->).
rewrite(proj1 M) in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret (mapped_preserved _ _ _ _ Call M));try assumption end.
+ exact(constructor_routines_order _ _ L _ _ _ _ Look (dec_clock st) z val M Ord Call).
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ E);exact Base.
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ Msg);exact Arg.
Qed.
Theorem constructor_returns_message {F}:@pointer_result F frame_constructor_tail.
Proof.
apply(pointer_prefix 15 frame_constructor_tail eq_refl constructor_order_checked).
change(@pointer_result F after_bitmap);intros s t child msg ret M (fp & sp & Fp & Sp & Ord) E Msg Room Run.
exact(frame_tail_message_pointer s t fp child msg ret M (ex_intro _ sp (conj Fp(conj Sp Ord))) E Msg Room Run).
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
Import Qz5 Qz3 Qz1 Qz2be Qz2b6 Qz68 Qz51 Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition log_stores:=match log_header with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma log_header_trace {F}(s:state 64 F) l data cap:
has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "cap")cap ->
store_trace s l (ValWord l) [(0,data);(8,n2w 0);(16,cap)] log_stores.
Proof.
unfold has_word;intros Hl Hp Hcap;cbv [log_stores log_header function_body guestFn_lst_new_scratch body store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Theorem new_frame_log_list {F}(s t:state 64 F) fp sp rv:
code s=guest_table ->has_word s(strlit "esz")(n2w 8) ->has_word s(strlit "cap")(n2w 4) ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->evaluate(function_body guestFn_lst_new_scratch,s)=(Some(panSem.Return rv),t) ->
exists l data,rv=ValWord l /\w2n fp<=w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n sp /\
FLOOKUP(globals t)frame_key=Some(ValWord fp) /\FLOOKUP(globals t)scratch_key=Some(ValWord data) /\
gas_cell t l 0=panSem.Word data /\gas_cell t l 8=panSem.Word(n2w 0) /\gas_cell t l 16=panSem.Word(n2w 4).
Proof.
intros Code Size Cap Fp Sp Ord Run.
destruct(scratch_scope (strlit "l")(Const(n2w 24)) log_header s t fp sp rv Code Fp Sp Ord eq_refl Run)
as(u & fin & l & bytes & [= <-] & L & M & Cu & Gu & Low & End & Mt & Gt & Tail).
assert(Fu:FLOOKUP(globals u)frame_key=Some(ValWord fp))by(rewrite Gu,FLOOKUP_UPDATE;exact Fp).
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord l))by(rewrite Gu,FLOOKUP_UPDATE;reflexivity).
set(mul:=Panop Mul [Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64).
destruct(scratch_scope (strlit "p") mul log_stores u fin fp l rv Cu Fu Su Low eq_refl Tail)
as(v & z & data & sz & S & Lv & Mv & Cv & Gv & Floor & Fit & Mz & Gfin & Stores).
assert(Bytes:eval u mul=Some(ValWord(n2w 32))).
{ unfold mul;cbn[eval extra.OPT_MMAP];rewrite L,!FLOOKUP_UPDATE,Size,Cap;reflexivity. }
rewrite Bytes in S;injection S as <-.
assert(B:has_word v(strlit "l")l /\has_word v(strlit "p")data /\has_word v(strlit "cap")(n2w 4)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct B as(Vl & Vd & Vc).
destruct(store_trace_sound v v z _ _ _ _ rv eq_refl (log_header_trace v l data _ Vl Vd Vc) Stores)as(-> & Gz & Mem).
exists l,data;split;[reflexivity|split;[exact Floor|split;[exact Fit|split;[exact End|]]]].
rewrite Gt,Gfin,Gz,Gv,!FLOOKUP_UPDATE;split;[exact Fu|split;[reflexivity|]].
unfold gas_cell;rewrite Mt,Mz;repeat split; (rewrite Mem,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor]).
Qed.
End Qz6af.

Module Qz6b0.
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
Import Qz3 Qz5 Qz1 Qz67 Qz4d Qz2b6 Qz2bd Qz2be Qz18 Qz74 Qz55 Qz56 Qz26 Qz89 Qz8c Qzde Qz51 Qzf5 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2bf.
Definition saved_suffix {F} (limit:N) (p:prog 64):=forall (s t:state 64 F) fp floor e a ret,
mapped s -> scratch_below s fp floor -> has_word s (strlit "e") e -> w2n e+280<=dimword 64 ->
w2n floor<=w2n a<w2n e+limit -> evaluate(p,s)=(Some(panSem.Return ret),t) -> scratch_below t fp floor /\ memory t a=memory s a.
Lemma saved_suffix_store {F limit} off rhs p : limit<=w2n off<280 -> @saved_suffix F limit p ->
@saved_suffix F limit (Seq (Store (Qz1.increment (strlit "e") off) rhs) p).
Proof.
intros Off Safe s t fp floor e a ret M A E Room Band Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & G).
assert (Au:scratch_below u fp floor) by (unfold scratch_below;rewrite G;exact A).
assert (Eu:has_word u (strlit "e") e) by (unfold has_word;rewrite L;exact E).
destruct (Safe u t fp floor e a ret (mapped_preserved _ _ _ _ Put M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|rewrite Eq].
apply (store_above s u (Qz1.increment (strlit "e") off) rhs (e+off)%w (w2n e+limit) M (increment_eval _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma saved_suffix_return {F limit} : @saved_suffix F limit (panLang.Return (Var Local (strlit "e"))).
Proof. intros s t fp floor e a ret M A E Room Band Run;apply return_local_state in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma saved_suffix_bind {F limit} k f args tail : k<>strlit "e" -> @child_callee_safe F f args -> @saved_suffix F limit tail ->
@saved_suffix F limit (DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp floor e a ret M A E Room Band Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct (Call s u vs pc ls sh fp floor a v M A (proj1 Band) V L B) as (Au & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (entry:=st) in Tail end.
assert (Eu:has_word entry (strlit "e") e) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact E).
destruct (Safe entry last fp floor e a ret (mapped_preserved _ _ _ _ B M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|exact (eq_trans Eq Mem)].
Qed.
Lemma saved_suffix_count {F limit} k args tail : k<>strlit "e" -> @saved_suffix F limit tail ->
@saved_suffix F limit (Seq (Call (Some(Some(Local,k),None)) (strlit "htab_count") args) tail).
Proof.
intros Diff Safe s t fp floor e a ret M A E Room Band Run.
set (p:=Call (Some(Some(Local,k),None)) (strlit "htab_count") args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(p,s)) as [[ex|] u] eqn:Call.
{ injection Run as -> ->;exfalso;exact (frame_statement_exit p eq_refl _ _ _ Call). }
assert (Eq:memory_globals u=memory_globals s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [vs|] in Call;try discriminate Call;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L in Call;try discriminate Call.
destruct (clock s=?0) in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct (evaluate(b,_)) as [[res|] z] eqn:Body in Call;[destruct res|];try discriminate Call.
destruct (negb _) in Call;try discriminate Call;destruct (is_valid_value _ _ _ _) in Call;try discriminate Call;injection Call as <-.
rewrite (proj1 M) in L;exact (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) Body). }
pose proof (f_equal snd Eq) as G;change (globals u=globals s) in G.
assert (Au:scratch_below u fp floor) by (unfold scratch_below;rewrite G;exact A).
pose proof (assigned_call_keeps (strlit "e") k (strlit "htab_count") args ltac:(congruence) s e E) as Keep;unfold Qz25.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct (Safe u t fp floor e a ret (mapped_preserved _ _ _ _ Call M) Au Keep Room Band Run) as (At & Last).
split;[exact At|exact (eq_trans Last (f_equal (fun d=>fst d a) Eq))].
Qed.

Definition after_logged_frame:=match after_bitmap with DecCall _ _ _ _ (Seq _ p)=>p|_=>panLang.Skip end.
Theorem log_header_survives_suffix {F}:@saved_suffix F 96 after_logged_frame.
Proof.
do 2(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "del") _ _ _ ltac:(discriminate) (@child_table_safe F)).
do 3(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_call_safe F _)).
apply saved_suffix_store;[split;vm_compute;congruence|].
apply saved_suffix_count;[discriminate|].
do 4(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply saved_suffix_return.
Qed.
End Qz6b0.

Module Qz6b1.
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
Definition fresh_frame_logs {F}(s:state 64 F)(e:word 64):=exists l data,
(exists fp,scratch_below s fp data) /\w2n data+32<=w2n l /\w2n l+24<=w2n e /\gas_cell s e 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\
gas_cell s l 8=panSem.Word(n2w 0) /\gas_cell s l 16=panSem.Word(n2w 4).
Theorem after_bitmap_logs {F}(s t:state 64 F) fp e rv:
mapped s ->scratch_below s fp e ->has_word s(strlit "e")e ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->fresh_frame_logs t e.
Proof.
intros M (sp & Fp & Sp & Ord & Ceiling) Ev Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & ret & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(new_frame_log_list en z fp sp ret (proj1 M) eq_refl eq_refl Fp Sp Ord Call)
as(l & data & -> & Floor & Buf & Header & Fz & Sz & D & N & Cap)end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Store & Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:has_word entry(strlit "e")e /\has_word entry(strlit "logs")l)by
(unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base & Logs).
destruct(stored_word entry u _ (Var Local(strlit "logs")) _ _ (increment_eval entry _ e (n2w 88) Base) Logs Store)as(_ & Pub & Other).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & Gl).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor (N.le_refl _))))).
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(log_header_survives_suffix u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->gas_cell last l i=gas_cell z l i).
{ intros i I;unfold gas_cell;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- rewrite frame_slot_offset by lia;lia. }
exists l,data;split.
- exists fp;exact(proj1(log_header_survives_suffix u last fp data e (e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite frame_slot_offset by lia;lia) Tail)).
- split;[exact Buf|split;[lia|]].
change(gas_cell last e 88=panSem.Word l /\gas_cell last l 0=panSem.Word data /\
gas_cell last l 8=panSem.Word(n2w 0) /\gas_cell last l 16=panSem.Word(n2w 4)).
split;[unfold gas_cell;rewrite Fr;[exact Pub|rewrite frame_slot_offset by lia;lia]|].
rewrite !Fields by lia;auto.
Qed.
End Qz6b1.

Module Qz6b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qzde Qz42 Qz60f Qz2c1 Qz2bd Qz2bf Qz18 Qz76 Qz334 Qz67 Qz40 Qzd4 Qz5 Qz4f9.
Open Scope N_scope.
Import Qz6ae Qz54 Qz6b1.
Section ConstructorPost.
Context {F:Type} (observe:state 64 F->word 64->Prop).
Definition constructor_post p:=forall(s t:state 64 F) child msg ret,mapped s ->
scratch_order(w2n child)(globals s) ->has_word s(strlit "e")child ->has_word s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->observe (state_frame t) child.
Local Opaque evaluate guest_table constructor_routines.
Lemma constructor_prefix_post n p:pointer_bindings n p=true ->arena_check constructor_routines p=true ->
constructor_post (pointer_suffix n p) ->constructor_post p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit & E) & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:First;[injection Run as -> ->;exfalso;exact(frame_statement_exit p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret (mapped_preserved _ _ _ _ First M));try assumption.
+ exact(credit_check_sound _ (order_unrelated _) _ (constructor_routines_order _) _ L _ _ _ M Ord First Logic.I).
+ unfold has_word;rewrite(framed_sound _ _ E _ _ _ First Logic.I);exact Base.
+ unfold has_word;rewrite(framed_sound _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as((E & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & Look & Call & Rest & ->).
rewrite(proj1 M) in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret (mapped_preserved _ _ _ _ Call M));try assumption end.
+ exact(constructor_routines_order _ _ L _ _ _ _ Look (dec_clock st) z val M Ord Call).
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ E);exact Base.
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ Msg);exact Arg.
Qed.
End ConstructorPost.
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

Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Theorem frame_new_observation {F} (observe:state 64 F->word 64->Prop) (s t:state 64 F) msg ret:constructor_post observe after_bitmap ->mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order (w2n child) (globals t) /\ handler_frame_cells child /\observe (state_frame t) child.
Proof.
intros Post Map Msg Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & m & u & last & _ & _ & Mark & Next & ->).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Mark Map).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next) as(vs' & pc' & ls' & rt' & m' & v & last' & _ & _ & Mark' & Next' & ->).
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Mark' Mu).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next') as(args & b & locals' & sh & child & z & last'' & Args & Look & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code v) in Look;rewrite(proj1 Mv),scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(mapped_preserved _ _ _ _ Alloc Mv) as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a) in Alloc end.
destruct(scratch_sized_return (n2w 280) alloc_entry _ _ (proj1 Mv) eq_refl Alloc) as(p & low & _ & Fl & Above & _ & -> & _ & G).
set(child:=scratch_base(n2w 280)p) in *.
assert(Order:scratch_order (w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a) in Rest end.
assert(Base:has_word en (strlit "e") child) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:handler_frame_cells child).
{ apply constructor_cells.
+ exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) en last'' child ret Mz Base Rest).
+ exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(returns_binding_sound _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(constructor_tail_order (w2n child) en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(constructor_prefix_post observe 15 frame_constructor_tail eq_refl constructor_order_checked Post en last'' child msg ret Mz Order Base K (proj1 Cells) Rest).
Qed.
Theorem frame_new_publishes_logs {F}(s t:state 64 F) msg ret:
mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order(w2n child)(globals t) /\handler_frame_cells child /\fresh_frame_logs t child.
Proof.
apply(frame_new_observation fresh_frame_logs).
intros en z child m rv M (fp & sp & Fp & Sp & Ord) Base _ Room Run.
exact(after_bitmap_logs en z fp child rv M (ex_intro _ sp (conj Fp(conj Sp Ord))) Base Room Run).
Qed.
End Qz6b2.

Module Qz6b3.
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

Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz2c4 Qza1.
Theorem frame_open_tail_above_cursor {F} (s t:state 64 F) floor child parent kind msg ret :
code s=guest_table -> child_arena s floor -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n floor) /\
(forall a,w2n floor<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (right;lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.
End Qz6b3.

Module Qz6b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz67 Qzf2 Qz50 Qz4d Qz4e ProtectedGlobal Qz60f Qz1 Qz8c Qz51 Qz1bf Qza1 Qz3bc Qz173 Qz18 Qz3 Qzde.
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
End Qz6b4.

Module Qz6b5.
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
Import Qz2be Qz8c Qz50 Qz51 Qzd4 Qz68 Qz40 Qz154.
Definition scratch_cursors {F}(s:state 64 F)(fp sp:word 64):=
FLOOKUP(globals s)frame_key=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp.
Definition tracks_count {F} (need:bool) names p:=forall(s t:state 64 F) tab fp sp ret,
code s=guest_table ->scratch_cursors s fp sp ->has_word s(strlit "t")tab ->scalar_bindings names s ->
(need=true ->gas_cell s tab 24=panSem.Word(n2w 0)) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 24=panSem.Word(n2w 0).
Lemma count_other {F} need names off e p:off<>n2w 24 ->scalar_field names e=true ->
@tracks_count F need names p -> @tracks_count F need names (Seq(Store(increment(strlit "t")off)e)p).
Proof.
intros Ne Sc Tail s t tab fp sp ret C A T V Z Run.
destruct(scalar_value _ _ _ Sc V)as(v & E).
destruct(single_store_tail _ _ _ _ _ _ _ _ (increment_eval _ _ _ _ T) E Run)as(u' & L & G & O & R').
(* The code mapping is invariant over the entire return and its suffix. *)
assert(Cu:code u'=guest_table)by(pose proof(evaluate_code_invariant _ _ _ _ Run);pose proof(evaluate_code_invariant _ _ _ _ R');congruence).
apply(Tail u' t tab fp sp ret Cu);try exact R'.
- unfold scratch_cursors in *;rewrite G;exact A.
- unfold has_word;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intro N;unfold gas_cell;rewrite O;[apply Z,N|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.
Lemma count_store {F} names p:@tracks_count F true names p ->
@tracks_count F false names (Seq(Store(increment(strlit "t")(n2w 24))(Const(n2w 0)))p).
Proof.
intros Tail s t tab fp sp ret C A T V _ Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & R).
destruct(stored_word s u _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ _ T) eq_refl Put)as(_ & New & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
apply(Tail u t tab fp sp ret (eq_trans(evaluate_code_invariant _ _ _ _ Put) C));try exact R.
- unfold scratch_cursors in *;rewrite G;exact A.
- unfold has_word;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intros _;exact New.
Qed.
Lemma count_alloc {F} need names k e p:k<>strlit "t" ->word_arg e=true ->
@tracks_count F need (k::names)p ->@tracks_count F need names (DecCall k One(strlit "scratch_alloc")[e]p).
Proof.
intros Diff Arg Tail s t tab fp sp ret C (Fp & Sp & Ord) T V Z Run.
destruct(scratch_scope _ _ _ _ _ _ _ _ C Fp Sp Ord Arg Run)as(u & last & ptr & bytes & _ & L & Mem & Cu & Gu & Low & _ & Mt & _ & R).
unfold gas_cell;rewrite Mt;apply(Tail u last tab fp ptr ret Cu);try exact R.
- unfold scratch_cursors;rewrite Gu,!FLOOKUP_UPDATE;auto.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence || exact T.
- intros key In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply V,I].
- intro H;unfold gas_cell;rewrite Mem;apply Z,H.
Qed.
Lemma count_ret {F} names:@tracks_count F true names (panLang.Return(Var Local(strlit "t"))).
Proof.
intros s t tab fp sp ret C A T V Z Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite T in Run;destruct (_<=?_) in Run;[injection Run as <- <-;apply Z;reflexivity|discriminate].
Qed.
Theorem scratch_fields_zero_count {F}:@tracks_count F false table_names table_fields.
Proof.
repeat first [apply count_store|apply count_other;[vm_compute;discriminate|reflexivity|]
|apply count_alloc;[discriminate|reflexivity|]|apply count_ret].
Qed.
End Qz6b5.

Module Qz6b6.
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
Import Qz52e Qz569 Qz670.
Definition distinct_leaf_arrays(tab nodes order:word 64) cap:=
w2n tab+88<=dimword 64 /\w2n nodes+(cap+1)*32<=dimword 64 /\w2n order+(cap+1)*8<=dimword 64 /\
segment_apart tab 88 nodes ((cap+1)*32) /\segment_apart tab 88 order ((cap+1)*8) /\
segment_apart nodes ((cap+1)*32) order ((cap+1)*8).
Lemma distinct_leaf_addresses tab nodes order cap idx pos:
distinct_leaf_arrays tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
(forall i off,i<88 ->w2n off<32 ->(tab+n2w i)%w<>node_field_word nodes idx off) /\
(forall i,i<88 ->(tab+n2w i)%w<>order_slot order pos) /\
(forall off,w2n off<32 ->node_field_word nodes idx off<>order_slot order pos).
Proof.
intros(H & Nodes & Order & NH & OH & NO) I J;unfold segment_apart in *.
assert(Ord:w2n(order_slot order pos)=w2n order+w2n pos*8).
{ rewrite order_slot_offset,frame_slot_offset by lia;lia. }
assert(Node:forall off,w2n off<32 ->w2n(node_field_word nodes idx off)=w2n nodes+w2n idx*32+w2n off)by(intros;apply(bounded_node_field _ _ _ cap);assumption).
split;[intros i off Low Small E;apply(f_equal w2n)in E;rewrite frame_slot_offset,Node in E by lia;lia|split].
- intros i Low E;apply(f_equal w2n)in E;rewrite frame_slot_offset,Ord in E by lia;lia.
- intros off Small E;apply(f_equal w2n)in E;rewrite Node,Ord in E by lia;lia.
Qed.
Lemma apart_node_header_store {F}(s t:state 64 F) tab nodes order idx cap off e value:
distinct_leaf_arrays tab nodes order cap ->w2n idx<=cap ->w2n off<32 ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->eval s e=Some(Val value) ->
evaluate(Store(node_field_address(strlit "n")off)e,s)=(None,t) ->header_frame s t tab.
Proof.
intros Layout Ix O B Id V E;split;[exact(proj1(store_keeps_bindings _ _ _ _ E))|split;[exact(proj1(evaluate_invariants _ _ _ _ E))|]].
intros i Small;apply(store_scalar_other _ _ _ _ _ _ (node_field_eval _ _ _ _ off B Id) V E).
exact(proj1(distinct_leaf_addresses _ _ _ _ idx idx Layout Ix Ix)i off Small O).
Qed.
Lemma apart_leaf_after_copy_result {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
distinct_leaf_arrays tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord idx /\valid_field t nodes idx 24 (bytes*n2w 8)%w /\memory t(order_slot order pos)=panSem.Word idx /\gas_cell t tab 24=panSem.Word(pos+n2w 1)%w) /\
(forall a,~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->
memory t a=memory s a).
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (apart_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (apart_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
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
destruct (apart_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
destruct(distinct_leaf_addresses tab nodes order cap idx pos Layout Ix Bound)as(NH & OH & NO).
assert(Sep:(tab+n2w 48)%w<>node_field_word nodes idx(n2w 24))by(apply NH;reflexivity).
assert(Sep1:node_field_word nodes idx(n2w 24)<>order_slot order pos)by(apply NO;reflexivity).
assert(Sep2:node_field_word nodes idx(n2w 24)<>(tab+n2w 24)%w)by(intro E;apply(NH 24 (n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E).
assert(Sep3:order_slot order pos<>(tab+n2w 24)%w)by(intro E;apply(OH 24 ltac:(reflexivity));symmetry;exact E).
split.
{ apply(leaf_mark_result endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
unfold has_word;rewrite Le;first[exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first[exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
intros a Outside DOrd DCount;assert(D:forall k,List.In k [0;8;16;24] ->a<>node_field_word nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
assert(O:memory fin a=memory endst a).
{ apply(leaf_mark_other endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
try solve[apply D;cbn;auto 6];unfold has_word;rewrite Le;
first[exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first[exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;
rewrite(store_scalar_other pre endst _ (Var Local(strlit "pos")) _ (Word pos) (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16 a (D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(store_scalar_other u z _ (Var Local(strlit "value")) _ value (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8 a (D 8 ltac:(cbn;auto))).
exact(store_scalar_other one u _ (panLang.Const(n2w 0)) _ (Word(n2w 0)) (node_field_eval one _ _ _ (n2w 0) B I1) eq_refl S0 a (D 0 ltac:(cbn;auto))).
Qed.
End Qz6b6.

Module Qz6b7.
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
Import Qz5b0.
Import Qz6b6 Qz670.
Lemma apart_leaf_copy {F} (s t:state 64 F) tab keys idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n keys+idx*stride+size<=dimword 64 ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
locals t=locals s /\forall a,(w2n a+8<=w2n keys+idx*stride \/ w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;lia) Run) as (Loc & O).
split;[exact Loc|];intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Definition apart_insertion_layout {F}(s:state 64 F)tab keys nodes order pos size stride cap:=
distinct_leaf_arrays tab nodes order cap /\segment_apart tab 88 keys ((cap+1)*stride) /\
0<stride /\size<=stride /\size+32<dimword 64 /\w2n keys+(cap+1)*stride<=dimword 64 /\
leaf_table_slot s tab 0(n2w size) /\leaf_table_slot s tab 8(n2w stride) /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 24 pos /\leaf_table_slot s tab 48 order.
Theorem apart_constructed_leaf_result {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
w2n idx<=cap ->w2n pos<=cap ->apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord idx /\valid_field t nodes idx 24 (n2w size*n2w 8)%w /\memory t(order_slot order pos)=panSem.Word idx /\gas_cell t tab 24=panSem.Word(pos+n2w 1)%w) /\
(forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a).
Proof.
intros Code T I V Ix Bound (Ranges & Apart & Positive & Width & Small & KeyRoof & Len & Str & Key & Nodes & Count & Ord) Run.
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
assert(Offset:w2n keys+w2n idx*stride<dimword 64)by nia.
assert(KeyEnd:w2n keys+w2n idx*stride+size<=dimword 64)by nia.
destruct(apart_leaf_copy two u tab keys (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 KeyEnd Offset Small Copy)as(Lu & Frame).
assert(Hu:forall f,f+8<=88 ->gas_cell u tab f=gas_cell two tab f).
{ intros f In;apply Frame;rewrite frame_slot_offset by(destruct Ranges as(H & _);lia);unfold segment_apart in Apart;nia. }
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(apart_leaf_after_copy_result u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores)as(Result & Keep).
split;[exact Result|intros a Outside Out Dist CountDist;transitivity(memory u a);[exact(Keep a Out Dist CountDist)|exact(Frame a Outside)]].
Qed.
Theorem apart_constructed_leaf {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
w2n idx<=cap ->w2n pos<=cap ->apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros C T I V Ix Bound Layout Run.
exact(proj2(apart_constructed_leaf_result s t tab idx size stride keys nodes order pos cap value ret C T I V Ix Bound Layout Run)).
Qed.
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
Import Qz6b7 Qz6b6.
Lemma apart_unused_leaf {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Dist & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & NodeRoom & _).
assert (Small:cap+2<dimword 64)by lia.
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
assert(LayoutP:apart_insertion_layout pre tab keys nodes order pos size stride cap).
{ unfold apart_insertion_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(apart_constructed_leaf pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ix ltac:(lia) LayoutP Tail a Above Out Entry CountDist).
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
Import Qz52d Qz153 Qzef Qz6b8 Qz6b7 Qz378 Qz3b5.
Definition first_table_writes (tab keys nodes order idx pos:word 64)(size stride:N):footprint:=fun a=>
(w2n keys+w2n idx*stride<w2n a+8 /\w2n a<w2n keys+w2n idx*stride+size) \/internal_cells nodes idx a \/a=order_slot order pos \/
exists i,List.In i [24;56;64] /\a=(tab+n2w i)%w.
Lemma first_insert_apart {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> writes_within(first_table_writes tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run A L Call)as Shape.
cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(shaped_one val Shape)as(w & ->);lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- apply(apart_unused_leaf entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call).
+ destruct(N.le_gt_cases(w2n cell+8)(w2n keys+w2n idx*stride));[now left|right;apply NNPP;intro No;apply Apart;left;lia].
+ intro X;apply Apart;right;now left.
+ intro X;apply Apart;right;right;now left.
+ intro X;apply Apart;right;right;right;exists 24;split;[cbn;auto|exact X].
+ intro X;apply Apart;right;right;right;exists 64;split;[cbn;auto|exact X].
- intro X;apply Apart;right;right;right;exists 56;split;[cbn;auto|exact X].
Qed.
Theorem empty_setter_apart {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> writes_within(first_table_writes tab keys nodes order idx pos size stride)(memory s)(memory t).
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
assert(Layout0:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by
(change(apart_insertion_layout z tab keys nodes order pos size stride cap);unfold apart_insertion_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(first_insert_apart st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Qz6b9.

Module Qz6ba.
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
Definition scratch_table_order (tab keys nodes ord parent:word 64) stride cap:=
scratchStart<=w2n ord /\ w2n ord+(cap+1)*8<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n keys /\
w2n keys+(cap+1)*stride<=w2n tab /\w2n tab+88<=w2n parent.
Lemma reverse_array_separation tab keys nodes ord parent stride cap:
scratch_table_order tab keys nodes ord parent stride cap ->
distinct_leaf_arrays tab nodes ord cap /\segment_apart tab 88 keys ((cap+1)*stride).
Proof. intros(_ & O & N & K & H);pose proof(w2n_lt parent);unfold distinct_leaf_arrays,segment_apart;repeat split;lia. Qed.
Lemma scratch_set_writes_inside tab keys nodes ord parent idx pos size stride cap:
scratch_table_order tab keys nodes ord parent stride cap ->w2n idx<=cap ->w2n pos<=cap ->size<=stride ->
forall a,first_table_writes tab keys nodes ord idx pos size stride a ->
scratchStart<w2n a+8 /\w2n a<w2n parent.
Proof.
intros(Low & O & N & K & H) I J Len a [Copy|[Node|[->|(i & In & ->)]]];pose proof(w2n_lt parent)as Big.
- split;nia.
- destruct Node as(i & In & ->);assert(Small:i<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Fit:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(bounded_node_field _ _ _ cap),Fit by(try rewrite Fit;lia);lia.
- rewrite order_slot_offset,frame_slot_offset by lia;lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
Qed.
Theorem scratch_first_union_frame {F}(s t:state 64 F)tab keys nodes ord parent idx pos key value ret cap:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
scratch_table_order tab keys nodes ord parent 24 cap ->
root_known_empty s tab ->node_header s tab(n2w 0)idx cap 24 ->w2n idx<=cap ->w2n pos<cap ->
leaf_table_slot s tab 0(n2w 20) ->leaf_table_slot s tab 8(n2w 24) ->leaf_table_slot s tab 32 keys ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 24 pos ->leaf_table_slot s tab 48 ord ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall P:footprint,(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
exists W,disjoint_cells P W /\writes_within W (memory s)(memory t).
Proof.
intros M T Key V Layout Root Head I J Len Str Keys Nodes Count Ord Run P Band.
exists(first_table_writes tab keys nodes ord idx pos 20 24);split.
- intros a Read W;destruct(scratch_set_writes_inside tab keys nodes ord parent idx pos 20 24 cap Layout I ltac:(lia) ltac:(lia) a W);destruct(Band a Read);lia.
- apply(empty_setter_apart s t tab idx 20 24 keys nodes ord pos cap (panSem.Word value) ret M T V Root Head I J);[|exact Run].
destruct(reverse_array_separation _ _ _ _ _ _ _ Layout)as(Ranges & Apart);pose proof Layout as(_ & _ & _ & K & _).
unfold apart_insertion_layout;split;[exact Ranges|split;[exact Apart|]];repeat first[exact Len|exact Str|exact Keys|exact Nodes|exact Count|exact Ord|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End Qz6ba.

Module Qz6bb.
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
Definition deletion_header_words (keys nodes ord:word 64):list (N*word 64):=
[(0,n2w 20);(8,n2w 24);(16,n2w 4);(24,n2w 0);(32,keys);(40,nodes);(48,ord);(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,n2w 4)].
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:
has_word s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->
evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->
forall i,i<88 ->off<88 ->gas_cell u tab i=if N.eq_dec i off then panSem.Word val else gas_cell s tab i.
Proof.
intros T V E i Small Off;destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ T) V E)as(_ & New & Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply offset_equal in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold has_word in *;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_ |-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_ |-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=
let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(return_after_store _ _ _ _ _ _ run)as(next & put & tail);
lazymatch type of put with evaluate(Store _ ?rhs,?st)=_ =>
pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local) ltac:(resolve_local) put)as effect end;
destruct(store_keeps_bindings _ _ _ _ put)as(loc & gl);
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put) previous_code)as new_code.
End Qz6bb.

Module Qz6bc.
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
Import Qz6ba Qz6bb Qz16b Qz184 Qz67 Qz18 Qz4a Qz51 Qz14e.
Definition fresh_scratch_deletion {F}(s:state 64 F)tab parent:=
exists keys nodes ord,scratch_table_order tab keys nodes ord parent 24 4 /\
forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell s tab i=panSem.Word w.
End Qz6bc.

Module Qz6bd.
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

Lemma scratch_scope_aligned {F} name expr tail (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) frame_key=Some(ValWord fp) ->
FLOOKUP (globals s) scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> word_arg expr=true ->
evaluate(DecCall name One (strlit "scratch_alloc") [expr] tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) ptr bytes,eval s expr=Some(ValWord bytes) /\
locals u=locals s |+ (name,ValWord ptr) /\ memory u=memory s /\ code u=guest_table /\
globals u=globals s |+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr /\ w2n ptr+w2n bytes<=w2n sp /\ aligned 3 ptr=true /\
memory t=memory last /\ globals t=globals last /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Alloc & Run & ->).
cbn [extra.OPT_MMAP] in A;destruct (eval s expr) as [v|] eqn:V in A;try discriminate A;injection A as <-.
destruct (word_arg_value _ _ _ Arg V) as [bytes ->];unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return bytes _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) scratch_key=Some(ValWord p)) in S0;rewrite Sp in S0;injection S0 as <-.
change (FLOOKUP (globals s) frame_key=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(scratch_base bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact (eq_trans Cz C)|apply Room,Order|].
unfold scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:
has_word s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->
evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->
forall i,i<88 ->off<88 ->gas_cell u tab i=if N.eq_dec i off then panSem.Word val else gas_cell s tab i.
Proof.
intros T V E i Small Off;destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ T) V E)as(_ & New & Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply offset_equal in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold has_word in *;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_ |-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_ |-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=
let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(return_after_store _ _ _ _ _ _ run)as(next & put & tail);
lazymatch type of put with evaluate(Store _ ?rhs,?st)=_ =>
pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local) ltac:(resolve_local) put)as effect end;
destruct(store_keeps_bindings _ _ _ _ put)as(loc & gl);
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put) previous_code)as new_code.

Theorem deletion_table_fields_cursor {F}(s t:state 64 F)tab fp parent ret:
code s=guest_table ->scratchStart<=w2n fp ->w2n fp<=w2n tab ->w2n tab+88<=w2n parent ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord tab) ->
has_word s(strlit "t")tab ->has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "stride")(n2w 24) ->
has_word s(strlit "cap")(n2w 4) ->has_word s(strlit "ncap")(n2w 4) ->
evaluate(Qz2be.table_fields,s)=(Some(panSem.Return ret),t) ->
exists keys nodes ord,ret=ValWord tab /\scratch_table_order tab keys nodes ord parent 24 4 /\aligned 3 nodes=true /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros Code Floor Order Roof Fp Sp T KL Str Cap Ncap Run;cbv[Qz2be.table_fields table_header function_body guestFn_htab_new_scratch body]in Run.
record_field tab 0 (n2w 20:word 64) Run Code s0 R0 C0 Field0.
record_field tab 8 (n2w 24:word 64) R0 C0 s1 R1 C1 Field1.
record_field tab 16 (n2w 4:word 64) R1 C1 s2 R2 C2 Field2.
record_field tab 24 (n2w 0:word 64) R2 C2 s3 R3 C3 Field3.
lazymatch type of R3 with evaluate(DecCall ?key One _ [?e] ?tail,_)=_=>destruct(scratch_scope_aligned key e tail s3 t fp tab ret C3 ltac:(resolve_global) ltac:(resolve_global) ltac:(lia) eq_refl R3)as(s4 & last4 & keys & bytes4 & Value4 & Loc4 & Mem4 & C4 & Gl4 & Low4 & Span4 & Al4 & Back4 & Gb4 & R4);
assert(E4:eval s3 e=Some(ValWord(n2w 120)))by resolve_local end.
rewrite E4 in Value4;injection Value4 as <-;change(w2n keys+120<=w2n tab)in Span4.
assert(Field4:forall i,gas_cell s4 tab i=gas_cell s3 tab i)by(unfold gas_cell;now rewrite Mem4).
record_field tab 32 (keys) R4 C4 s5 R5 C5 Field5.
lazymatch type of R5 with evaluate(DecCall ?key One _ [?e] ?tail,_)=_=>destruct(scratch_scope_aligned key e tail s5 last4 fp keys ret C5 ltac:(resolve_global) ltac:(resolve_global) ltac:(lia) eq_refl R5)as(s6 & last6 & nodes & bytes6 & Value6 & Loc6 & Mem6 & C6 & Gl6 & Low6 & Span6 & Al6 & Back6 & Gb6 & R6);
assert(E6:eval s5 e=Some(ValWord(n2w 160)))by resolve_local end.
rewrite E6 in Value6;injection Value6 as <-;change(w2n nodes+160<=w2n keys)in Span6.
assert(Field6:forall i,gas_cell s6 tab i=gas_cell s5 tab i)by(unfold gas_cell;now rewrite Mem6).
record_field tab 40 (nodes) R6 C6 s7 R7 C7 Field7.
lazymatch type of R7 with evaluate(DecCall ?key One _ [?e] ?tail,_)=_=>destruct(scratch_scope_aligned key e tail s7 last6 fp nodes ret C7 ltac:(resolve_global) ltac:(resolve_global) ltac:(lia) eq_refl R7)as(s8 & last8 & ord & bytes8 & Value8 & Loc8 & Mem8 & C8 & Gl8 & Low8 & Span8 & Al8 & Back8 & Gb8 & R8);
assert(E8:eval s7 e=Some(ValWord(n2w 40)))by resolve_local end.
rewrite E8 in Value8;injection Value8 as <-;change(w2n ord+40<=w2n nodes)in Span8.
assert(Field8:forall i,gas_cell s8 tab i=gas_cell s7 tab i)by(unfold gas_cell;now rewrite Mem8).
record_field tab 48 (ord) R8 C8 s9 R9 C9 Field9.
record_field tab 56 (n2w 0:word 64) R9 C9 s10 R10 C10 Field10.
record_field tab 64 (n2w 1:word 64) R10 C10 s11 R11 C11 Field11.
record_field tab 72 (n2w 0:word 64) R11 C11 s12 R12 C12 Field12.
record_field tab 80 (n2w 4:word 64) R12 C12 s13 R13 C13 Field13.
assert(LastT:has_word s13(strlit "t")tab)by resolve_local.
rewrite evaluate_eqn in R13;cbn[evaluate_body eval]in R13;rewrite LastT in R13;destruct(_<=?_)in R13;[injection R13 as <- <-|discriminate R13].
exists keys,nodes,ord;split;[reflexivity|split;[unfold scratch_table_order;change((4+1)*8)with 40;change((4+1)*32)with 160;change((4+1)*24)with 120;lia|split;[exact Al6|]]].
split;[|split;[rewrite Gb4,Gb6,Gb8;change(FLOOKUP(globals s13)scratch_key=Some(ValWord ord));resolve_global|lia]].
intros i w In;unfold gas_cell;rewrite Back4,Back6,Back8;change(gas_cell s13 tab i=panSem.Word w).
assert(Small:i<88).
{ clear - In;unfold deletion_header_words in In;repeat destruct In as[In|In];
[..|contradiction];injection In as <- <-;reflexivity. }
rewrite (Field13 i Small eq_refl),(Field12 i Small eq_refl),(Field11 i Small eq_refl),
(Field10 i Small eq_refl),(Field9 i Small eq_refl),(Field8 i),(Field7 i Small eq_refl),
(Field6 i),(Field5 i Small eq_refl),(Field4 i),(Field3 i Small eq_refl),
(Field2 i Small eq_refl),(Field1 i Small eq_refl),(Field0 i Small eq_refl).
clear - In;unfold deletion_header_words in In;repeat destruct In as[In|In];
[..|contradiction];injection In as <- <-;reflexivity.
Qed.
Theorem scratch_deletion_constructor_full {F}(s t:state 64 F)fp sp ret:
code s=guest_table ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 4) ->
evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(scratch_scope_aligned (strlit "t")(panLang.Const(n2w 88)) table_header s t fp sp ret C Fp Sp Order eq_refl Run)
as(entry & last & tab & bytes & Val & L & _ & Ce & G & Low & Ext & At & Mt & Gt & Tail).
injection Val as <-;change(w2n tab+88<=w2n sp)in Ext.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride & u & Str & T & ->).
assert(Str24:stride=ValWord(n2w 24)).
{ cbn[eval extra.OPT_MMAP]in Str;rewrite L,FLOOKUP_UPDATE,Key in Str;injection Str as <-;vm_compute;reflexivity. }
subst stride;destruct(returned_decl _ _ _ _ _ _ _ T)as(cap & z & Value & Guard & ->).
cbn[eval set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Value;injection Value as <-.
lazymatch type of Guard with evaluate(_,?en)=_=>set(st:=en)in Guard end.
assert(Ncap:has_word st(strlit "ncap")(n2w 4))by reflexivity.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard.
change(negb(bool_decide ((n2w 0:word 64)=n2w 0)))with false in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;cbn[evaluate_body]in Guard.
assert(Tb:has_word st(strlit "t")tab /\has_word st(strlit "key_len")(n2w 20) /\has_word st(strlit "stride")(n2w 24) /\has_word st(strlit "cap")(n2w 4)).
{ unfold st,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct Tb as(Tb & K & S & P).
destruct(deletion_table_fields_cursor st z tab fp sp ret Ce Floor Low Ext ltac:(change(FLOOKUP(globals entry)frame_key=Some(ValWord fp));rewrite G,FLOOKUP_UPDATE;exact Fp) ltac:(change(FLOOKUP(globals entry)scratch_key=Some(ValWord tab));rewrite G,FLOOKUP_UPDATE;reflexivity) Tb K S P Ncap Guard)as(keys & nodes & ord & -> & Layout & An & Fields & Cur & Fo).
exists tab,keys,nodes,ord;split;[reflexivity|split;[exact At|split;[exact An|split;[exact Layout|split;[intros i w In;unfold gas_cell;rewrite Mt;exact(Fields i w In)|split;[rewrite Gt;exact Cur|exact Fo]]]]]].
Qed.

Theorem scratch_deletion_constructor_aligned {F}(s t:state 64 F)fp sp ret:
code s=guest_table ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 4) ->
evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w).
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(scratch_deletion_constructor_full s t fp sp ret C Floor Order Fp Sp Key Cap Run)
as(tab & keys & nodes & ord & Ret & At & An & Layout & Fields & _).
exists tab,keys,nodes,ord;exact(conj Ret(conj At(conj An(conj Layout Fields)))).
Qed.
End Qz6bd.

Module Qz6be.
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
Import Qz6b6 Qz6b7 Qz670 Qz50f.
Lemma finish_apart_leaf_layout {F} (s t:state 64 F) tab leaf free next size stride keys nodes order pos cap value ret :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) -> node_header s tab free next cap stride ->
apart_insertion_layout s tab keys nodes order pos size stride cap -> w2n leaf<=cap -> w2n pos<cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes leaf 24 (n2w size*n2w 8)%w /\ memory t(order_slot order pos)=panSem.Word leaf /\
ret=ValWord leaf /\ globals t=globals s /\ node_header t tab free next cap stride /\
apart_insertion_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
destruct(apart_constructed_leaf_result s t tab leaf size stride keys nodes order pos cap value ret C T I V Ix ltac:(lia) Layout Run) as((Id & Tag & Ord & NewCount) & Outside).
assert(New:leaf_table_slot t tab 24 (pos+n2w 1)%w)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Count)|exact NewCount]).
destruct(distinct_leaf_addresses tab nodes order cap leaf pos Ranges Ix ltac:(lia))as(NH & OH & NO).
assert(Frame:forall off,off+8<=88 ->off<>24 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Room Diff;apply Outside.
- rewrite frame_slot_offset by(destruct Ranges as(H & _);lia);unfold segment_apart in Apart;nia.
- intros(k & In & Eq);apply(NH off(n2w k)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq].
- apply OH;lia.
- intro Eq;apply offset_equal in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
assert(Keep:forall off w,off+8<=88 -> off<>24 -> leaf_table_slot s tab off w -> leaf_table_slot t tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|unfold gas_cell;rewrite Frame by assumption];assumption. }
split;[exact Tag|split;[exact Ord|]].
split;[exact(leaf_after_node_returns_index s t leaf ret I Run)|split;[exact(globals_check_sound _ copy_globals_env leaf_after_node eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- unfold apart_insertion_layout;repeat first [assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem in_capacity_apart_leaf_layout {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes next 24 (n2w size*n2w 8)%w /\ memory t(order_slot order pos)=panSem.Word next /\
ret=ValWord next /\ globals t=globals s /\ node_header t tab (n2w 0) (next+n2w 1)%w cap stride /\
apart_insertion_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO).
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (split;[nia|exact Fit]).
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
assert(LayoutP:apart_insertion_layout pre tab keys nodes order pos size stride cap).
{ unfold apart_insertion_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(finish_apart_leaf_layout pre fin tab next (n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp (bind_same _ _ _) Vp HeadP LayoutP Ix P Tail) as (Tag & Ord & Id & Gl & Hf & Lf).
split;[exact Tag|split;[exact Ord|]].
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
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
Import Qz52d Qz153 Qzef Qz6b8 Qz6b7 Qz378 Qz3b5.
Import Qz6b6 Qz6be Qz151 Qz569.
Definition apart_singleton {F}(s:state 64 F) tab idx size stride keys nodes order pos cap:=
apart_insertion_layout s tab keys nodes order (pos+n2w 1)%w size stride cap /\
node_header s tab (n2w 0) (idx+n2w 1)%w cap stride /\gas_cell s tab 56=panSem.Word idx /\
valid_field s nodes idx 24 (n2w size*n2w 8)%w /\ memory s(order_slot order pos)=panSem.Word idx.
Lemma first_insert_apart_singleton {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> apart_singleton t tab idx size stride keys nodes order pos cap.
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
destruct(in_capacity_apart_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag & Ord & -> & Gl & Hd & Lay).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put)as(_ & New & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off w,off<88 ->off<>56 ->leaf_table_slot z tab off w ->leaf_table_slot post tab off w).
{ intros off w B D [Valid Old];split;[rewrite Dom;exact Valid|unfold gas_cell;rewrite Else;[exact Old|]].
intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
change(apart_singleton post tab idx size stride keys nodes order pos cap).
destruct Lay as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
destruct(distinct_leaf_addresses tab nodes order cap idx pos Ranges Ix ltac:(lia))as(NH & OH & _).
split;[unfold apart_insertion_layout;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
split;[intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Hd;exact Case]|].
split;[exact New|split].
- destruct Tag as(Link & In);split;[unfold node_link;rewrite Else;[exact Link|intro Eq;apply(NH 56(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq]|rewrite Dom;exact In].
- rewrite Else;[exact Ord|intro Eq;apply(OH 56 ltac:(reflexivity));symmetry;exact Eq].
Qed.
Theorem empty_setter_apart_singleton {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> apart_singleton t tab idx size stride keys nodes order pos cap.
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
assert(Layout0:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by
(change(apart_insertion_layout z tab keys nodes order pos size stride cap);unfold apart_insertion_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
exact(first_insert_apart_singleton st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Qz6bf.

Module Qz6c0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz155 Qz510 Qz52d Qz157 Qz14e Qz153 Qzd4 Qz4a Qz159 Qz18 Qz1 Qz378 Qz5 Qz3 Qz184 Qz6b7 Qz6b8 Qz16b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Placement-generic footprint of the table writers on a table whose header [tab,tab+88) and arrays (keys, nodes,
   order) are arbitrary address ranges: a protected word apart from all four segments is kept. *)
Definition seg_apart(a base:word 64) len:=w2n a+8<=w2n base \/w2n base+len<=w2n a.
Definition table_apart(a tab keys nodes order:word 64) stride cap:=
seg_apart a tab 88 /\seg_apart a keys((cap+1)*stride) /\seg_apart a nodes((cap+1)*32) /\seg_apart a order((cap+1)*8).
Definition table_room(tab keys nodes order:word 64) stride cap:=
w2n tab+88<=dimword 64 /\w2n keys+(cap+1)*stride<=dimword 64 /\w2n nodes+(cap+1)*32<=dimword 64 /\w2n order+(cap+1)*8<=dimword 64.
Lemma header_word_apart(a tab:word 64) off:off+8<=88 ->w2n tab+88<=dimword 64 ->seg_apart a tab 88 ->a<>(tab+n2w off)%w.
Proof.
intros O R S E;subst a;unfold seg_apart in S;rewrite frame_slot_offset in S by lia;lia.
Qed.
Lemma node_field_unsigned'(nodes i:word 64) cap off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->off<32 ->
w2n(node_field_word nodes i(n2w off))=w2n nodes+w2n i*32+off.
Proof.
intros R I O;change(dimword 64)with 18446744073709551616 in R.
unfold node_field_word,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 32)by lia;rewrite(N.mod_small off)by lia.
rewrite(N.mod_small(w2n i*32))by lia;rewrite(N.mod_small(w2n i*32+off))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma order_slot_unsigned'(order pos:word 64) cap:w2n order+(cap+1)*8<=dimword 64 ->w2n pos<=cap ->
w2n(order_slot order pos)=w2n order+w2n pos*8.
Proof.
intros R I;change(dimword 64)with 18446744073709551616 in R.
unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 8)by lia;rewrite(N.mod_small(w2n pos*8))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma node_cell_apart(a nodes i:word 64) cap off:w2n i<=cap ->off+8<=32 ->w2n nodes+(cap+1)*32<=dimword 64 ->
seg_apart a nodes((cap+1)*32) ->a<>node_field_word nodes i(n2w off).
Proof. intros I O R S E;subst a;unfold seg_apart in S;rewrite(node_field_unsigned' nodes i cap off R I ltac:(lia))in S;lia. Qed.
Lemma internal_cells_apart(a nodes i:word 64) cap:w2n i<=cap ->w2n nodes+(cap+1)*32<=dimword 64 ->
seg_apart a nodes((cap+1)*32) ->~internal_cells nodes i a.
Proof. intros I R S(k & In & E);apply(node_cell_apart a nodes i cap k I ltac:(cbn in In;lia) R S E). Qed.
Lemma order_slot_apart(a order pos:word 64) cap:w2n pos<=cap ->w2n order+(cap+1)*8<=dimword 64 ->
seg_apart a order((cap+1)*8) ->a<>order_slot order pos.
Proof. intros I R S E;subst a;unfold seg_apart in S;rewrite(order_slot_unsigned' order pos cap R I)in S;lia. Qed.

(* htab_new_node with an empty free list writes only the next counter. *)


(* htab_new_internal with an empty free list: the next counter and the four cells of the new node. *)



(* htab_new_leaf with an empty free list: the key slot, the new node, the order slot, the leaf count and next. *)
Lemma new_leaf_apart {F}(s t:state 64 F)(tab next keys nodes order pos a:word 64) size stride cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
table_room tab keys nodes order stride cap ->table_apart a tab keys nodes order stride cap ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout Run(R & Rk & Rn & Ro)(S & Sk & Sn & So).
pose proof Layout as(_ & _ & _ & Width & _).
assert(Mul:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
apply(apart_unused_leaf s t tab next size stride keys nodes order pos cap value ret M T V Head Ix P Layout Run).
- unfold seg_apart in Sk;destruct Sk as[L|H];[left;lia|right;lia].
- exact(internal_cells_apart a nodes next cap Ix Rn Sn).
- exact(order_slot_apart a order pos cap ltac:(lia) Ro So).
- exact(header_word_apart a tab 24 ltac:(lia) R S).
- exact(header_word_apart a tab 64 ltac:(lia) R S).
Qed.
End Qz6c0.

Module Qz6c1.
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
Import Qz6ba Qz512 Qz531 Qz510 Qz6be Qz6bf.
Definition outside_deletion (parent a:word 64):=w2n a+8<=scratchStart \/w2n parent<=w2n a.
Lemma scratch_write_excluded tab keys nodes ord parent idx pos a:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n idx<=4 ->w2n pos<=4 ->outside_deletion parent a ->
~first_table_writes tab keys nodes ord idx pos 20 24 a.
Proof. intros L I J Outside W;destruct(scratch_set_writes_inside tab keys nodes ord parent idx pos 20 24 4 L I J ltac:(change(20<=24);lia) a W);unfold outside_deletion in Outside;lia. Qed.
Lemma scratch_relink_frame {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p ret:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros L BI BL BN BP T Ns I Lf N P Run a Out.
destruct(insertion_relink_values s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w & _ & In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=4 ->List.In off [0;8;16;24] ->a<>node_field_word nodes i(n2w off)).
{ intros i off B O Eq;apply(scratch_write_excluded _ _ _ _ _ i i a L B B Out);right;left;exists off;auto. }
assert(Header:a<>(tab+n2w 56)%w).
{ intro Eq;apply(scratch_write_excluded _ _ _ _ _ p p a L BP BP Out);right;right;right;exists 56;split;[cbn;auto|exact Eq]. }
unfold relink_word_pairs in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try (symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=node_field_word nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption) ltac:(cbn;auto 6) Eq)end].
Qed.
End Qz6c1.

Module Qz6c2.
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
Import Qz6ba Qz512 Qz531 Qz510 Qz6be Qz6bf.
Import Qz6c1 Qz505.
Theorem scratch_internal_split_frame {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p bit ret:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->
unused_node_header s tab ni(n2w 4) ->leaf_table_slot s tab 40 nodes ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Layout BI BL BN BP Head Ns Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(unused_internal_words entry z tab nodes ni (n2w 4) bit id Code eq_refl eq_refl Head BI Ns Call)as(-> & Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Keep:forall a,a<>(tab+n2w 64)%w ->~internal_cells nodes ni a ->memory z a=memory s a).
{ intros a D Out;rewrite Words,initialized_word_elsewhere by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros(off & In & Eq);destruct(reverse_array_separation _ _ _ _ _ _ _ Layout)as(Ranges & _).
apply(proj1(distinct_leaf_addresses _ _ _ _ ni ni Ranges BI BI)40(n2w off)ltac:(reflexivity));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(scratch_relink_frame pre fin tab keys nodes ord parent ni nl n p ret Layout BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try exact Outside;try (apply bind_other;[discriminate|assumption]).
- change(memory z a=memory s a);apply Keep;intro Bad;apply(scratch_write_excluded _ _ _ _ _ ni ni a Layout BI BI Outside).
+ right;right;right;exists 64;split;[cbn;auto|exact Bad].
+ right;now left.
Qed.
End Qz6c2.

Module Qz6c3.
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
Import Qz6ba Qz512 Qz531 Qz510 Qz6be Qz6bf.
Import Qz6c1 Qz6c2.
Theorem scratch_allocation_pair_frame {F}(s t:state 64 F) tab keys nodes ord parent bit value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")(n2w 1) ->has_word s(strlit "p")(n2w 0) ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region (Lay & Head & Root & Tag & Ord) M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(apart_insertion_layout s tab keys nodes ord(n2w 1)20 24 4)in Lay.
change(node_header s tab(n2w 0)(n2w 2)4 24)in Head.
assert(B:w2n(n2w 2:word 64)<=4)by(change(2<=4);lia).
assert(J:w2n(n2w 1:word 64)<4)by(change(1<4);lia).
destruct(in_capacity_apart_leaf_layout entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value id M eq_refl eq_refl Head B J Lay Call)as(_ & _ & -> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Alloc:unused_node_header pre tab(n2w 3)(n2w 4))by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(scratch_internal_split_frame pre fin tab keys nodes ord parent(n2w 3)(n2w 2)(n2w 1)(n2w 0)bit ret Region);try (change(3<=4);lia);try (change(2<=4);lia);try (change(1<=4);lia);try (change(0<=4);lia);try exact Alloc;try exact Ns;try exact Tail;try exact Outside;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- pose proof(scratch_write_excluded _ _ _ _ _ (n2w 2)(n2w 1)a Region B ltac:(change(1<=4);lia) Outside)as Out.
apply(apart_unused_leaf entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value _ M eq_refl eq_refl Head B J Lay Call).
+ destruct(N.le_gt_cases(w2n a+8)(w2n keys+w2n(n2w 2:word 64)*24));[now left|right;apply NNPP;intro No;apply Out;left;lia].
+ intro Hit;apply Out;right;now left.
+ intro Hit;apply Out;right;right;now left.
+ intro Hit;apply Out;right;right;right;exists 24;split;[cbn;auto|exact Hit].
+ intro Hit;apply Out;right;right;right;exists 64;split;[cbn;auto|exact Hit].
Qed.
End Qz6c3.

Module Qz6c4.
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
Lemma returned_set_table_aligned {F}(s t:state 64 F) tab ret:
mapped s ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->aligned 3 tab.
Proof.
intros M T Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & _).
change(eval s (panLang.Load One (increment(strlit "t")(n2w 0)))=Some v)in Read;cbn[eval]in Read.
rewrite(increment_eval s _ _ _ T)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)as[D|D];[|discriminate Read].
apply mapped_word_aligned;rewrite <-(proj2 M);rewrite(proj1 WORD_ADD_0)in D;exact D.
Qed.
Theorem fresh_deletion_union_set {F}(s t:state 64 F)parent tab key value ret P:
mapped s ->frame_record parent ->fresh_scratch_deletion s tab parent ->has_word s(strlit "t")tab ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
exists W,disjoint_cells P W /\writes_within W (memory s)(memory t).
Proof.
intros M Fr (keys & nodes & ord & Layout & Cells) T K V Run Band.
assert(Ftab:frame_record tab).
{ pose proof(returned_set_table_aligned s t tab ret M T Run)as Al;destruct Fr as(_ & Roof & _);destruct Layout as(Lo & A & B & C & End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(deletion_header_words keys nodes ord) ->leaf_table_slot s tab i w).
{ intros i w Small Div In;exact(conj(scalar_frame_access s tab i M Ftab ltac:(lia) Div)(Cells i w In)). }
apply(scratch_first_union_frame s t tab keys nodes ord parent (n2w 1)(n2w 0)key value ret 4 M T K V Layout);try exact Run;try exact Band;try reflexivity.
{ apply Cells;cbn;auto 12. }
{ intros off w [Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
all:apply Slots;try reflexivity;cbn;auto 12.
Qed.
End Qz6c4.

Module Qz6c5.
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
Import Parameters.
Import Qz6c3 Qz6ba Qz6c1 Qz6bf Qz6b7 Qz6c4 Qz542 Qz3d2.
Lemma scratch_singleton_root {F}(s:state 64 F)tab keys nodes ord parent:
mapped s ->frame_record parent ->scratch_table_order tab keys nodes ord parent 24 4 ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->leaf_table_slot s tab 56(n2w 1).
Proof.
intros M Fr Region (( _ & _ & _ & _ & _ & _ & Len & _) & _ & Root & _).
split;[|exact Root].
assert(Ftab:frame_record tab).
{ destruct Fr as(_ & Roof & _);destruct Region as(Lo & A & B & C & End);split;[lia|split;[lia|]].
apply mapped_word_aligned;rewrite <-(proj2 M);pose proof(proj1 Len)as Al;rewrite(proj1 WORD_ADD_0)in Al;exact Al. }
exact(scalar_frame_access s tab 56 M Ftab ltac:(lia) eq_refl).
Qed.
Theorem scratch_split_setup {F}(s t:state 64 F)tab keys nodes ord parent d value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->
w2n d<160 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region Fr State Strict M T D V Run a Out.
pose proof State as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _ & _ & Tag & _).
pose proof(scratch_singleton_root s tab keys nodes ord parent M Fr Region State)as Root.
destruct(terminal_setup_call s t insertion_allocations nodes (n2w 1)(n2w 160)d ret Tag D ltac:(change(w2n d<=160);lia)
(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ T (proj1 Root)(proj2 Root)) Run)
as (u & fin & N & P & Frame & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Frame;exact M).
assert(Su:apart_singleton u tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(apart_singleton(state_frame u)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite Frame;exact State).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite <-End,<-Frame.
apply(scratch_allocation_pair_frame u fin tab keys nodes ord parent d value ret Region Su Mu);try assumption.
all:unfold has_word;match goal with |- FLOOKUP _ ?k=_=>rewrite(Keep k eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));assumption end.
Qed.
End Qz6c5.

Module Qz6c6.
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
Import Qz6c5 Qz6c1 Qz6ba Qz6bf Qz6b7 Qz584.
Theorem scratch_singleton_comparison {F}(s t:state 64 F)tab keys nodes ord parent a b value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w 20) ->has_word s(strlit "leaf")(n2w 1) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
forall x,outside_deletion parent x ->memory t x=memory s x.
Proof.
intros Region Fr State M T B A Len Leaf V Run x Out.
destruct(compared_access_path s t a b 20 ret M B A Len (or_introl eq_refl) Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Small & New & Frame)].
all:change(memory(state_frame t)x=memory s x);rewrite Frame.
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof State as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
apply(proj2(update_existing_footprint pre fin nodes(n2w 1)value ret (header_read_at _ _ _ _ Tp (proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact Leaf]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up)).
intro Eq;apply(scratch_write_excluded _ _ _ _ _ (n2w 1)(n2w 1)x Region ltac:(change(1<=4);lia) ltac:(change(1<=4);lia) Out);right;left;exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
apply(scratch_split_setup pre fin tab keys nodes ord parent d value ret Region Fr State Small M);try exact New;try exact Out.
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qz6c6.

Module Qz6c7.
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
Import Qz514 Qz17f.
Import Qz6c5 Qz6c1 Qz6ba Qz6bf Qz6b7 Qz6c6.
Theorem scratch_second_set {F}(s t:state 64 F)tab keys nodes ord parent key value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region Fr State M T K V Run a Out.
pose proof(scratch_singleton_root s tab keys nodes ord parent M Fr Region State)as Root.
pose proof State as(( _ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _) & _ & _ & Tag & _).
assert(Tree:ordered_nodes s nodes(n2w 160)(fun i=>i=n2w 1)(fun _=>n2w 160)).
{ intros i ->;split;[exact Tag|split;[reflexivity|contradiction]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Oe:ordered_nodes entry nodes(n2w 20*n2w 8)%w (fun i=>i=n2w 1)(fun _=>n2w(20*8))) by(rewrite word_mul_n2w;exact Tree).
destruct(lookup_terminal_result entry z tab (n2w 20) nodes(n2w 1) _ _ val eq_refl Len Ns Root Oe eq_refl Call) as (leaf & -> & Valid & Terminal).
change(leaf=n2w 1) in Valid;subst leaf.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")(n2w 1)) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite L in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+n2w 1*n2w 24)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(n2w 1*n2w 24+n2w 0))%w)=Some(ValWord(keys+n2w 1*n2w 24)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(S0:apart_singleton st0 tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(apart_singleton(state_frame st0)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite F0;exact State).
change(memory last a=memory(state_frame s)a);rewrite <-F0.
apply(scratch_singleton_comparison st0 last tab keys nodes ord parent (keys+n2w 1*n2w 24)%w key value ret Region Fr S0 (mapped_preserved _ entry _ _ Call M)).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- exact Adr.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact L.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- exact End.
- exact Out.
Qed.
End Qz6c7.

Module Qz6c8.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz151 Qz152 Qz32 Qz14e Qz150 Qz2d Qz14f Qzf Qz12f Qz80 Qz0.
Import Qz180 Qzf0.

Import Qz524 Qz53d Qz14a Qz18a Qz158 Qz8f Qz4d Qz184 Qz182 Qz54.

(* The linked (non-strict) form of ordered_nodes: every live node has its bit field, at most the key width, and an
   internal live node (bit below the key width) has live children. The walks only use this part, and it is kept by
   every set without key-routing facts. *)
Definition linked_nodes {F} (s:state 64 F) nodes bits (live:word 64->Prop) (tag:word 64->word 64) :=
forall i, live i -> valid_field s nodes i 24 (tag i) /\ w2n(tag i)<=w2n bits /\
(tag i<>bits -> exists l h,valid_field s nodes i 8 l /\ valid_field s nodes i 16 h /\ live l /\ live h).



Lemma leaf_walk_linked {F} (s t:state 64 F) nodes bits live tag i :
linked_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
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
linked_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|right;exact(break_at_leaf_tag (dec_clock s) u nodes i bits (tag i) B I K (proj1(O _ Live)) E)]].
Qed.
Theorem lookup_linked_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> linked_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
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
destruct(leaf_walk_linked entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
Theorem insertion_walk_linked {F} (s t:state 64 F) nodes bits live tag d :
linked_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d -> w2n d<=w2n bits -> walk_positions s live ->
evaluate(insert_loop,s)=(None,t) -> walk_positions t live.
Proof.
remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> O B D Cut (i & p & I & Live & P & Parent) Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard (strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i,p;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> walk_positions u live /\ linked_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "d") d).
{ intro Rep;destruct(O _ Live) as (Tag & Width & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i res B I D Tag ltac:(rewrite Eq;lia) E Rep) as (Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne) as (l & h & L & H & VL & VH).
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
Theorem insertion_setup_linked {F} (s t:state 64 F) tail nodes root bits live tag d ret :
linked_nodes s nodes bits live tag -> live root -> has_word s (strlit "d") d -> w2n d<=w2n bits ->
eval s (table_slot 40)=Some(ValWord nodes) -> eval s (table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,walk_positions u live /\ state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true -> key<>strlit "nodes" -> key<>strlit "n" -> key<>strlit "p" ->
FLOOKUP(locals u) key=FLOOKUP(locals s) key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ state_frame fin=state_frame t.
Proof.
intros O Live D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
assert (Pos:walk_positions entry live).
{ exists root,(n2w 0);split;[apply bind_same|split;[exact Live|split;[apply bind_other;[discriminate|apply bind_same]|auto]]]. }
exists u,fin;split.
- exact(insertion_walk_linked entry u nodes bits live tag d O ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
ltac:(repeat(apply bind_other;[discriminate|]);exact D) Cut Pos Loop).
- pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns N P;pose proof(proj1(walk_preserves_sound key insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) key=FLOOKUP(locals entry) key) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz6c8.

Module Qz6c9.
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
Import Qz1 Qzc Qz10 Qz157 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.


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
Import Qz6ba Qz512 Qz531 Qz510 Qz6bf.
Import Qz6c0 Qz6c2 Qz6c1 Qz6c3 Qz6be Qz16b Qz53d Qz182 Qz151 Qz54 Qz58c Qz584 Qz18c Qz17f Qz524 Qz14b Qz166 Qz153 Qz6c7 Qz6c8.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The relink stores and the internal split of htab_set's insert path on a table in any placement. *)
Lemma relink_apart {F}(s t:state 64 F)(tab keys nodes ord ni nl n p a:word 64) stride cap ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros(R & _ & Rn & _)(S & _ & Sn & _) BI BL BN BP T Ns I Lf N P Run.
destruct(insertion_relink_values s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w & _ & In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->a<>node_field_word nodes i(n2w off)).
{ intros i off B O;apply(node_cell_apart a nodes i cap off B ltac:(cbn in O;lia) Rn Sn). }
assert(Header:a<>(tab+n2w 56)%w)by exact(header_word_apart a tab 56 ltac:(lia) R S).
unfold relink_word_pairs in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try (symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=node_field_word nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption) ltac:(cbn;auto 6) Eq)end].
Qed.
Lemma internal_split_apart {F}(s t:state 64 F)(tab keys nodes ord ni nl n p bit a cw:word 64) stride cap ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->distinct_leaf_arrays tab nodes ord cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n ni<=w2n cw ->
unused_node_header s tab ni cw ->leaf_table_slot s tab 40 nodes ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Dist BI BL BN BP Bw Head Ns Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(unused_internal_words entry z tab nodes ni cw bit id Code eq_refl eq_refl Head Bw Ns Call)as(-> & Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Keep:forall c,c<>(tab+n2w 64)%w ->~internal_cells nodes ni c ->memory z c=memory s c).
{ intros c D Out;rewrite Words,initialized_word_elsewhere by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros(off & In & Eq);apply(proj1(distinct_leaf_addresses _ _ _ _ ni ni Dist BI BI)40(n2w off)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(relink_apart pre fin tab keys nodes ord ni nl n p a stride cap ret Room Ap BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try (apply bind_other;[discriminate|assumption]).
- change(memory z a=memory s a);destruct Room as(R & _ & Rn & _);destruct Ap as(S & _ & Sn & _).
apply Keep;[exact(header_word_apart a tab 64 ltac:(lia) R S)|exact(internal_cells_apart a nodes ni cap BI Rn Sn)].
Qed.

(* The insert path's two allocations (leaf at next, internal node at next+1) and the relink, for any capacity and
   placement, with walk positions n, p <= cap and next+1 <= cap. *)
Lemma allocation_pair_apart {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit a:word 64) size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->cap<dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Bn Bp Small M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Alloc:unused_node_header pre tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Layout as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(internal_split_apart pre fin tab keys nodes ord(next+n2w 1)%w next n p bit a(n2w cap)stride cap ret Room Ap Dist);
try (rewrite Ni;lia);try lia;try exact Alloc;try exact Ns;try exact Tail;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
+ rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia.
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- exact(new_leaf_apart entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call Room Ap).
Qed.

(* The whole insert path after first_diff: the walk (insertion_setup_positions: n live, p zero or live) then the
   allocation pair, for an ordered tree whose live indices are <= cap. *)
Lemma insert_path_apart_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->
linked_nodes s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Small O Live B Cut Nodes Root M T D V Run.
destruct(insertion_setup_linked s t insertion_allocations nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Layu:apart_insertion_layout u tab keys nodes ord pos size stride cap)
by(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:node_header u tab(n2w 0)next cap stride)
by(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
refine(allocation_pair_apart u fin tab keys nodes ord pos next i p d a size stride cap value ret Room Ap Layu Headu Nx Ps(B i Li) Bp Small Mu _ _ _ I P Tail).
- unfold has_word;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold has_word;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.



(* After find_leaf: memeq selects the update of the found leaf's value or the general insert path. *)





(* htab_set on a populated ordered table (live root, live indices nonzero and <= cap) with room for two more nodes:
   every word apart from the header and the three arrays is kept. *)





Lemma comparison_cases_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
cap<dimword 64 ->size*8<dimword 64 ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a \/(~(w2n next+1<=cap /\w2n pos<cap) /\exists f g d fin,w2n d<size*8 /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros Room Ap Lay Head Small Bsz O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(compared_access_path s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)];
[left;change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a)|].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(update_existing_footprint pre fin nodes leaf value ret(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact L]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up)as(_ & Keep).
destruct Room as(_ & _ & Rn & _);destruct Ap as(_ & _ & Sn & _).
exact(Keep a(node_cell_apart a nodes leaf cap 8 Bl ltac:(lia) Rn Sn)).
- destruct(classic(w2n next+1<=cap /\w2n pos<cap))as[(Nx & Ps)|No];[left|right;split;[exact No|exists f,g,d,fin;split;[exact Dsm|split;[exact New|exact Frame]]]].
change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:state_frame pre=state_frame s)by reflexivity.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':apart_insertion_layout pre tab keys nodes ord pos size stride cap)by(change(apart_insertion_layout(state_frame pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':node_header pre tab(n2w 0)next cap stride)by(change(node_header(state_frame pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':linked_nodes pre nodes(n2w size*n2w 8)%w live tag)by(change(linked_nodes(state_frame pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(insert_path_apart_linked pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d a live tag size stride cap value ret
Room Ap Lay' Head' Nx Ps Small O' Live B ltac:(rewrite Bits;lia)(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) Mp Tp _ _ New).
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.



Theorem populated_set_cases_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root b a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a \/~(w2n next+1<=cap /\w2n pos<cap).
Proof.
intros Room Ap Lay Head Small Bsz Width O Live B NZ Rs M T K V Run.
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
change(memory last a=memory s a \/~(w2n next+1<=cap /\w2n pos<cap));rewrite<-Same.
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
refine(match comparison_cases_linked st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w a live tag size stride cap value ret Room Ap
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Small Bsz ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Live B
ltac:(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Mst _ _ Adr _ Width Lf(B leaf Valid) _ End with
|or_introl Kept=>or_introl Kept|or_intror(conj No _)=>or_intror No end).
- unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qz6c9.

Module Qz6ca.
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
Lemma relocation_memory_outside_heap {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ aligned 3 next /\ (forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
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
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(destruct Low;[left;lia|right;nia]);rewrite Mu;reflexivity.
Qed.
End Qz6ca.

Module Qz6cb.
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
Import Qz563 Qz565.
Import Qz378.
Import Qz63a Qz6ca.
Theorem grow_arrays_external {F}(s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold grow_arrays in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_outside_heap (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as(nodes & w & fin & Ew & KRoom & _ & _ & KeepK & R1 & F1).
destruct(relocation_memory_outside_heap (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as(order & x & z & Ex & NRoom & _ & _ & KeepN & R2 & F2).
destruct(relocation_memory_outside_heap (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as(stop & y & last & Ey & ORoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as End.
rewrite <-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try (apply Apart;unfold growth_header_offset;tauto);lia.
Qed.
Theorem grow_preserves_external {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grow_arrays_external st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz6cb.

Module Qz6cc.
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
Import Qz635.
Import Parameters SourceSemantics.
Import Qz2f5 Qz541 Qz53c Qz57d Qz57e Qz535 Qz549 Qz636.
Import Qz184 Qz637 Qz566 Qz582 Qz585 Qz189 Qz527.
Import Qz638 Qz5ae Qz5a4 Qz16b.

Import Qz536 Qz17e Qz581 Qz50.
Import Qz155 Qz16d.
Import Qz63a Qz639 Qz16c Qz5bb Qz68.
Import Qz6cb.
Lemma grow_call_external {F}(s t:state 64 F) tab heap cap stride idx:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 64 idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
leaf_table_slot t tab 64 idx /\(forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim (Dc & Cap) (Ds & Str) (Dn & Idx) Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
split.
- split;[change(memaddrs mid (tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn|].
pose proof(grow_header_result en mid tab heap cap stride 64 ret ltac:(auto) Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body) as Keep.
change(gas_cell mid tab 64=panSem.Word idx);change(gas_cell mid tab 64=gas_cell en tab 64) in Keep;exact(eq_trans Keep Idx).
- exact(grow_preserves_external en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem node_allocation_external {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off,(growth_header_offset off \/ off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w) by(apply Apart;right;reflexivity).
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
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (Test:eval two grow_node_test=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next)) as [Grow|No].
- change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_external two u tab heap cap stride next Code T2 Hp Low Lim (conj Dc C) (conj Ds S) (conj Dn Nv) Fit Large Guard) as(Slot & Frame).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
exact(eq_trans(finish_node_footprint u finish tab next ret Tu Slot End cell Dist)(Frame cell Below (fun off H=>Apart off (or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u)) in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(finish_node_footprint two finish tab next ret T2 (conj Dn Nv) End cell Dist).
Qed.
End Qz6cc.

Module Qz6cd.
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

(* htab_grow in any header placement: each stage allocates a fresh block below heap_limit, copies the old array into
   it and stores the new pointer in the header, so every word at or above heap_limit and apart from the header is kept. *)
Definition growth_entry_any {F}(s:state 64 F) tab heap cap stride:=
code s=guest_table /\has_word s(strlit "t")tab /\growth_locals s cap stride /\
has_word s(strlit "ncap")(n2w(2*cap)) /\heap_ptr_at s heap /\w2n heap<=w2n heap_limit.
Lemma grow_stage_keep {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64) ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),growth_entry_any w tab next cap stride /\
(forall a,w2n heap_limit<=w2n a ->a<>(tab+n2w off)%w ->memory w a=memory s a) /\
memory w(tab+n2w off)%w=panSem.Word heap /\w2n heap+(2*cap+1)*d<=w2n next /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code & T & Loc & N & Hp & Limit) E.
destruct(heap_bind_range key _ _ s t heap _ ret Code Hp Limit(growth_amount_named _ _ _ _ _ N(Width _ Loc)) E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert(U:has_word u(strlit "t")tab /\growth_locals u cap stride /\has_word u(strlit "ncap")(n2w(2*cap)) /\has_word u key heap).
{ destruct Loc as(Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(seq_return_after _ _ _ _ _(frame_statement_exit(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(table_arg off)_ heap((cap+1)*d)Cu Dest(grow_amount_eval _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ copy_globals_env(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:has_word v(strlit "t")tab)by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v key heap)by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(stored_word _ _ _(Var Local key)_ _(increment_eval v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lw & Gw).
assert(Tw:has_word w(strlit "t")tab)by(unfold has_word;rewrite Lw;exact Tv).
assert(Locw:growth_locals w cap stride)by(unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert(Nw:has_word w(strlit "ncap")(n2w(2*cap)))by(unfold has_word;rewrite Lw,Lv;exact Nu).
assert(Hw:heap_ptr_at w next)by(unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[exact(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim)))))|split;[|split;[exact Slot|split;[exact Space|split;[exact End|exact Result]]]]].
intros a High Apart;rewrite Other,Outside,Mu;[reflexivity|right;lia|exact Apart].
Qed.

Definition grow_keep_spec {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma grow_stage_spec {F} key off width q cap stride d:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->growth_header_offset off ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@grow_keep_spec F cap stride q ->@grow_keep_spec F cap stride(grow_stage key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(grow_stage_keep key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)
as(next & w & fin & Ew & Keep & _ & _ & End & Result).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a High Apart);exact(Keep a High(Apart off Ho)).
Qed.
Lemma grow_finish_keep {F}(s t:state 64 F) tab heap cap stride ret:growth_entry_any s tab heap cap stride ->
evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory t a=memory s a.
Proof.
intros(_ & T & _ & N & _) E a A16 A80.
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
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & _ & Other2).
rewrite (return_zero_state _ _ _ Ret);cbn [memory empty_locals set_locals].
rewrite Other2,Other1;[reflexivity|exact A16|exact A80].
Qed.
Lemma grow_finish_cap {F}(s t:state 64 F) tab heap cap stride ret:growth_entry_any s tab heap cap stride ->
evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->memory t(tab+n2w 80)%w=panSem.Word(n2w(2*cap)).
Proof.
intros(_ & T & _ & N & _) E.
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
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & Stored & _).
rewrite (return_zero_state _ _ _ Ret);cbn [memory empty_locals set_locals].
exact Stored.
Qed.
Lemma grow_finish_spec {F} cap stride:@grow_keep_spec F cap stride grow_finish.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(grow_finish_keep s t tab heap cap stride ret Entry E a);apply Apart;unfold growth_header_offset;lia.
Qed.

(* Whole htab_grow, mixed layout: the header may be anywhere (e.g. scratch), the new arrays come from alloc below
   heap_limit; every word at or above heap_limit and apart from the header is kept. *)
Theorem grow_keeps_above_heap_fields {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert (Post:@grow_keep_spec F cap stride grow_arrays).
{ unfold grow_arrays;apply (grow_stage_spec _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply (grow_stage_spec _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply (grow_stage_spec _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply grow_finish_spec. }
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




(* The grow call and htab_new_node (either branch) with the header at or above heap_limit (mixed layout). *)





(* The relocated nodes array: after htab_grow the header's nodes slot names a fresh block of (2cap+1) nodes between
   the old heap pointer and heap_limit. *)
Theorem grow_nodes_slot {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
exists ns,memory t(tab+n2w 40)%w=panSem.Word ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit.
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st) in End end.
assert(E0:growth_entry_any e0 tab heap cap stride).
{ unfold growth_entry_any,growth_locals,has_word,e0,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold grow_arrays in End.
destruct(grow_stage_keep(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl)) Rt E0 End)as(n1 & w1 & f1 & E1 & _ & _ & S1 & End1 & R1).
destruct(grow_stage_keep(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl))) Rt E1 End1)as(n2 & w2 & f2 & E2 & _ & Slot & S2 & End2 & R2).
exists n1;split;[|split;[lia|]].
- change(memory last(tab+n2w 40)%w=panSem.Word n1);rewrite<-R1,<-R2.
assert(Hi40:w2n heap_limit<=w2n(tab+n2w 40)%w)by(rewrite frame_slot_offset by lia;lia).
assert(Off:forall off,growth_header_offset off ->off<>40 ->(tab+n2w 40)%w<>(tab+n2w off)%w).
{ intros off O Ne Eq;apply offset_equal in Eq;[lia|reflexivity|unfold growth_header_offset in O;change(dimword 64) with 18446744073709551616;lia]. }
destruct(grow_stage_keep(strlit "order")48(Const(n2w 8))grow_finish cap stride 8 w2 f2 tab n2 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl))) Rt E2 End2)as(n3 & w3 & f3 & E3 & K3 & _ & _ & End3 & R3).
rewrite<-R3,(grow_finish_keep w3 f3 tab n3 cap stride ret E3 End3);[rewrite K3;[exact Slot|exact Hi40|apply Off;unfold growth_header_offset;lia]|apply Off;unfold growth_header_offset;lia|apply Off;unfold growth_header_offset;lia].
- destruct E2 as(_ & _ & _ & _ & _ & L2);lia.
Qed.

(* The header after htab_grow in the mixed layout: capacity doubled, nodes slot fresh below heap_limit, and the other
   header fields (0, 8, 24, 56, 64, 72) kept. *)
Theorem grow_header_above {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 80=panSem.Word(n2w(2*cap)) /\
(forall off,(off=0 \/off=8 \/off=24 \/off=56 \/off=64 \/off=72) ->gas_cell t tab off=gas_cell s tab off).
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
split.
2:{ intros off O;unfold gas_cell;apply(grow_keeps_above_heap_fields s t tab heap cap stride ret Code T Hp Lim Rt D C Ds S Fits Large E).
- rewrite frame_slot_offset by lia;lia.
- intros o G Eq;apply offset_equal in Eq;unfold growth_header_offset in G;[lia|change(dimword 64) with 18446744073709551616;lia|change(dimword 64) with 18446744073709551616;lia]. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st) in End end.
assert(E0:growth_entry_any e0 tab heap cap stride).
{ unfold growth_entry_any,growth_locals,has_word,e0,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold grow_arrays in End.
destruct(grow_stage_keep(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl)) Rt E0 End)as(n1 & w1 & f1 & E1 & _ & _ & _ & End1 & R1).
destruct(grow_stage_keep(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl))) Rt E1 End1)as(n2 & w2 & f2 & E2 & _ & _ & _ & End2 & R2).
destruct(grow_stage_keep(strlit "order")48(Const(n2w 8))grow_finish cap stride 8 w2 f2 tab n2 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl))) Rt E2 End2)as(n3 & w3 & f3 & E3 & _ & _ & _ & End3 & R3).
unfold gas_cell;change(memory last(tab+n2w 80)%w=panSem.Word(n2w(2*cap)));rewrite<-R1,<-R2,<-R3.
exact(grow_finish_cap w3 f3 tab n3 cap stride ret E3 End3).
Qed.

Lemma grow_call_header_above {F}(s t:state 64 F) tab heap cap stride next:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
has_word t(strlit "t")tab /\node_header t tab(n2w 0)next(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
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
split;[unfold has_word;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(grow_keeps_above_heap_fields en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w /\gas_cell mid tab off=panSem.Word w);rewrite Dom.
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+ rewrite(Keep 72 ltac:(lia));exact(Head 72 _ (or_introl eq_refl)).
+ rewrite(Keep 64 ltac:(lia));exact(Head 64 _ (or_intror(or_introl eq_refl))).
+ exact(conj Dc Cap).
+ rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.

(* htab_new_node when it grows (cap < next), header at or above heap_limit. *)
Theorem new_node_grow_above {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->(forall off,(growth_header_offset off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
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
destruct(grow_call_header_above two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)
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

(* htab_new_internal when its allocation grows, header at or above heap_limit: the internal node is written in the
   fresh nodes array, so every word above heap_limit apart from the header is kept. *)
Theorem new_internal_grow_above {F}(s t:state 64 F) tab heap cap stride next bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(exists ns,leaf_table_slot t tab 40 ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->seg_apart cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
destruct(new_node_grow_above entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)
as(-> & _ & (ns & Ns & _ & Up) & Keep).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Nsp:leaf_table_slot pre tab 40 ns) by exact Ns.
destruct(initialize_internal_effect pre fin tab ns next bit ret Tp (bind_same _ _ _) Bp Nsp Tail) as(Id & _ & Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Out:forall cell,w2n heap_limit<=w2n cell ->~internal_cells ns next cell).
{ intros cell High;apply(internal_cells_apart cell ns next(2*cap) Bound Rn);right;lia. }
assert(Hi40:w2n heap_limit<=w2n(tab+n2w 40)%w)by(rewrite frame_slot_offset by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact Up].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,initialized_word_elsewhere by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell High Apart;change(memory fin cell=memory s cell).
rewrite Writes,initialized_word_elsewhere by exact(Out _ High).
change(memory z cell=memory s cell);apply Keep;[exact High|].
intros off O;apply header_word_apart;[unfold growth_header_offset in O;lia|exact Rt|exact Apart].
Qed.

(* The insert path's internal allocation crossing capacity (cap < ni <= 2cap) and the relink, header at or above
   heap_limit: every word above heap_limit apart from the header is kept. *)
Theorem growing_split_above {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
node_header s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
w2n heap_limit<=w2n a ->seg_apart a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run High Apart.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(new_internal_grow_above entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)
as(-> & (ns & Ns & Up) & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns))by exact(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Room:table_room tab ns ns ns 32(2*cap))by(unfold table_room;repeat split;lia).
assert(Ap:table_apart a tab ns ns ns 32(2*cap))by(unfold table_apart,seg_apart;repeat split;[exact Apart|right;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(relink_apart pre fin tab ns ns ns ni nl n p a 32(2*cap) ret Room Ap BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try (apply bind_other;[discriminate|assumption]).
- exact(Keep a High Apart).
Qed.

(* The crossing allocation pair (third distinct key): the leaf at next=cap fits, the internal node at cap+1 grows.
   With the header at or above heap_limit, every word above heap_limit apart from the old table segments is kept. *)
Theorem crossing_pair_above {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64) size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run High.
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
- apply(growing_split_above pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact High;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;
try (rewrite Ni;lia);try lia;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+ exact Next.
+ exact(proj1 Ns).
+ unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(new_leaf_apart entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.

Lemma insert_path_crossing_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->
linked_nodes s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run High.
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
refine(crossing_pair_above u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li) Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail High).
- unfold has_word;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold has_word;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.



Theorem comparison_above_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n heap_limit<=w2n a ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large High O Live B Ns Rs M T K A Len Width L Bl V Run.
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
refine(insert_path_crossing_linked pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) Mp Tp _ _ New High).
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.



Theorem populated_set_above_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n heap_limit<=w2n a ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large High O Live B NZ Rs M T K V Run.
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
refine(comparison_above_linked st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large High ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Live B
ltac:(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Mst _ _ Adr _ Width Lf(B leaf Valid) _ End).
- unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qz6cd.

Module Qz6ce.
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
Definition system_mark_key:=strlit "system_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition system_capture k sh e:=match sh with One=>bool_decide(k=system_mark_key) && operand_eq e output_scratch|_=>false end.
Definition system_guard (e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=system_mark_key) && bool_decide(w=n2w 0)|_=>false end.
Lemma system_guard_eq e:system_guard e=true ->e=nonzero_guard system_mark_key.
Proof.
unfold system_guard;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive system_phase:=unseen|captured|guarded.
Definition keep_decl phase k:=if bool_decide(k<>system_mark_key /\k<>strlit "out") then phase else unseen.
Definition keep_left phase p:=if framed system_mark_key p && framed(strlit "out") p then phase else unseen.
Definition capture_phase phase k sh e:=if system_capture k sh e then captured else keep_decl phase k.
Definition guard_phase phase e:=match phase with captured=>if system_guard e then guarded else unseen|_=>unseen end.
Definition system_checked_call phase f (args:list(exp 64)):=match args with [Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=system_mark_key) then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint system_checked phase(p:prog 64):=match p with
|Dec k sh e q=>system_checked(capture_phase phase k sh e)q
|If g a b=>system_checked(guard_phase phase g)a &&system_checked unseen b
|Seq a b=>system_checked phase a &&system_checked(keep_left phase a)b
|While _ q=>system_checked unseen q
|DecCall _ _ f args q=>system_checked_call phase f args &&system_checked unseen q
|panLang.Call(Some(_,Some(_,(_,q)))) f args=>system_checked_call phase f args &&system_checked unseen q
|panLang.Call _ f args=>system_checked_call phase f args
|_=>true end.
Definition system_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=system_checked unseen(fst(snd(snd d))).
Example all_system_releases_guarded:forallb system_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma system_check_callee {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz81.entry_call s f args b ls sh ->system_checked unseen b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_system_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=Qz1e.entry_call.
Definition observed phase(s:state 64 F):=match phase with unseen=>True|_=>
exists out w capture sh q,reached root start(Dec system_mark_key sh output_scratch q)capture /\
has_word capture(strlit "out")out /\gas_cell capture out 80=panSem.Word w /\has_word s(strlit "out")out /\has_word s system_mark_key w /\(phase=guarded ->w<>n2w 0) end.
Lemma preserve_observed phase (s u:state 64 F):
FLOOKUP(locals u)system_mark_key=FLOOKUP(locals s)system_mark_key ->
FLOOKUP(locals u)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->observed phase s ->observed phase u.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros L O (out & w & st & sh & q & At & K & Cell & Out & M & N);
exists out,w,st,sh,q;unfold has_word in *;rewrite L,O;auto 8.
Qed.
Lemma capture_observed phase k sh e q (s:state 64 F) v:
reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed phase s ->
observed(capture_phase phase k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold capture_phase;destruct(system_capture k sh e) eqn:Q.
- destruct sh;try discriminate Q;apply andb_true_iff in Q as (Key & ReadExpr);apply bool_decide_spec in Key;apply operand_identical in ReadExpr;subst k e.
destruct(shaped_one v(eq_sym Sh)) as (w & ->);destruct(frame_operand_cell _ _ _ _ V) as (out & O & Cell).
exists out,w,s,One,q;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
- unfold keep_decl;destruct(bool_decide _) eqn:Good;[apply bool_decide_spec in Good|exact I].
apply(preserve_observed phase s _);try exact Old;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Lemma true_guard_observed phase g (s:state 64 F) w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->
observed phase s ->observed(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On (out & mark & capture & sh & q & R & K & Cell & O & M & _).
unfold guard_phase;destruct(system_guard g) eqn:Q;[|exact I];apply system_guard_eq in Q;subst g.
exists out,mark,capture,sh,q;split;[exact R|split;[exact K|split;[exact Cell|split;[exact O|split;[exact M|intros _ Z;subst mark]]]]].
cbn [nonzero_guard eval] in G;rewrite M in G;injection G as <-;discriminate On.
Qed.
Theorem system_release_phase p s:code start=guest_table ->reached root start p s ->
exists phase,system_checked phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (phase & Check & Ob);pose proof(path_code _ _ C _ _ Site) as Code;destruct H;cbn [system_checked] in Check.
+ exists(capture_phase phase x sh e);split;[exact Check|eapply capture_observed;eassumption].
+ exists phase;apply andb_true_iff in Check;tauto.
+ exists(keep_left phase p);apply andb_true_iff in Check;split;[tauto|].
unfold keep_left;destruct(_ && _)%bool eqn:Kept;[apply andb_true_iff in Kept as (K & O)|exact I].
apply(preserve_observed phase s u);[exact(framed_sound _ _ K _ _ _ H I)|exact(framed_sound _ _ O _ _ _ H I)|exact Ob].
+ apply andb_true_iff in Check as (A & B);destruct(negb _) eqn:On.
* exists(guard_phase phase g);split;[exact A|exact(true_guard_observed _ _ _ _ H On Ob)].
* exists unseen;exact(conj B I).
+ exists unseen;split;[exact(system_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact(system_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
End Observed.
Theorem guarded_system_words {F} (start s:state 64 F) scratch frame:
code start=guest_table ->reached Qz1e.entry_call start(release_call(strlit "scratch_release")(scratch_operand system_pair))s ->
pair_words system_pair s scratch frame ->scratch<>n2w 0 /\
exists out capture sh q,reached Qz1e.entry_call start(Dec system_mark_key sh output_scratch q)capture /\
has_word capture(strlit "out")out /\gas_cell capture out 80=panSem.Word scratch /\has_word s(strlit "out")out /\gas_cell s out 88=panSem.Word frame.
Proof.
intros C Site (M & out & O & Fm);destruct(system_release_phase start _ s C Site) as (phase & Q & Ob).
destruct phase;try discriminate Q;destruct Ob as (p & mark & st & sh & q & At & K & Cell & P & Local & NZ).
unfold has_word in M,O,P,Local;change(FLOOKUP(locals s)system_mark_key=Some(ValWord scratch)) in M;rewrite M in Local;injection Local as <-.
rewrite O in P;injection P as <-;split;[exact(NZ eq_refl)|exists out,st,sh,q;auto 7].
Qed.
End Qz6ce.

Module Qz6cf.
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
Import Qz2dc Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz2f4 Qz313 Qz45c.
Definition record_release_args a f args names:=
if bool_decide(f=restore_name a) then
(match a with ScratchMark=>reads_local_mark args|FrameMark=>false end) ||
match args with [e]=>known_mark a e names|_=>false end else true.
Fixpoint record_sources a names (p:prog 64):bool:=match p with
|Seq l r=>record_sources a names l &&record_sources a(frame_survivors l names)r
|If _ l r=>record_sources a names l &&record_sources a names r
|While _ b=>record_sources a(frame_survivors b names)b
|Dec k _ e b=>record_sources a(slot_after_value a k e names)b
|DecCall k _ f args b=>record_release_args a f args names &&record_sources a(erase_mark k names)b
|panLang.Call(Some(_,Some(_, (k,b)))) f args=>record_release_args a f args names &&record_sources a(erase_mark k names)b
|panLang.Call _ f args=>record_release_args a f args names
|_=>true end.
Definition record_entry a (d:funname*(list(varname*shape)*(prog 64*shape))):=record_sources a [] (fst(snd(snd d))).
Example checked_record_sources a:forallb(record_entry a)(functions guestAst)=true.
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma record_callee {F} a (s:state 64 F) f args b ls sh:
code s=guest_table ->Qz81.entry_call s f args b ls sh ->record_sources a [] b=true.
Proof.
intros C (vs & V & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof(checked_record_sources a) as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.


Section Records.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Let origin v:=exists p s e,reached root start p s /\uses_mark_expr p e /\record_mark a e=true /\eval s e=Some v.




End Records.
End Qz6cf.

Module Qz6d0.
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
Inductive key_fact:=Unknown | Bytes | Nibbles | InsertEntry.
Definition for_callee (f:funname):=if bool_decide(f=strlit "mpt_set") then Bytes
else if bool_decide(f=strlit "_mpt_insert_node") then InsertEntry else Unknown.
Definition nibble_args:list(exp 64):=map (fun k=>Var Local(strlit k)) ["m";"key";"klen"].
Definition same_arg (e wanted:exp 64):=match e,wanted with
|Var Local a,Var Local b=>bool_decide(a=b)
|RField i(Var Local a),RField j(Var Local b)=>N.eqb i j && bool_decide(a=b)
|Const a,Const b=>bool_decide(a=b)
|_,_=>false end.
Fixpoint same_args es xs:=match es,xs with
|[],[]=>true|e::tail,x::rest=>same_arg e x && same_args tail rest|_,_=>false end.
Lemma same_arg_sound e x:same_arg e x=true ->e=x.
Proof.
destruct e,x;cbn [same_arg];try discriminate;
repeat match goal with |- context[match ?z with _=>_ end]=>destruct z;try discriminate end;
intros H;first [apply bool_decide_spec in H;congruence|
apply andb_true_iff in H as [A B];apply N.eqb_eq in A;apply bool_decide_spec in B;congruence].
Qed.
Lemma same_args_sound es xs:same_args es xs=true ->es=xs.
Proof. revert xs;induction es;intros [|x xs];cbn;try discriminate;auto.
intro H;apply andb_true_iff in H as [A B];rewrite(same_arg_sound _ _ A),(IHes _ B);reflexivity. Qed.
Definition after_binding tag k f (args:list(exp 64)):=match tag with
|Bytes=>if bool_decide(k=strlit "nk") && bool_decide(f=strlit "mpt_nibble_key") &&
same_args args nibble_args then Nibbles else Unknown
|_=>Unknown end.
Definition after_decl tag k:=match tag with Nibbles=>if bool_decide(k=strlit "nk") then Unknown else Nibbles|_=>Unknown end.
Definition insertion_signature (p:prog 64):=match p with Dec a _ _ (Dec b _ _ (Dec c _ _ (Seq(While _ _) _)))=>
bool_decide(a=strlit "result") && bool_decide(b=strlit "slot") && bool_decide(c=strlit "go")|_=>false end.
Definition allow_insert tag f args:=if bool_decide(f=strlit "_mpt_insert_node") then
match tag with Nibbles=>same_args args set_insert_args|_=>false end else true.
Fixpoint check_keys tag (p:prog 64):bool:=
(if insertion_signature p then match tag with InsertEntry=>true|_=>false end else true) &&
match p with
|Seq a b=>check_keys tag a && check_keys Unknown b
|If _ a b=>check_keys tag a && check_keys tag b
|While _ b=>check_keys Unknown b
|Dec k _ _ b=>check_keys(after_decl tag k)b
|DecCall k _ f args b=> match for_callee f with Unknown=>check_keys(after_binding tag k f args)b|_=>false end
|Call (Some(_,Some(_,(_,h)))) f args=>allow_insert tag f args && check_keys Unknown h
|Call _ f args=>allow_insert tag f args
|_=>true end.
Definition key_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=check_keys(for_callee(fst d))(fst(snd(snd d))).
Example guest_keys_checked:forallb key_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_marked:insertion_signature(function_body guestFn__mpt_insert_node)=true.
Proof. reflexivity. Qed.
End Qz6d0.

Module Qz6d1.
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
Definition setter_args_ok known (f:funname) (args:list(exp 64)):bool:=
if bool_decide(f=strlit "mpt_set") then match args with
|[_;_;Const n;_;_]=> w2n n<=?32
|[_;_;Var Local k;_;_]=>known && bool_decide(k=strlit "klen")
|_=>false end else true.
Definition binds_short k f:=bool_decide(k=strlit "klen") && bool_decide(f=strlit "rlp_encode_word").
Fixpoint short_setters (known:bool) (p:prog 64):bool:=
match p with
|Seq a b=>short_setters known a && short_setters false b
|If _ a b=>short_setters known a && short_setters known b
|While _ b|Dec _ _ _ b=>short_setters false b
|DecCall k _ f args b=>setter_args_ok known f args && short_setters (binds_short k f) b
|Call (Some(_,Some(_,(_,h)))) f args=>setter_args_ok known f args && short_setters false h
|Call _ f args=>setter_args_ok known f args
|_=>true end.
Definition short_setter_entry (d:funname*(list(varname*shape)*(prog 64*shape))) :=short_setters false (fst(snd(snd d))).
Example all_setter_sites_checked:forallb short_setter_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_setter_body f ps b sh:FLOOKUP guest_table f=Some(ps,(b,sh)) ->short_setters false b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,sh)) ->short_setters false b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_setter_sites_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
End Qz6d1.

Module Qz6d2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz42 Qz67 Qzde.
Open Scope N_scope.
Local Opaque evaluate.
Definition nibble_length_result (length:word 64) (ret:panSem.v 64):=exists ptr w,
ret=panSem.RStruct[ptr;ValWord w] /\ (w=n2w 64 \/ w=(n2w 2*length)%w).
Definition nibble_returns {F} (p:prog 64):=forall (s t:state 64 F) len ret,
has_word s(strlit "klen")len ->evaluate(p,s)=(Some(panSem.Return ret),t) ->nibble_length_result len ret.
Lemma nibble_seq {F} a b:framed(strlit "klen")a=true ->@nibble_returns F a ->@nibble_returns F b ->@nibble_returns F (Seq a b).
Proof.
intros Frame A B s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s)) as [[r|]u] eqn:R;[injection E as -> ->;eapply A;eassumption|].
eapply B;[unfold has_word;rewrite(framed_sound _ _ Frame s u None R I);exact Len|exact E].
Qed.
Lemma nibble_if {F} g a b:@nibble_returns F a ->@nibble_returns F b ->@nibble_returns F (If g a b).
Proof.
intros A B s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate;destruct(negb _) in E;[eapply A|eapply B];eassumption.
Qed.
Lemma nibble_alloc {F} name sh f es p:strlit "klen"<>name ->@nibble_returns F p ->@nibble_returns F (DecCall name sh f es p).
Proof.
intros D P s t len ret Len E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & rv & u & last & _ & _ & _ & Tail & _).
eapply P;[|exact Tail];unfold has_word;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Len.
Qed.
Lemma nibble_no_return {F} p:frame_statement p=true ->@nibble_returns F p.
Proof. intros C s t len ret _ E;exact(False_rect _ (frame_statement_exit p C s t ret E)). Qed.
Theorem mpt_nibble_key_length {F}:@nibble_returns F (function_body guestFn_mpt_nibble_key).
Proof.
cbn [function_body guestFn_mpt_nibble_key body].
repeat first [apply nibble_seq;[reflexivity| |]|apply nibble_if|apply nibble_alloc;[discriminate|]|solve[apply nibble_no_return;reflexivity]].
all:intros s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;
try discriminate E;try rewrite Len in E;destruct(FLOOKUP _ _) as [ptr|] eqn:P in E;try discriminate;
cbn [option.OPTION_BIND ValWord andb list.EVERY forallb List.map pan_op option_map] in E.
all:destruct(_<=?_) in E;try discriminate E;injection E as <- _.
all: eexists;eexists;split;[reflexivity|].
- left;reflexivity.
- right;reflexivity.
Qed.
Corollary short_key_nibbles {F} (s t:state 64 F) len ret:
has_word s(strlit "klen")len ->w2n len<=32 ->
evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->
exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ w2n w<=64.
Proof.
intros L Size E;destruct(mpt_nibble_key_length s t len ret L E) as (ptr & w & R & [->| ->]);
eexists;eexists;split;[exact R| |exact R|];[reflexivity|].
replace (n2w 2*len)%w with (n2w(2*w2n len):word 64) by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small;[lia|change(2*w2n len<18446744073709551616);lia].
Qed.
End Qz6d2.

Module Qz6d3.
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
Import Qz6d1.
Definition known_short {F} (s:state 64 F) known:=known=true ->exists w,has_word s(strlit "klen")w /\w2n w<=32.
Definition setter_site_fact {F} p (s:state 64 F):=exists known,short_setters known p=true /\known_short s known.
Lemma unknown_short {F} (s:state 64 F):known_short s false.
Proof. discriminate. Qed.
Definition encoder_fact {F} :=forall (s t:state 64 F) args b ls sh v,
code s=guest_table ->entry_call s(strlit "rlp_encode_word")args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<=32.
Local Opaque guest_table evaluate.
Lemma checked_called_setters {F} (s:state 64 F) f es b ls sh:
code s=guest_table ->entry_call s f es b ls sh ->short_setters false b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate].
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok end;[|discriminate].
injection Look as <- _ _;exact(checked_setter_body _ _ _ _ D).
Qed.
Lemma setter_site_child {F} p (s:state 64 F) q u:@encoder_fact F ->
code s=guest_table ->child_run p s q u ->setter_site_fact p s ->setter_site_fact q u.
Proof.
intros Enc C Step (known & Syntax & Bound);destruct Step;cbn [short_setters] in Syntax.
- exists false;auto using unknown_short.
- exists known;apply andb_true_iff in Syntax;tauto.
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply unknown_short].
- exists known;destruct(negb _);apply andb_true_iff in Syntax;tauto.
- exists false;split;[eapply checked_called_setters;eassumption|apply unknown_short].
- exists false;split;[eapply checked_called_setters;eassumption|apply unknown_short].
- exists false;auto using unknown_short.
- exists false;split;[exact Syntax|apply unknown_short].
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply unknown_short].
- exists(binds_short key f);apply andb_true_iff in Syntax;split;[tauto|].
unfold known_short,binds_short;intro Mark;apply andb_true_iff in Mark as [K Fn];apply bool_decide_spec in K,Fn;subst key f.
destruct(Enc s u args body ls rt val C H H0) as (w & -> & Small).
exists w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Small].
Qed.
Theorem setter_site_reached {F} root (start:state 64 F) p s:
@encoder_fact F ->code start=guest_table ->short_setters false root=true ->
reached root start p s ->setter_site_fact p s.
Proof.
intros Enc C Entry R;induction R;[exists false;auto using unknown_short|].
exact(setter_site_child _ _ _ _ Enc (path_code _ _ C _ _ R) H IHR).
Qed.
End Qz6d3.

Module Qz6d4.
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
Import Qz6d1.
Import Qz6d3 Qz2d8.
Local Opaque guest_table.
Lemma setter_arg_length {F} known (s:state 64 F) args vs:
known_short s known ->setter_args_ok known(strlit "mpt_set")args=true ->
OPT_MMAP(eval s)args=Some vs ->
exists a b w d e,vs=[a;b;ValWord w;d;e] /\w2n w<=32.
Proof.
intros Known OK Args;destruct args as [|a [|b [|l [|d [|e tail]]]]];try discriminate OK;try solve[destruct l;try destruct v;discriminate OK].
destruct tail;[|destruct l;try destruct v;discriminate OK].
assert(Len:exists w,eval s l=Some(ValWord w) /\ w2n w<=32).
{ destruct l;cbn [setter_args_ok] in OK;try discriminate OK.
- eexists;split;[reflexivity|apply N.leb_le;exact OK ].
- destruct v;[|discriminate OK];change(known && bool_decide(m=strlit "klen")=true) in OK.
apply andb_true_iff in OK as [K Eq];apply bool_decide_spec in Eq;subst m;exact(Known K). }
destruct Len as (w & V & Small);cbn [OPT_MMAP] in Args;rewrite V in Args.
destruct(eval s a), (eval s b), (eval s d), (eval s e);try discriminate Args.
injection Args as <-;repeat eexists;exact Small.
Qed.
Theorem setter_parameters {F} known (s:state 64 F) args pc ls sh:
known_short s known ->setter_args_ok known(strlit "mpt_set")args=true ->code s=guest_table ->
entry_call s(strlit "mpt_set")args pc ls sh ->
exists w,has_word(set_locals ls(dec_clock s))(strlit "klen")w /\w2n w<=32.
Proof.
intros K Ok C (vs & Args & Look & _);destruct(setter_arg_length known s args vs K Ok Args) as (a & b & w & d & e & -> & Small).
unfold lookup_code in Look;rewrite C,declmpt_set in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh;exists w;split;[|exact Small].
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz6d4.

Module Qz6d5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz389 Qz388 Qz386 Qz362 Qz67 Qz1c6 Qz42 Qz1 Qz3 Qz5 Qz8f Qz40.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition short_encoding (ret:panSem.v 64):=exists size,ret=ValWord(n2w size) /\ 1<=size<=9.
Lemma short_guard_result {F} g a b tail (s t:state 64 F) ret:
evaluate(Seq(If g (Seq(StoreByte a b)(panLang.Return(Const(n2w 1)))) Skip)tail,s)=(Some(panSem.Return ret),t) ->
short_encoding ret \/ evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn Skip) in E;auto].
destruct(evaluate(Seq _ _,s)) as [[r|]u] eqn:R.
- injection E as -> ->;destruct(after_byte_store _ _ _ _ _ _ R) as (z & _ & End).
left;exists 1;split;[exact(proj1(encoding_return z _ (Const(n2w 1)) _ _ eq_refl End))|lia].
- rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(StoreByte a b,s)) as [[r|]z];[discriminate|rewrite evaluate_eqn in R;discriminate].
Qed.
Theorem encoded_index_size {F} (s t:state 64 F) ret:code s=guest_table ->
evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->short_encoding ret.
Proof.
intros C E;destruct(short_guard_result _ _ _ _ _ _ _ E) as [Done|Tail];[exact Done|].
destruct(short_guard_result _ _ _ _ _ _ _ Tail) as [Done|Long];[exact Done|].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Long) as (vs & pc & ls & sh & rv & mid & last & Args & Look & Run & Rest & _).
cbn [OPT_MMAP eval] in Args;destruct(FLOOKUP(locals s)(strlit "w")) as [v|];[injection Args as <-|discriminate].
assert(D:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok eqn:Accept in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh.
apply Bool.andb_true_iff in Accept as [_ Types];apply bool_decide_spec in Types;inversion Types as [|? ? ? ? Shape Other];subst.
destruct v as [[w]| |];try discriminate Shape.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")w) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_be_length_result entry mid w rv V Run) as (n & -> & Bound).
destruct(after_byte_store _ _ _ _ _ _ Rest) as (u & Byte & More).
destruct(returning_sequence (put_be_field (strlit "w")) word_result u last ret eq_refl More) as (z & Call & End).
assert(Nz:has_word z(strlit "ll")(n2w n)).
{ unfold has_word;rewrite(framed_sound (strlit "ll") (put_be_field(strlit "w")) eq_refl u z None Call I),(store_byte_locals _ _ _ _ Byte).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Rv:eval z (Op asm.Add [Const(n2w 1);Var Local(strlit "ll")])=Some(ValWord(n2w(1+n)))).
{ cbn [eval OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[exact(proj1(encoding_return _ _ _ _ _ Rv End))|lia].
Qed.
End Qz6d5.

Module Qz6d6.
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
Import Qz6d1.
Import lemmas.
Import Qz1e Qz6d1 Qz6d3 Qz6d4 Qz6d5 Qz388.
Local Opaque guest_table evaluate.
Theorem index_encoder_fact {F}:@encoder_fact F.
Proof.
intros s t args b ls sh v C (vs & _ & Look & _) E.
assert(D:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B _ _;subst b;destruct(encoded_index_size (set_locals ls(dec_clock s)) t v C E) as (n & -> & Small).
exists(n2w n);split;[reflexivity|];rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
Theorem installed_setter_arguments {F} (start s:state 64 F) kind args b ls sh:
code start=guest_table ->reached Qz1e.entry_call start (Call kind(strlit "mpt_set")args)s ->
Qz81.entry_call s(strlit "mpt_set")args b ls sh ->
exists n,has_word(set_locals ls(dec_clock s))(strlit "klen")n /\w2n n<=32.
Proof.
intros C Site Args;destruct(setter_site_reached Qz1e.entry_call start _ s index_encoder_fact C eq_refl Site) as (known & Q & K).
eapply (setter_parameters known s args b ls sh K);[|exact(path_code _ _ C _ _ Site)|exact Args].
destruct kind as [[dst [[tag [key h]]|]]|];cbn [short_setters] in Q;try exact Q;apply andb_true_iff in Q;tauto.
Qed.
End Qz6d6.

Module Qz6d7.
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
Import Qz6d1.
Import Qz6d0 Qz2da Qz6d2.
Definition key_holds {F} tag (s:state 64 F):Prop:=match tag with
|Unknown=>True|Bytes=>exists w,has_word s(strlit "klen")w /\w2n w<=32
|Nibbles=>exists ptr n,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) /\w2n n<=64
|InsertEntry=>exists n,has_word s(strlit "klen")n /\has_word s(strlit "level")(n2w 0) /\w2n n<=64 end.
Local Opaque guest_table evaluate.
Lemma checked_nibble_binding {F} (s u:state 64 F) tag key f args b ls sh v:
code s=guest_table ->key_holds tag s ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
key_holds (after_binding tag key f args)(set_var key v(set_locals(locals s)u)).
Proof.
intros C K (vs & Args & Look & _) E;destruct tag;cbn [after_binding];try exact I.
destruct(_ && _)%bool eqn:Check;[|exact I].
apply andb_true_iff in Check as [Mark As];apply andb_true_iff in Mark as [Key Fn].
apply bool_decide_spec in Key,Fn;apply same_args_sound in As;subst key f args.
destruct K as (len & L & Small);cbn [nibble_args List.map OPT_MMAP eval] in Args;rewrite L in Args.
destruct(FLOOKUP(locals s)(strlit "m")) as [m|],(FLOOKUP(locals s)(strlit "key")) as [k|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],
(function_body guestFn_mpt_nibble_key,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B Ls Sh;subst b ls sh.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:has_word entry(strlit "klen")len) by(unfold entry,has_word;cbn [locals set_locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_key_nibbles entry u len v B Small E) as (ptr & n & -> & Bound).
exists ptr,n;split;[cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma declared_key_holds {F} (s:state 64 F) tag key val:key_holds tag s ->
key_holds(after_decl tag key)(set_var key val s).
Proof.
destruct tag;cbn [after_decl];try exact(fun _=>I).
intros (ptr & n & P & B);destruct(bool_decide _) eqn:K;[exact I|].
exists ptr,n;split;[|exact B];cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|Ne];[subst key;assert(T:bool_decide(strlit "nk"=strlit "nk")=true) by(apply bool_decide_spec;reflexivity);congruence|exact P].
Qed.
End Qz6d7.

Module Qz6d8.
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
Import Qz6d1.
Import Qz6d0 Qz2da Qz6d2.
Import Qz1e Qz6d6 Qz6d7 Qz2d6 Qz2d9 Qzcb Qz18.
Local Opaque evaluate.
Lemma key_function_checked f ps b sh:FLOOKUP guest_table f=Some(ps,(b,sh)) ->check_keys(for_callee f)b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,sh)) ->check_keys(for_callee f)b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_keys_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque guest_table.
Lemma key_callee_checked {F} (s:state 64 F) f args b ls sh:
code s=guest_table ->Qz81.entry_call s f args b ls sh ->check_keys(for_callee f)b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate Look].
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;exact(key_function_checked _ _ _ _ D).
Qed.
Lemma key_callee_state {F} (start s:state 64 F) tag kind f args b ls sh:
code start=guest_table ->reached Qz1e.entry_call start(Call kind f args)s ->
key_holds tag s ->allow_insert tag f args=true ->Qz81.entry_call s f args b ls sh ->
key_holds(for_callee f)(set_locals ls(dec_clock s)).
Proof.
intros C Site K Ok Args;unfold for_callee;destruct(bool_decide(f=strlit "mpt_set")) eqn:S.
- apply bool_decide_spec in S;subst f;exact(installed_setter_arguments start s kind args b ls sh C Site Args).
- destruct(bool_decide(f=strlit "_mpt_insert_node")) eqn:I;[|exact Logic.I].
apply bool_decide_spec in I;subst f;unfold allow_insert in Ok.
change(match tag with Nibbles=>same_args args set_insert_args|_=>false end=true) in Ok.
destruct tag;try discriminate Ok;apply same_args_sound in Ok;subst args.
destruct K as (ptr & n & P & Size);destruct(set_insert_arguments s ptr n b ls sh P Args (path_code _ _ C _ _ Site)) as (_ & Len & Zero).
exists n;auto.
Qed.
Definition reached_key_fact {F} p (s:state 64 F):=exists tag,check_keys tag p=true /\key_holds tag s.
Theorem installed_keys {F} (start:state 64 F) p s:code start=guest_table ->
reached Qz1e.entry_call start p s ->reached_key_fact p s.
Proof.
intros C R;induction R.
- exists Unknown;split;reflexivity.
- destruct IHR as (tag & Syn & K).
pose proof(path_code _ _ C _ _ R) as Code.
destruct H;cbn [check_keys] in Syn;apply andb_true_iff in Syn as [_ Syn].
+ exists(after_decl tag x);split;[exact Syn|apply declared_key_holds;exact K].
+ exists tag;apply andb_true_iff in Syn;tauto.
+ exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+ exists tag;destruct(negb _);apply andb_true_iff in Syn;tauto.
+ exists(for_callee f);split;[eapply key_callee_checked;eassumption|].
eapply(key_callee_state start s tag kind f args body ls rt C R K);[|exact H].
destruct kind as [[dst [[exc [key h]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
+ pose proof(key_callee_checked s f args body ls rt Code H) as Ch.
exists(for_callee f);split;[exact Ch|destruct(for_callee f);try discriminate Syn;exact I].
+ exists Unknown;exact(conj Syn I).
+ exists Unknown;exact(conj Syn I).
+ exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+ exists(after_binding tag key f args);destruct(for_callee f);try discriminate Syn;split;[exact Syn|].
exact(checked_nibble_binding s u tag key f args body ls rt val Code K H H0).
Qed.
Theorem reached_short_insertion {F} (start s:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start (function_body guestFn__mpt_insert_node)s ->
key_holds InsertEntry s.
Proof.
intros C Site;destruct(installed_keys start _ s C Site) as (tag & Syn & K).
assert(Sound:forall p,check_keys tag p=true ->insertion_signature p=true ->match tag with InsertEntry=>true|_=>false end=true).
{ intros p Q Sig;destruct p;cbn [check_keys] in Q;apply andb_true_iff in Q as [Mark _];rewrite Sig in Mark;exact Mark. }
pose proof(Sound _ Syn body_marked) as Mark;destruct tag;try discriminate Mark;exact K.
Qed.
End Qz6d8.

Module Qz6d9.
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
Import Qz6d0 Qz6d8 Qz393 Qz1e Qz397.
Import alist.
Definition marks_buffer (p:prog 64):=match p with
|DecCall k _ f [Op asm.Add[Var Local a;Var Local b]] _=> bool_decide(k=strlit "buf") && bool_decide(f=strlit "alloc") &&
bool_decide(a=strlit "hl") && bool_decide(b=strlit "payload")
|_=>false end.
Definition measures_header k f (args:list(exp 64)):=bool_decide(k=strlit "hl") && bool_decide(f=strlit "rlp_list_header_len") &&
same_args args [Var Local(strlit "payload")].
Fixpoint check_header fresh (p:prog 64):bool:=
(if marks_buffer p then fresh else true) &&
match p with
| Seq a b|If _ a b=>check_header false a && check_header false b
| While _ b|Dec _ _ _ b=>check_header false b
| DecCall k _ f args b=>check_header(measures_header k f args)b
| Call(Some(_,Some(_,(_,h)))) _ _=>check_header false h
| _=>true end.






Local Opaque guest_table.
End Qz6d9.

Module Qz6da.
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
Import Qz6d0 Qz6d8 Qz393 Qz1e Qz397.
Import alist.
Import Qz6d9 Qze1.
Local Opaque guest_table.








Definition payload_room {F} root (start:state 64 F):=forall s,reached root start fill_buffer s ->mapped s ->
forall n,has_word s(strlit "payload")n ->w2n n+9<dimword 64.
End Qz6da.

Module Qz6db.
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
Import Qz6d0 Qz6d8 Qz393 Qz1e Qz397.
Import alist.
Import Qz6d9 Qze1.
Local Opaque guest_table.
Import Qz6da.
Import Qze0.
Fixpoint has_buffer (p:prog 64):bool:=marks_buffer p ||
match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>has_buffer b
|Seq a b|If _ a b=>has_buffer a || has_buffer b
|_=>false end.
Fixpoint buffer_spine (p:prog 64):bool:=match p with
|Dec _ _ _ b=>buffer_spine b
|DecCall _ _ _ _ b=>(negb(marks_buffer p) || negb(has_buffer b)) && buffer_spine b
|Seq a b=>negb(has_buffer a) && buffer_spine b
|If _ a b=>negb(has_buffer a || has_buffer b)
|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>negb(has_buffer b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=
let p:=fst(snd(snd d)) in (negb(has_buffer p) || bool_decide(fst d=strlit "_node_rlp_finish")) && buffer_spine p.
Example guest_buffer_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Lemma all_spines f ps b rt:FLOOKUP guest_table f=Some(ps,(b,rt)) ->
(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) && buffer_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,rt)) ->(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) && buffer_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_buffer_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma buffer_path_contains {F} (u:state 64 F) p s:caller_path marks_buffer fill_buffer u p s ->has_buffer p=true.
Proof.
induction 1;[reflexivity| | |];cbn [has_buffer];rewrite H;cbn;try assumption.
apply Bool.orb_true_iff;right;assumption.
Qed.
Definition buffer_path_post {F} (post:state 64 F->Prop) p s:=forall u,caller_path marks_buffer fill_buffer u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop) p s:has_buffer p=false ->buffer_path_post post p s.
Proof. intros Missing u P;pose proof(buffer_path_contains u p s P);congruence. Qed.
Lemma clean_buffer_spine p:has_buffer p=false ->buffer_spine p=true.
Proof.
induction p;cbn [has_buffer buffer_spine];try reflexivity;
repeat match goal with |-context[match ?o with _=>_ end]=>destruct o as [o|] || destruct o end;
intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false |-context[?x]=>rewrite H end;
cbn;auto.
Qed.
End Qz6db.

Module Qz6dc.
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
Import Qz397.








Lemma finish_callee_decl:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some
([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table function_body.
End Qz6dc.

Module Qz6dd.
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
Import Qz6d0 Qz6d8 Qz393 Qz1e Qz397.
Import alist.
Import Qz6d9 Qze1.
Local Opaque guest_table.
Import Qz6da.
Import Qze0.
Import Qz6db Qz6dc.
Local Opaque guest_table.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached Qz1e.entry_call start (function_body guestFn__node_rlp_finish) st ->
buffer_path_post post (function_body guestFn__node_rlp_finish) st.
Definition spine_fact p s:=buffer_spine p=true /\buffer_path_post post p s.
Lemma off_spine p s:has_buffer p=false ->spine_fact p s.
Proof. intro H;exact(conj(clean_buffer_spine p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=guest_table ->Qz81.entry_call s f args b ls rt ->
reached Qz1e.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C (vs & _ & L & _) R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D)) as [Name Sp].
split;[exact Sp|destruct(has_buffer p) eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite finish_callee_decl in D;injection D as _ <- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=guest_table ->reached Qz1e.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as [Sp Post];pose proof(path_code _ _ C _ _ R) as Code;destruct H;cbn [buffer_spine] in Sp.
+ split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+ apply andb_true_iff in Sp as [No _];apply off_spine,Bool.negb_true_iff,No.
+ apply andb_true_iff in Sp as [_ S];split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;[reflexivity|exact H|exact Path]].
+ apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as [A B];destruct(negb _);apply off_spine;assumption.
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply off_spine;cbn [has_buffer marks_buffer];apply Bool.negb_true_iff,Sp.
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply andb_true_iff in Sp as [Safe S];destruct(marks_buffer(DecCall key sh f args q)) eqn:Marked.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.


End Transfers.
End Qz6dd.

Module Qz6de.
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
Import Qz394 Qz38b Qz55.
Import Qz396 Qz397.
Import Qz398 Qz3a7 Qz1c5.
Import Qz6d9 Qze1 Qz6dd Qz6db Qze0.
Definition buffer_suffix {F} (dest:state 64 F):=caller_path marks_buffer fill_buffer dest.




Lemma header_payload {F} (dest s:state 64 F):buffer_suffix dest prepend_header s ->
FLOOKUP(locals dest)payload_key=FLOOKUP(locals s)payload_key.
Proof.
intro Path;inversion Path;subst.
match goal with H:caller_path _ _ _ fill_buffer _|-_=>inversion H;subst end.
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- congruence || discriminate.
Qed.
End Qz6de.

Module Qz6df.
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
Import Qz394 Qz38b Qz55.
Import Qz396 Qz397.
Import Qz398 Qz3a7 Qz1c5.
Import Qz6d9 Qze1 Qz6dd Qz6db Qze0.
Import Qz6de Qz395 Qz39c Qz39a.



Definition read_size_word {F}(s:state 64 F)(e:exp 64):option(word 64):=
match eval s e with Some(panSem.Val(panSem.Word w))=>Some w|_=>None end.


Lemma read_size_at {F}(s:state 64 F) e w:eval s e=Some(ValWord w) ->read_size_word s e=Some w.
Proof. intro E;unfold read_size_word;rewrite E;reflexivity. Qed.
End Qz6df.

Module Qz6e0.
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
Local Opaque guestAst guest_table evaluate.
Import Qz6cf Qz323 Qz314 Qz316 Qz313 Qz2f3.
Import Qz318 Qz6df.
Import alignment.








Definition frame_order_check (sp w:word 64):bool :=
(scratchStart<=?w2n w) && (w2n w<=?w2n sp) && (w2n w mod 8=?0).


Lemma frame_order_exact sp w:frame_order_check sp w=true <->safe_frame_mark sp w.
Proof. unfold frame_order_check,safe_frame_mark;rewrite !Bool.andb_true_iff,!N.leb_le,N.eqb_eq,aligned_iff;change (2^3) with 8;tauto. Qed.
End Qz6e0.

Module Qz6e1.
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
Definition truncate_rank {F} (s:state 64 F):N:=1+match eval s(table_arg 24) with
|Some(Val(Word w))=>w2n w|_=>0 end.
Lemma truncate_rank_bound {F} (s:state 64 F):truncate_rank s<=2^64.
Proof.
unfold truncate_rank;destruct(eval s(table_arg 24)) as [[[w]| | ]|];try lia;pose proof(w2n_lt w);change (w2n w<2^64) in H;lia.
Qed.
Lemma truncate_guard_fields {F} (s:state 64 F) v:eval s truncate_guard=Some(ValWord v) ->v<>n2w 0 ->
exists tab saved current,has_word s(strlit "t")tab /\has_word s(strlit "n")saved /\
memaddrs s(tab+n2w 24)%w /\gas_cell s tab 24=Word current /\w2n saved<w2n current.
Proof.
intros G NZ;unfold truncate_guard in G;cbn [eval] in G.
destruct(FLOOKUP(locals s)(strlit "n")) as [[[saved]| | ]|] eqn:N;try discriminate G.
destruct(eval s(table_arg 24)) as [[[current]| | ]|] eqn:C;try discriminate G.
cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec (w2n saved)(w2n current));[|injection G as <-;contradiction].
unfold table_arg in C;cbn [eval] in C.
destruct(FLOOKUP(locals s)(strlit "t")) as [[[tab]| | ]|] eqn:T.
all:try solve[unfold increment in C;cbn [eval extra.OPT_MMAP] in C;rewrite T in C;discriminate C].
rewrite(increment_eval s _ tab _ T) in C;cbn [mem_load mem_load_f ValWord is_wf_shape] in C.
destruct(classical_dec _) as [D|D];[|discriminate C].
destruct(memory s(tab+n2w 24)%w) eqn:Cell;injection C as <-.
exists tab,saved,w;repeat split;assumption.
Qed.
End Qz6e1.

Module Qz6e2.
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
Import Qz161 Qz162.
Import Qz6e1.
Import Qz81.
Definition rollback_loop_extra (_:exp 64)(_:prog 64):option N:=Some((7+5268402250320)*2^64).
End Qz6e2.

Module Qz6e3.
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
Import Qze0.
Lemma binding_return_frame {F} k sh f args q root (start s t:state 64 F) ret :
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
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]].
Qed.
Lemma declaration_return_frame {F} k sh e q root (start s t:state 64 F) ret :
reached root start (Dec k sh e q) s -> evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\ shape_of v=sh /\ reached root start q (set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last) /\ t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[|discriminate];destruct (bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct (evaluate(q,_)) as [r last] eqn:Body;injection E as -> <-.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|split;[exact Body|reflexivity]].
Qed.
End Qz6e3.

Module Qz6e4.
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
Import Qz14c Qz6e3 Qz81 Qze0.
Section Trace.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition reaches_count_site (p:prog 64):=forall (s t:state 64 F) tab,reached root start p s ->code s=guest_table ->
has_word s (strlit "t") tab -> evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u z,reached root start count_stage u /\has_word u (strlit "t") tab /\ state_frame u=state_frame s /\
evaluate(count_stage,u)=(Some(panSem.Return(ValWord(n2w 1))),z) /\ state_frame z=state_frame t.
Lemma count_site_dec k sh e q:k<>strlit "t" -> reaches_count_site q -> reaches_count_site (Dec k sh e q).
Proof.
intros Diff P s t tab Site C T E;destruct (declaration_return_frame _ _ _ _ _ _ _ _ _ Site E) as (v & last & _ & _ & R & Run & ->).
apply (P (set_var k v s) last tab R C);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact T|exact Run].
Qed.
Lemma count_site_bind k sh f es q args pc rt:k<>strlit "t" -> FLOOKUP guest_table f=Some(args,(pc,rt)) ->
@preserves_frame F pc -> reaches_count_site q -> reaches_count_site (DecCall k sh f es q).
Proof.
intros Diff D Pure P s t tab Site C T E;destruct (binding_return_frame _ _ _ _ _ _ _ _ _ _ Site E) as (vs & b & ls & shape & v & u & z & _ & L & _ & B & R & Run & ->).
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set (entry:=st) in Run end.
assert (Te:has_word entry (strlit "t") tab) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact T).
destruct (P entry z tab R (eq_trans (evaluate_code_invariant _ _ _ _ B) C) Te Run) as (v0 & z0 & Next & T0 & Fr & R0 & End).
exists v0,z0;split;[exact Next|];split;[exact T0|split;[lazymatch type of B with evaluate(_,?st)=_=>exact (eq_trans Fr (Pure st u _ C B)) end|auto]].
Qed.
Lemma count_site_guard g q:reaches_count_site q -> reaches_count_site
(Seq (If g (panLang.Return (panLang.Const(n2w 0))) panLang.Skip) q).
Proof.
intros P s t tab Site C T E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|xs|nm xs]|] eqn:G;try discriminate E;destruct (negb _) eqn:Take in E.
- rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;discriminate E.
- rewrite (evaluate_eqn panLang.Skip) in E;refine(P _ _ _ _ C T E);eapply reached_child;[exact Site|apply seq_right_run];rewrite evaluate_eqn;cbn [evaluate_body];rewrite G,Take;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma deletion_reaches_count_site :reaches_count_site (function_body guestFn_htab_del).
Proof.
apply count_site_dec;[discriminate|apply count_site_dec;[discriminate|]].
eapply count_site_bind;[discriminate| |exact leaf_preserves_frame|];[vm_compute;reflexivity|].
apply count_site_guard,count_site_dec;[discriminate|].
eapply count_site_bind;[discriminate| |exact comparison_preserves_frame|];[vm_compute;reflexivity|].
apply count_site_guard,count_site_dec;[discriminate|apply count_site_dec;[discriminate|]].
intros s t tab Site C T E;exists s,t;auto.
Qed.
End Trace.
End Qz6e4.

Module Qz6e5.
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
Import Qz14c Qz6e4 Qz6e3 Qz81.
Theorem reached_deletion_count_write {F} root (initial s t:state 64 F) tab current:
reached root initial (function_body guestFn_htab_del) s ->code s=guest_table -> has_word s (strlit "t") tab -> memaddrs s (tab+n2w 24)%w ->
gas_cell s tab 24=panSem.Word current -> 0<w2n current ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists (after last:state 64 F) next,reached root initial delete_links after /\gas_cell after tab 24=panSem.Word next /\ w2n next+1=w2n current /\
has_word after (strlit "t") tab /\ evaluate(delete_links,after)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ memory last=memory t.
Proof.
intros Site C T Dom Old Pos E;destruct (deletion_reaches_count_site root initial _ _ _ Site C T E) as (u & z & Cu & Tu & Fu & Hit & Fz).
assert (Mu:memory u=memory s) by exact (frame_memory_eq _ _ Fu).
assert (Du:memaddrs u=memaddrs s) by exact (f_equal (@memaddrs 64 F) Fu).
assert (Read:eval u (table_arg 24)=Some(ValWord current)).
{ apply (table_count_read u tab current Tu);[rewrite Du;exact Dom|unfold gas_cell;rewrite Mu;exact Old]. }
rewrite count_site_shape in Hit,Cu;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Cu Hit) as (next & z' & V & _ & Stage & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;injection V as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set (start:=st) in Rest end.
assert (Keys:has_word start (strlit "count") (current-n2w 1)%w /\ has_word start (strlit "t") tab).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
destruct (evaluate(count_shuffle,start)) as [[r|] x] eqn:Sh in Rest.
{ injection Rest as -> ->;exact (False_ind _ (falls_through_sound count_shuffle eq_refl _ _ _ Sh)). }
assert (Kx:has_word x (strlit "count") (current-n2w 1)%w /\ has_word x (strlit "t") tab).
{ split;unfold has_word;[rewrite (framed_sound (strlit "count") count_shuffle eq_refl _ _ _ Sh Logic.I);exact (proj1 Keys)|
rewrite (framed_sound (strlit "t") count_shuffle eq_refl _ _ _ Sh Logic.I);exact (proj2 Keys)]. }
destruct (return_after_store _ _ _ _ _ _ Rest) as (y & Put & Run).
destruct (stored_word x y _ (Var Local (strlit "count")) _ _ (increment_eval x _ _ (n2w 24) (proj2 Kx)) (proj1 Kx) Put) as (_ & Stored & _).
exists y,z',(current-n2w 1)%w;split.
{ eapply reached_child;[eapply reached_child;[exact Stage|apply seq_right_run;exact Sh]|apply seq_right_run;exact Put]. }
split;[exact Stored|split].
- rewrite word_sub_w2n by (apply WORD_LS;change (1<=w2n current);lia);change (w2n current-1+1=w2n current);lia.
- split;[unfold has_word;rewrite (proj1 (Qz51.store_keeps_bindings _ _ _ _ Put));exact (proj2 Kx)|split;[exact Run|exact (frame_memory_eq _ _ Fz)]].
Qed.
End Qz6e5.

Module Qz6e6.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qzf.
Open Scope N_scope.
Local Opaque evaluate.
Lemma terminating_repeat_changes_state {F} p (s u t:state 64 F) r:
clock u<clock s ->evaluate(p,s)=(r,t) ->evaluate(p,u)=(r,t) ->r<>Some TimeOut ->
set_clock(clock s)u<>s.
Proof.
intros Less First Next Done Same.
pose proof(evaluate_add_clock_eq p u r t (clock s-clock u)(conj Next Done)) as Extra.
replace(clock u+(clock s-clock u)) with (clock s) in Extra by lia.
rewrite Same,First in Extra;injection Extra as Eq.
pose proof(f_equal (@clock 64 F) Eq) as C;cbn [clock set_clock] in C;lia.
Qed.
Theorem terminating_while_changes_state {F} g b (s u t:state 64 F) body_result r:
enters_loop g s=true ->evaluate(b,dec_clock s)=(body_result,u) ->repeats_loop body_result=true ->
evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Guard Body Again Run Done;unfold enters_loop in Guard.
destruct(eval s g) as [[[w]|fs|nm fs]|] eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as [Take Tick];apply Bool.negb_true_iff in Tick.
pose proof(evaluate_clock _ _ _ _ Body) as Smaller;cbn [clock dec_clock set_clock] in Smaller.
apply(terminating_repeat_changes_state (While g b) s u t r);[apply N.eqb_neq in Tick;lia|exact Run| |exact Done].
rewrite(evaluate_eqn(While g b)) in Run;cbn [evaluate_body] in Run;rewrite G,Take,Tick,fix_clock_evaluate,Body in Run.
destruct body_result as [result|];[destruct result|];try discriminate Again;exact Run.
Qed.
End Qz6e6.

Module Qz6e7.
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


Definition count_at {F}(s:state 64 F) tab:=w2n(theWord(gas_cell s tab 24)).
End Qz6e7.

Module Qz6e8.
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
Import Qz11c Qz520 Qz51e Qz6e7 Qz1c5 Qz39a.
Lemma return_scalar_rhs {F}(s t:state 64 F) a e r:evaluate(panLang.Store a e,s)=(None,t) ->
eval s a=Some(ValWord r) ->exists v,eval s e=Some v.
Proof.
intros E A;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E;
destruct(eval s e) as[v|];[exists v;reflexivity|discriminate E].
Qed.
End Qz6e8.

Module Qz6e9.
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
Import byte.
Fixpoint misses_store_words (slot addr:word 64)(xs:list(word_lab 64)):bool:=
match xs with []=>true|_::tl=>bool_decide(slot<>addr) && misses_store_words slot (addr+bytes_in_word)%w tl end.


Definition store_misses {F} (s:state 64 F) slot a e:=forall addr v,
eval s a=Some(ValWord addr) ->eval s e=Some v ->misses_store_words slot addr (flatten v)=true.
End Qz6e9.

Module Qz6ea.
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
Import Qz6e9.
Fixpoint store_block (p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>store_block a && store_block b
|Dec _ _ _ b=>store_block b
|panLang.Store _ _|panLang.Skip|Assign Local _ _|panLang.Return _=>true
|_=>false end.
End Qz6ea.

Module Qz6eb.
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
Import Qz6e9.
Import Qz6ea Qz6e7.
Import byte.
Fixpoint bounded_store_words (slot addr:word 64)(limit:N)(xs:list(word_lab 64)):bool:=
match xs with []=>true|v::tl=>(negb(bool_decide(slot=addr)) || (w2n(theWord v)<=?limit)) &&
bounded_store_words slot(addr+bytes_in_word)%w limit tl end.
End Qz6eb.

Module Qz6ec.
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
Import Qz6e7 Qz516 Qz6eb Qz11c.










Definition grandparent_choice:=match repair_writes with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
End Qz6ec.

Module Qz6ed.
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
Import Qz11c Qz520 Qz51e Qz6e7 Qz1c5 Qz39a.
Import Qz6e8 Qz6ec Qz415 Qz389.
Definition repair_memory:=word 64 ->word_lab 64.
Definition put_link (mem:repair_memory) addr (val:word 64):repair_memory:=combin.UPDATE addr (Word val) mem.
Lemma put_link_effect {F}(s t:state 64 F) a e addr val:
eval s a=Some(ValWord addr) ->eval s e=Some(ValWord val) ->evaluate(panLang.Store a e,s)=(None,t) ->
memory t=put_link(memory s)addr val.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,V in E;
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct(classical_dec _) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition relink_address (m:repair_memory)(tab nodes parent grand:word 64):=
if bool_decide(grand=n2w 0) then (tab+n2w 56)%w else
let left:=node_field_word nodes grand(n2w 8) in
if bool_decide(theWord(m left)=parent) then left else node_field_word nodes grand(n2w 16).
Lemma relink_effect {F}(s t:state 64 F) tab nodes parent grand sib:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "p")parent ->
has_word s(strlit "g")grand ->has_word s(strlit "s")sib ->
evaluate(grandparent_choice,s)=(None,t) ->memory t=put_link(memory s)(relink_address(memory s)tab nodes parent grand)sib.
Proof.
intros T N P G S Run;let c:=eval hnf in grandparent_choice in change(evaluate(c,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite G in Run;cbn [ValWord asm.word_cmp] in Run.
unfold relink_address;destruct(bool_decide(grand=n2w 0)) eqn:E.
- exact(put_link_effect s t _ _ _ _ (increment_eval _ _ _ (n2w 56) T) (S:eval s(Var Local(strlit "s"))=_) Run).
- lazymatch type of Run with context[If ?guard ?yes ?no]=>change(evaluate(If guard yes no,s)=(None,t)) in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s guard) as[[[w]| |]|] eqn:Read;try discriminate Run end.
lazymatch type of Read with eval _ (Cmp _ ?lhs _)=_=>change((match eval s lhs,FLOOKUP(locals s)(strlit "p") with Some(Val(Word x)),Some(Val(Word y))=>Some(ValWord(if bool_decide(x=y) then n2w 1 else n2w 0))|_,_=>None end)=Some(ValWord w)) in Read;destruct(eval s lhs) as[[[v]| |]|] eqn:Left;try discriminate Read end.
rewrite P in Read;cbn [ValWord asm.word_cmp] in Read.
pose proof(loaded_link s (strlit "g") nodes grand 8 (theWord(memory s(node_field_word nodes grand(n2w 8)))) _ N G
ltac:(unfold node_link;destruct(memory s _);reflexivity) Left) as Eq;injection Eq as ->.
destruct(bool_decide(theWord(memory s(node_field_word nodes grand(n2w 8)))=parent));injection Read as <-;
[exact(put_link_effect s t _ _ _ _ (node_field_eval s _ nodes grand (n2w 8) N G) (S:eval s(Var Local(strlit "s"))=_) Run)|
exact(put_link_effect s t _ _ _ _ (node_field_eval s _ nodes grand (n2w 16) N G) (S:eval s(Var Local(strlit "s"))=_) Run)].
Qed.
End Qz6ed.

Module Qz6ee.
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
Import Qz11c Qz520 Qz51e Qz6e7 Qz1c5 Qz39a.
Import Qz6ed Qz6e8 Qz6ec.
Lemma copied_table_word {F}(s t:state 64 F) a addr tab off:
has_word s(strlit "t")tab ->eval s a=Some(ValWord addr) ->
evaluate(panLang.Store a(table_arg off),s)=(None,t) ->
memory t=put_link(memory s) addr(theWord(memory s(tab+n2w off)%w)).
Proof.
intros T A E;destruct(return_scalar_rhs _ _ _ _ _ E A) as(v & Read);destruct(scalar_load_word _ _ _ Read) as(w & ->).
assert(C:memory s(tab+n2w off)%w=Word(theWord(memory s(tab+n2w off)%w))) by(destruct(memory s _);reflexivity).
pose proof(finish_field_word s _ tab off _ w T C Read) as ->.
exact(put_link_effect s t _ _ _ _ A Read E).
Qed.
Definition relink_memory (m:repair_memory) tab nodes parent grand sibling:=
let m1:=put_link m(node_field_word nodes sibling(n2w 0))grand in
let m2:=put_link m1(relink_address m1 tab nodes parent grand)sibling in
let head:=(tab+n2w 72)%w in let m3:=put_link m2(node_field_word nodes parent(n2w 0))(theWord(m2 head)) in
put_link m3 head parent.
Theorem repair_writes_exact {F}(s t:state 64 F) tab nodes parent grand sibling:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "p")parent ->has_word s(strlit "g")grand ->
has_word s(strlit "s")sibling ->evaluate(repair_writes,s)=(None,t) ->memory t=relink_memory(memory s)tab nodes parent grand sibling.
Proof.
intros T N P G S Run;destruct(sequence_normal _ _ _ _ Run) as(u & First & Body).
destruct(sequence_normal _ _ _ _ Body) as(v & Second & Next).
destruct(sequence_normal _ _ _ _ Next) as(z & Third & Last).
pose proof(put_link_effect _ _ _ _ _ _ (node_field_eval s _ nodes sibling(n2w 0) N S)(G:eval s(Var Local(strlit "g"))=_)First) as M1.
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu.
assert(Lv:forall key,FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key;lazymatch type of Second with evaluate(?cmd,_)=_=>rewrite(framed_sound key cmd eq_refl _ _ _ Second I),Lu;reflexivity end. }
assert(U:forall key w,has_word s key w ->has_word u key w) by(unfold has_word;intros;rewrite Lu;assumption).
pose proof(relink_effect u v tab nodes parent grand sibling (U _ _ T)(U _ _ N)(U _ _ P)(U _ _ G)(U _ _ S) Second) as M2.
assert(V:forall key w,has_word s key w ->has_word v key w) by(unfold has_word;intros;rewrite Lv;assumption).
pose proof(copied_table_word _ _ _ _ tab 72 (V _ _ T) (node_field_eval v _ nodes parent(n2w 0)(V _ _ N)(V _ _ P)) Third) as M3.
pose proof(proj1(store_keeps_bindings _ _ _ _ Third)) as Lz.
assert(Z:forall key w,has_word s key w ->has_word z key w) by(unfold has_word;intros;rewrite Lz,Lv;assumption).
pose proof(put_link_effect _ _ _ _ _ _ (increment_eval z _ tab(n2w 72)(Z _ _ T))(Z _ _ P:eval z(Var Local(strlit "p"))=_) Last) as M4.
rewrite M4,M3,M2,M1;reflexivity.
Qed.
End Qz6ee.

Module Qz6ef.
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
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Definition free_leaf_memory(m:repair_memory)tab nodes leaf:=
let head:=(tab+n2w 72)%w in put_link(put_link m (node_field_word nodes leaf(n2w 0))(theWord(m head)))head leaf.
Lemma free_leaf_exact {F}(s t:state 64 F)tab nodes leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
evaluate(release_leaf,s)=(Some(panSem.Return ret),t) ->memory t=free_leaf_memory(memory s)tab nodes leaf.
Proof.
intros T N L Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & First & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(z & Second & End).
pose proof(copied_table_word s u _ _ tab 72 T (node_field_eval s _ nodes leaf(n2w 0) N L) First) as M1.
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu;exact T).
assert(Le:eval u(Var Local(strlit "leaf"))=Some(ValWord leaf)) by(cbn [eval];rewrite Lu;exact L).
pose proof(put_link_effect u z _ _ _ _ (increment_eval u _ tab(n2w 72)Tu) Le Second) as M2.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
change(memory z=free_leaf_memory(memory s)tab nodes leaf);rewrite M2,M1;reflexivity.
Qed.
Theorem nonroot_relink_exact {F} (s t:state 64 F) tab nodes leaf p g left right :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
evaluate(nonroot_repair,s)=(None,t) -> memory t=relink_memory(memory s)tab nodes p g (if bool_decide(left=leaf) then right else left).
Proof.
intros T B L Mp Mg Ml Mr E.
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
rewrite <-Mz;apply(repair_writes_exact new z tab nodes p g right);try (apply bind_other;[discriminate|assumption]);[apply bind_same|exact R].
- rewrite <-Mz;exact(repair_writes_exact pre z tab nodes p g left T0 B0 P0 G0 S0 R).
Qed.

Definition after_nonroot_repair(m:repair_memory)tab nodes leaf:=
let index:=fun i off=>theWord(m(node_field_word nodes i(n2w off))) in
let parent:=index leaf 0 in let grand:=index parent 0 in let left:=index parent 8 in
let sibling:=if bool_decide(left=leaf) then index parent 16 else left in
free_leaf_memory(relink_memory m tab nodes parent grand sibling)tab nodes leaf.
Theorem nonroot_memory_exact {F}(s t:state 64 F) tab nodes leaf val:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord(n2w 0)) ->evaluate(delete_links,s)=(Some(panSem.Return val),t) ->
memory t=after_nonroot_repair(memory s)tab nodes leaf.
Proof.
intros T B L Guard E;set(test:=n2w 0:word 64) in Guard;assert(No:negb(bool_decide(test=n2w 0))=false) by reflexivity.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite Guard in E;cbn [ValWord] in E;rewrite No in E.
destruct (evaluate(nonroot_repair,s)) as [[r|] u] eqn:Rep in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound nonroot_repair eq_refl _ _ _ Rep)). }
pose proof(nonroot_relink_exact _ _ tab nodes leaf _ _ _ _ T B L (node_word_link s nodes leaf 0)(node_word_link s nodes _ 0)(node_word_link s nodes _ 8)(node_word_link s nodes _ 16) Rep) as Mid.
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (framed_sound (strlit "t") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact T).
assert (Lu:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite (framed_sound (strlit "leaf") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact L).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite (framed_sound (strlit "nodes") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact B).
rewrite(free_leaf_exact u t tab nodes leaf val Tu Bu Lu E),Mid;reflexivity.
Qed.
End Qz6ef.

Module Qz6f0.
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
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Lemma put_away(m:repair_memory) slot addr val:slot<>addr ->put_link m addr val slot=m slot.
Proof. intro D;unfold put_link;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
Lemma put_at(m:repair_memory) addr val:put_link m addr val addr=Word val.
Proof. unfold put_link;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
End Qz6f0.

Module Qz6f1.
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
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Definition repair_parent(m:repair_memory) nodes leaf:=theWord(m(node_field_word nodes leaf(n2w 0))).
Definition repair_sibling(m:repair_memory)nodes leaf parent:=
let left:=theWord(m(node_field_word nodes parent(n2w 8))) in
if bool_decide(left=leaf) then theWord(m(node_field_word nodes parent(n2w 16))) else left.
End Qz6f1.

Module Qz6f2.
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
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1.
Section RepairValues.
Variable P:word 64 ->Prop.












End RepairValues.
End Qz6f2.

Module Qz6f3.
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
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f2.








Section Parents.
Variable P:word 64 ->Prop.






End Parents.
End Qz6f3.

Module Qz6f4.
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
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Definition shuffled_memory (m:repair_memory) nodes order pos last moved:=
if bool_decide(pos=last) then m else put_link(put_link m(order_slot order pos)moved)(node_field_word nodes moved(n2w 16))pos.
Theorem shuffle_memory_exact {F} (s t:state 64 F) tab nodes order pos last moved:
has_word s(strlit "t")tab -> has_word s(strlit "nodes")nodes -> has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->leaf_table_slot s tab 48 order ->
memory s(order_slot order last)=panSem.Word moved ->
evaluate(count_shuffle,s)=(None,t) ->
memory t=shuffled_memory(memory s)nodes order pos last moved.
Proof.
intros T B P C [D Ord] Old Run.
destruct(decide(pos=last)) as [->|Ne].
{ rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-;unfold shuffled_memory;destruct(bool_decide(last=last)) eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true) by(apply bool_decide_spec;reflexivity);congruence]. }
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
unfold shuffled_memory;destruct(bool_decide(pos=last)) eqn:Q;[apply bool_decide_spec in Q;contradiction|].
change(memory out=put_link(put_link(memory s)(order_slot order pos)moved)(node_field_word nodes moved(n2w 16))pos).
apply functional_extensionality;intro x;destruct(decide(x=node_field_word nodes moved(n2w 16))) as[->|A];[rewrite put_at;exact Second|rewrite put_away,Frame by exact A].
destruct(decide(x=order_slot order pos)) as[->|B'];[rewrite put_at;exact Written|rewrite put_away,Rest by exact B';reflexivity].
Qed.
End Qz6f4.

Module Qz6f5.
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
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz6f4.
Definition load_table(m:repair_memory)tab off:=theWord(m(tab+n2w off)%w).
Definition shuffled_from_input(m:repair_memory)tab nodes pos last:=
let order:=load_table m tab 48 in shuffled_memory m nodes order pos last(theWord(m(order_slot order last))).
Lemma known_header_domain {F}(s:state 64 F) tab off v:has_word s(strlit "t")tab ->
eval s(table_arg off)=Some v ->memaddrs s(tab+n2w off)%w.
Proof. intros T R;unfold table_arg in R;cbn [eval] in R;rewrite(increment_eval s _ tab (n2w off) T) in R.
cbn [ValWord mem_load mem_load_f is_wf_shape] in R;destruct(classical_dec _) in R;[assumption|discriminate].
Qed.
Lemma loaded_word (m:repair_memory) addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Theorem shuffled_from_input_exact {F}(s t:state 64 F)tab nodes pos last:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->evaluate(count_shuffle,s)=(None,t) ->
memory t=shuffled_from_input(memory s)tab nodes pos last.
Proof.
intros T B P C Run;unfold shuffled_from_input.
destruct(bool_decide(pos=last)) eqn:Same.
- apply bool_decide_spec in Same;subst pos;rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-.
unfold shuffled_memory;destruct(bool_decide(last=last)) eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true) by(apply bool_decide_spec;reflexivity);congruence].
- assert(D:memaddrs s(tab+n2w 48)%w).
{ pose proof Run as Arm;rewrite shuffle_shape,evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite P,C in Arm;cbn [ValWord word_cmp] in Arm;rewrite Same in Arm.
change(evaluate(shuffle_arm,s)=(None,t)) in Arm;destruct(normal_decl _ _ _ _ _ _ Arm) as(v & u & Read & _).
exact(known_header_domain s tab 48 v T Read). }
apply(shuffle_memory_exact s t tab);try assumption;[split;[exact D|apply loaded_word]|apply loaded_word].
Qed.
End Qz6f5.

Module Qz6f6.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2e2 Qzd4 Qzf2 Qz2ea.
Import Qz3b9 Qz6ed Qz6f5.
Definition active_pointer {F}(s:state 64 F) key:option(word 64):=
match FLOOKUP(globals s)key with Some(Val(Word w))=>Some w|_=>None end.
Fixpoint read_frames (depth:nat)(m:repair_memory)(ev rec:word 64):option(list(word 64*word 64)):=
match depth with O=>None |S rest=>
if bool_decide(load_table m rec 16=n2w 0) then Some[(ev,rec)] else
option_map(cons(ev,rec))(read_frames rest m (theWord(m rec))(load_table m rec 8)) end.
Lemma read_frames_sound {F} depth(s:state 64 F) ev rec fs:
read_frames depth(memory s)ev rec=Some fs ->spill_chain s ev rec fs.
Proof.
revert ev rec fs;induction depth as[|depth IH];intros ev rec fs Run;cbn [read_frames] in Run;[discriminate Run|].
destruct(bool_decide(load_table(memory s)rec 16=n2w 0)) eqn:Root.
- injection Run as <-;constructor;apply bool_decide_spec in Root;unfold gas_cell;rewrite(loaded_word(memory s)(rec+n2w 16)%w);f_equal;exact Root.
- destruct(read_frames depth(memory s)(theWord(memory s rec))(load_table(memory s)rec 8)) as[tail|] eqn:Next;[|discriminate Run].
injection Run as <-;eapply(spill_child _ ev rec _ _ (load_table(memory s)rec 16)(load_table(memory s)rec 40)).
+ intro E;assert(Same:bool_decide(load_table(memory s)rec 16=n2w 0)=true) by(apply bool_decide_spec;exact E);congruence.
+ repeat split;apply loaded_word.
+ exact(IH _ _ _ Next).
Qed.
Lemma read_frames_complete {F}(s:state 64 F) ev rec fs:
spill_chain s ev rec fs ->forall depth,(length fs<=depth)%nat ->read_frames depth(memory s)ev rec=Some fs.
Proof.
intro Chain;induction Chain as[ev rec K|ev rec parent prev kind msg tail NZ Link Sub IH];intros depth Enough;
destruct depth as[|depth];cbn [List.length] in Enough;try lia;cbn [read_frames].
- unfold load_table,gas_cell in *;rewrite K;reflexivity.
- destruct Link as(P & R & K & M);unfold load_table,gas_cell in *;rewrite P,R,K;cbn [theWord].
destruct(bool_decide(kind=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|].
rewrite(IH depth ltac:(lia));reflexivity.
Qed.
Definition metered_weight(m:repair_memory)(f:word 64*word 64):=
w2n(load_table m(fst f)64)+w2n(load_table m(fst f)192)+1+
(if ((w2n(load_table m(snd f)32)=?0) &&negb(w2n(load_table m(fst f)104)=?0)) then 1 else 0).
Definition meter_value(m:repair_memory)fs:=List.fold_right(fun f n=>metered_weight m f+n) 0 fs.
Lemma measured_cell {F}(s:state 64 F)p off:w2n(load_table(memory s)p off)=cell_nat s p off.
Proof. unfold load_table,cell_nat,gas_cell;destruct(memory s _);reflexivity. Qed.
Lemma metered_value_eq {F}(s:state 64 F) fs:meter_value(memory s)fs=chain_weight s fs.
Proof. induction fs as[|f fs IH];[reflexivity|].
change(metered_weight(memory s) f+meter_value(memory s)fs=frame_weight s f+chain_weight s fs).
unfold metered_weight,frame_weight,runnable_bit;rewrite !measured_cell,IH;reflexivity. Qed.
Definition reflected_potential {F} depth(s:state 64 F):=
match active_pointer s(strlit "ev"),active_pointer s(strlit "cur_cont") with
|Some ev,Some rec=>option_map(meter_value(memory s))(read_frames depth(memory s)ev rec)|_,_=>None end.
Theorem reflected_potential_exact {F}(s:state 64 F)n:
gas_potential s n <->exists depth,reflected_potential depth s=Some n.
Proof.
split.
- intros(ev & rec & fs & E & R & Chain & ->);exists(length fs);unfold reflected_potential,active_pointer;rewrite E,R;cbn [ValWord].
rewrite(read_frames_complete _ _ _ _ Chain _ (Nat.le_refl _));cbn [option_map];rewrite metered_value_eq;reflexivity.
- intros(d & Run);unfold reflected_potential,active_pointer in Run.
destruct(FLOOKUP(globals s)(strlit "ev")) as[[[ev]| | ]|] eqn:E;try discriminate Run;
destruct(FLOOKUP(globals s)(strlit "cur_cont")) as[[[rec]| | ]|] eqn:R;try discriminate Run;
destruct(read_frames d(memory s)ev rec) as[fs|] eqn:Trace;try discriminate Run.
injection Run as <-;exists ev,rec,fs;split;[exact E|split;[exact R|split;[exact(read_frames_sound _ _ _ _ _ Trace)|apply metered_value_eq]]].
Qed.
End Qz6f6.

Module Qz6f7.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import Qz31e Qz32d.

Lemma checked_call_isolated p f args:
complete_pairs p=true ->calls_here p f args ->only_lexical_release f args=true.
Proof.
destruct p;cbn [calls_here];try contradiction;intros Checked [<- <-].
- destruct o as [[dest handler]|];[destruct handler as [[name [key tail]]|]|];
cbn [complete_pairs] in Checked;try exact Checked.
apply Bool.andb_true_iff in Checked;tauto.
- cbn [complete_pairs] in Checked;apply Bool.andb_true_iff in Checked;tauto.
Qed.

Lemma solitary_scratch_mark args:
only_lexical_release (strlit "scratch_release") args=true ->
args=[Var Local(strlit "mark")].
Proof.
change((match args with [Var Local key]=>bool_decide(key=strlit "mark")|_=>false end)=true -> args=[Var Local(strlit "mark")]).
destruct args as [|e [|a tail]];try discriminate.
- destruct e;try discriminate;destruct v;try discriminate.
intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct e;try discriminate;destruct v;discriminate.
Qed.

Lemma solitary_frame_impossible args:
only_lexical_release (strlit "frame_mem_release") args=false.
Proof. reflexivity. Qed.
End Qz6f7.

Module Qz6f8.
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
Local Opaque guestAst guest_table evaluate.
Import Qz6cf Qz323 Qz314 Qz316 Qz313 Qz2f3.
Import Qz318 Qz6df Qze1.
Import alignment.
Import Qz6e0 Qz322 Qz6f6.
Import extra.
Import Qz5d5 Qz5f7 Qz6f7 Qz330.
Definition pair_words_check {F} tag (s:state 64 F) :=
match read_size_word s (scratch_operand tag),read_size_word s (frame_operand tag) with
|Some scratch,Some frame=> (w2n scratch<=?scratchEnd) && (w2n scratch mod 8=?0) && frame_order_check scratch frame
|_,_=>true
end.
Lemma pair_words_check_sound {F} tag (s:state 64 F) scratch frame:
eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
pair_words_check tag s=true ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame.
Proof.
intros S Fm;unfold pair_words_check;rewrite(read_size_at _ _ _ S),(read_size_at _ _ _ Fm).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,aligned_iff,frame_order_exact.
change(2^3) with 8;tauto.
Qed.
Definition checked_saved_pairs {F} (start:state 64 F):=
forall tag s,reached Qz1e.entry_call start(scratch_restore tag)s ->
unpaired_releases_from Qz1e.entry_call start (clock s+1) ->
saved_pair_words Qz1e.entry_call start (clock s+1) ->
pair_words_check tag s=true.

Lemma narrow_pair_history {F} root (start:state 64 F) lo hi:
lo<=hi ->unpaired_releases_from root start lo ->saved_pair_words root start lo ->
unpaired_releases_from root start hi /\ saved_pair_words root start hi.
Proof.
intros Bound Standalone Saved;split.
- intros p s f args b ls sh Check Site Here Enter Time;apply(Standalone p s f args b ls sh Check Site Here Enter);lia.
- intros tag s scratch frame Site Time;apply(Saved tag s scratch frame Site);lia.
Qed.

Lemma checked_pair_step {F} (start:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->checked_saved_pairs start ->
unpaired_releases_from Qz1e.entry_call start (lower+1) ->
saved_pair_words Qz1e.entry_call start (lower+1) ->
unpaired_releases_from Qz1e.entry_call start lower /\saved_pair_words Qz1e.entry_call start lower.
Proof.
intros M B Checked Prior Pairs;split.
- intros p s f args b ls sh Check Site Here Enter Low Range hp fp sp w P W;split.
+ intros ->;refine(source_release_marks start M B p s args b ls sh w Site _ (N.le_0_l _) Enter W);destruct p;exact Here.
+ pose proof(checked_call_isolated _ _ _ Check Here) as Form.
split.
* intros ->;rewrite solitary_frame_impossible in Form;discriminate.
* intros ->;apply solitary_scratch_mark in Form;subst args.
apply(lexical_release_order Qz1e.entry_call start s p b ls sh w hp fp sp (proj1 M) eq_refl Site Here Enter W P).
intros st shape tail At Strict.
apply(consumer_arenas start st (DecCall mark_key shape(strlit "scratch_mark")[]tail) (lower+1) M B Prior Pairs);[reflexivity|exact At|lia].
- intros tag s scratch frame At Low S Fm.
destruct(narrow_pair_history Qz1e.entry_call start (lower+1) (clock s+1) ltac:(lia) Prior Pairs) as [P R].
exact(pair_words_check_sound tag s scratch frame S Fm (Checked tag s At P R)).
Qed.
Theorem checked_pair_order {F} (start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_saved_pairs start ->
unpaired_releases_from Qz1e.entry_call start 0 /\saved_pair_words Qz1e.entry_call start 0.
Proof.
intros M B Sites.
assert(R:forall fuel lower,clock start<lower+fuel ->
unpaired_releases_from Qz1e.entry_call start lower /\ saved_pair_words Qz1e.entry_call start lower).
{ induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- split.
+ intros p s f args b ls sh _ At _ _ Low;pose proof(path_clock_bound _ _ _ _ At);lia.
+ intros tag s scratch frame At Low;pose proof(path_clock_bound _ _ _ _ At);lia.
- destruct(IH (fuel-1) ltac:(lia) (lower+1) ltac:(lia)) as [Prior Pairs].
exact(checked_pair_step start lower M B Sites Prior Pairs). }
apply(R (clock start+1) 0);lia.
Qed.
End Qz6f8.

Module Qz6f9.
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
Local Opaque guestAst guest_table evaluate.
Import Qz3e6 Qz3e7 Qz3e5 Qze1.
Import Qz460 Qz325 Qz323 Qz316 Qz314 Qz324 Qz40 Qzd4.
Import alignment.
Import Parameters.
Import Qz461.
Import Qz5f7 Qz5d5 Qz6f8 Qz330 Qz6df Qz6e0.

Lemma reflected_pair_order_complete {F} tag (s:state 64 F):
(forall scratch frame,eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->pair_words_check tag s=true.
Proof.
intros Order;unfold pair_words_check,read_size_word.
destruct(eval s(scratch_operand tag)) as [[[scratch]| | ]|] eqn:S;try reflexivity.
destruct(eval s(frame_operand tag)) as [[[frame]| | ]|] eqn:Fm;try reflexivity.
destruct(Order scratch frame eq_refl eq_refl) as (End & Align & P).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,frame_order_exact.
apply aligned_iff in Align;change(2^3) with 8 in Align;tauto.
Qed.
Lemma paired_launch_words {F} (start limit:state 64 F) scratch frame:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start (clock limit+1) ->
saved_pair_words Qz1e.entry_call start (clock limit+1) ->
launched_pair start limit scratch frame ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame.
Proof.
intros M Base Prior Pairs Launch.
destruct(launch_capture _ _ _ _ (proj1 M) Launch) as (old & (tail & At) & Old & Sp & Fp).
destruct(consumer_arenas start old (DecCall sk One(strlit "scratch_mark")[]tail)(clock limit+1) M Base Prior Pairs eq_refl At ltac:(lia))
as (hp & fp & sp & (_ & FG & SG) & _ & _ & Low & Ord & End & _ & Al & Align).
rewrite Sp in SG;injection SG as <-;rewrite Fp in FG;injection FG as <-.
exact(conj End(conj Align(conj Low(conj Ord Al)))).
Qed.
End Qz6f9.

Module Qz6fa.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz81 Qze1 Qz1e Qz32b Qz316 Qz330 Qz331 Qz5fe Qz6ce Qz323 Qzd4 Qz5fd.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Example system_mark_definition:
system_mark_dec=Dec(strlit "system_mark")One output_scratch system_guard_seq.
Proof. vm_compute;reflexivity. Qed.
Example system_len_definition:
system_len_dec=Dec(strlit "system_ret_n")One (panLang.Load One(retention_output 48)) system_copy_then_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_guard_definition:
exists g,system_mark_guard=If g system_len_dec panLang.Skip.
Proof. eexists;vm_compute;reflexivity. Qed.
Example system_guard_sequence:
exists q,system_guard_seq=Seq system_mark_guard (panLang.Return q).
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma declaration_child_value {F} key sh e p (s t:state 64 F):
child_run(Dec key sh e p)s p t ->
exists value,eval s e=Some value /\t=set_var key value s.
Proof. intro Edge;inversion Edge;subst;eauto. Qed.
Lemma branch_child_same_state {F} g l r p (s t:state 64 F):
child_run(If g l r)s p t ->t=s.
Proof. intro Edge;inversion Edge;reflexivity. Qed.
Local Opaque system_mark_dec system_guard_seq system_mark_guard system_len_dec system_copy_then_pair.
End Qz6fa.

Module Qz6fb.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz81 Qze1 Qz1e Qz32b Qz316 Qz330 Qz331 Qz5fe Qz6ce Qz323 Qzd4 Qz5fd.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6fa Qz5ff Qz5c0 Qz382 Qz42 Qz173.
Local Opaque system_mark_dec system_incorporate_then_mark system_out_tail system_out_bind message_wrapper.

Lemma binding_child_cases {F} key shape f args tail (s t:state 64 F) p:
child_run(DecCall key shape f args tail)s p t ->
(exists ls rt,Qz81.entry_call s f args p ls rt /\t=set_locals ls(dec_clock s)) \/
(exists body ls rt value returned,Qz81.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),returned) /\
p=tail /\ t=set_var key value(set_locals(locals s)returned)).
Proof.
intro Step;inversion Step;subst;[left;do 2 eexists;split;[eassumption|reflexivity]|right;do 5 eexists;repeat split;try eassumption;reflexivity].
Qed.
Example system_tail_distinct_from_wrapper:system_out_tail<>message_wrapper.
Proof. vm_compute;discriminate. Qed.
End Qz6fb.

Module Qz6fc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz62e Qz6fa Qz6fb Qz5ff Qz5fe Qz323 Qz42.

Example retention_keeps_scratch_mark:framed(strlit "system_mark")system_return_copy=true.
Proof. vm_compute;reflexivity. Qed.
End Qz6fc.

Module Qz6fd.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz81 Qze1 Qz1e Qz32b Qz316 Qz330 Qz331 Qz5fe Qz6ce Qz323 Qzd4 Qz5fd.
Import Qz6fa Qz5ff Qz5c0 Qz382 Qz42 Qz173.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Import Qz62e Qz5ff Qz5fe Qz323 Qz42.
Import Qz6fa Qz6fc Qz6fb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem timed_mark_snapshot {F} (start before:state 64 F) out scratch:
code start=guest_table ->reached Qz1e.entry_call start system_copy_then_pair before ->
has_word before(strlit "out")out ->has_word before(strlit "system_mark")scratch ->
exists captured,reached Qz1e.entry_call start system_mark_dec captured /\
clock before=clock captured /\ memory before=memory captured /\has_word captured(strlit "out")out /\gas_cell captured out 80=panSem.Word scratch.
Proof.
intros Code At O S;destruct system_mark_ancestry as(Len & Guard & SeqC & Declaration).
destruct(recover_sole_parent _ _ _ _ _ Len Code At eq_refl) as (a & PA & XA).
destruct(recover_sole_parent _ _ _ _ _ Guard Code PA eq_refl) as (b & PB & XB).
destruct(recover_sole_parent _ _ _ _ _ SeqC Code PB eq_refl) as (c & PC & XC).
destruct(recover_sole_parent _ _ _ _ _ Declaration Code PC eq_refl) as (d & PD & XD).
rewrite system_len_definition in XA.
rewrite system_mark_definition in XD.
destruct system_guard_definition as(g & B);rewrite B in XB.
destruct system_guard_sequence as(q & D);rewrite D in XC.

destruct(declaration_child_value _ _ _ _ _ _ XA) as (len & _ & ->).
pose proof(branch_child_same_state _ _ _ _ _ _ XB) as Same;subst a.
destruct(seq_child_cases _ _ _ _ _ XC) as [[_ ->]|[Impossible _]].
2:{ rewrite B in Impossible;discriminate. }
destruct(declaration_child_value _ _ _ _ _ _ XD) as (mark & Read & ->).
unfold has_word in O,S;cbn [set_var set_locals locals] in O,S;rewrite !FLOOKUP_UPDATE in O,S;injection S as Mark;subst mark.
destruct(frame_operand_cell _ _ _ _ Read) as (ptr & Ptr & Field).
change(FLOOKUP(locals d)(strlit "out")=Some(ValWord out)) in O.
unfold has_word in Ptr;rewrite O in Ptr;injection Ptr as Eq;subst ptr.
exists d;split;[exact PD|split;[reflexivity|split;[reflexivity|split;[exact O|exact Field]]]].
Qed.

Theorem system_incorporation_parent {F} (start mark:state 64 F) out:
code start=guest_table ->reached Qz1e.entry_call start system_mark_dec mark ->
has_word mark(strlit "out")out ->
exists entry returned before,
reached Qz1e.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached Qz1e.entry_call start system_incorporate_then_mark before /\
has_word before(strlit "out")out /\ clock before=clock returned /\
evaluate(system_incorporate_call,before)=(None,mark) /\memory before=memory returned /\globals before=globals returned.
Proof.
intros C At Out;destruct system_output_ancestry as (Inc & SeqC & Bind).
destruct(recover_sole_parent _ _ _ _ _ Inc C At eq_refl) as (before & P0 & X0).
destruct(recover_sole_parent _ _ _ _ _ SeqC C P0 eq_refl) as (cont & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ Bind C P1 eq_refl) as (call & P2 & X2).
rewrite system_incorporate_shape in X0;destruct(seq_child_cases _ _ _ _ _ X0) as [[Bad _]|[_ Incorporated]].
{ unfold system_incorporate_call in Bad;rewrite system_mark_definition in Bad;discriminate Bad. }
assert(IncAt:reached Qz1e.entry_call start system_incorporate_call before).
{ rewrite system_incorporate_shape in P0;eapply reached_child;[exact P0|apply seq_left_run]. }
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1) as [[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct system_binding_shape as(args & Shape);rewrite Shape in X2.
pose proof(path_code _ _ C _ _ P2) as CallCode.
destruct(binding_child_cases _ _ _ _ _ _ _ _ X2) as [(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
{ destruct Entry as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl L) as Eq.
exact(False_rect _ (system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl Look) as ->.
unfold has_word in Out;rewrite(framed_sound (strlit "out") system_incorporate_call eq_refl _ _ _ Incorporated Logic.I) in Out.
cbn [set_var set_locals locals] in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as Eq;subst value.
exists(set_locals ls(dec_clock call)),returned,(set_var(strlit "out")(ValWord out)(set_locals(locals call)returned)).
repeat split;try assumption;try reflexivity.
rewrite Shape in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
Qed.
Theorem system_restore_packet_path {F} (start s:state 64 F) scratch frame:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(scratch_restore system_pair)s ->
unpaired_releases_from Qz1e.entry_call start (clock s+1) ->
saved_pair_words Qz1e.entry_call start (clock s+1) ->
eval s(scratch_operand system_pair)=Some(ValWord scratch) ->
eval s(frame_operand system_pair)=Some(ValWord frame) ->

exists out entry returned incorporated finish,
reached Qz1e.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached Qz1e.entry_call start system_incorporate_then_mark incorporated /\
has_word incorporated(strlit "out")out /\clock s<=clock finish /\clock incorporated=clock returned /\
evaluate(system_incorporate_call,incorporated)=(None,finish) /\
memory incorporated=memory returned /\globals incorporated=globals returned /\
gas_cell finish out 80=panSem.Word scratch /\gas_cell finish out 88=panSem.Word frame.
Proof.
intros M B At Prior Saved S Fm.
destruct(retained_system_mark_cells start s M B At Prior Saved)
as (before & out & entry & returned & Entry & Run & Time & Parent & CopySite & Copy & Out & OutS & Keep).
destruct(pair_at_input system_pair s scratch frame S Fm) as (Mark & p & P & Cell).
unfold has_word in P,OutS;rewrite OutS in P;injection P as Eq;subst p.
assert(SavedMark:has_word before(strlit "system_mark")scratch).
{ unfold has_word in Mark|-*;rewrite <-(framed_sound _ _ retention_keeps_scratch_mark _ _ _ Copy Logic.I);exact Mark. }
pose proof(evaluate_clock _ _ _ _ Copy) as CopyClock.
destruct(timed_mark_snapshot start before out scratch (proj1 M) Parent Out SavedMark)
as (finish & Cap & Tm & Mem & OutFinish & Field).
destruct(system_incorporation_parent start finish out (proj1 M) Cap OutFinish)
as (en & ret & inc & En & Body & IncAt & BoundOut & SameClock & IncRun & Memory & Globals).
exists out,en,ret,inc,finish;repeat split;try assumption;try lia.
unfold gas_cell in *;rewrite <-Mem,<-(Keep 88 (or_intror eq_refl));exact Cell.
Qed.
End Qz6fd.

Module Qz6fe.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz17b Qz17a Qz378 Qz32a Qz627 Qz628 Qz5ff Qz8f Qzde Qze3.

Import Qz629 Qz64e.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qz318.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Definition builder_readers:=map strlit ["htab_item";"memeq";"u256_eq"].


Definition listed_builder_call (names:list mlstring) f:=existsb(fun name=>bool_decide(f=name))names.




Example builder_decl:FLOOKUP guest_table(strlit "update_builder_from_tx")=Some([],(builder_body,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz6fe.

Module Qz6ff.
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
Import Qz4c4 Qz7 Qz494.
Definition stack_in_bounds {F}(s:state 64 F) ev:=
cell_nat s ev 16<=cell_nat s ev 232 /\cell_nat s ev 232<=1024.
Lemma discarded_push_throws {F}(s t:state 64 F) args ev err:mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->
evaluate(discard "stack_push" args,s)=(Some(Exception(strlit "EvmErr")err),t) ->
cell_nat s ev 16=1024 /\err=ValWord(n2w 3) /\memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Bound E;unfold stack_in_bounds,cell_nat in Bound|-*.
destruct(gas_cell s ev 16) as[sp] eqn:Sp;destruct(gas_cell s ev 232) as[cap] eqn:Cap.
rewrite evaluate_eqn in E;cbn [discard evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[p[ls rt]]|] eqn:L;[|discriminate E].
assert(Fn:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_stack_push,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(function_body guestFn_stack_push,_)) as[[r|]z] eqn:B;[destruct r|];try discriminate E.
- destruct(negb _) in E;discriminate E.
- injection E as -> -> <-.
exact(caught_stack_push (set_locals ls(dec_clock s)) z ev sp cap err M Frame Ev Sp Cap (proj1 Bound)(proj2 Bound) B).
Qed.
End Qz6ff.
