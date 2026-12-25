From Candidate Require Import ProofBatch0006 ProofBatch0002 ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0003 ProofBatch0001 ProofBatch0010 ProofBatch0007 ProofBatch0008 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qz160.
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
Definition keeps_count {F} (entry:state 64 F) tab (p:prog 64):=
forall (s t:state 64 F),locals s=locals entry -> evaluate(p,s)=(None,t) ->
locals t=locals entry /\ gas_cell t tab 24=gas_cell s tab 24.
Lemma keep_seq {F} (entry:state 64 F) tab a b :
keeps_count entry tab a -> keeps_count entry tab b -> keeps_count entry tab (Seq a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(a,s)) as [[r|] u] eqn:R;[discriminate E|].
destruct (A _ _ L R) as [Lu Mu];destruct (B _ _ Lu E) as [Lt Mt];split;congruence.
Qed.
Lemma keep_if {F} (entry:state 64 F) tab g a b :
keeps_count entry tab a -> keeps_count entry tab b -> keeps_count entry tab (If g a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|xs|nm xs]|];try discriminate E;destruct (negb _) in E;auto.
Qed.




Lemma keep_header {F} (entry:state 64 F) tab off src v :
(tab+n2w 24)%w<>(tab+off)%w -> has_word entry (strlit "t") tab -> has_word entry src v ->
keeps_count entry tab (panLang.Store (increment (strlit "t") off) (Var Local src)).
Proof.
intros D T V s t L E;split;[exact(eq_trans (proj1(store_keeps_bindings _ _ _ _ E)) L)|].
assert (Ts:has_word s (strlit "t") tab) by (unfold has_word;rewrite L;exact T).
assert (Vs:eval s (Var Local src)=Some(ValWord v)) by (cbn [eval];rewrite L;exact V).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Ts) Vs E) as (_ & _ & U);exact (U _ D).
Qed.
End Qz160.

Module Qz161.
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
Inductive truncate_reached {F} (start:state 64 F):state 64 F -> Prop :=
| truncate_first:truncate_reached start start
| truncate_next s u:truncate_reached start s -> enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) -> truncate_reached start u.
Lemma truncate_guard_above {F} (s:state 64 F) tab saved current v :
has_word s (strlit "t") tab -> has_word s (strlit "n") saved ->
memaddrs s (tab+n2w 24)%w -> gas_cell s tab 24=panSem.Word current ->
eval s truncate_guard=Some(ValWord v) -> v<>n2w 0 -> w2n saved<w2n current.
Proof.
intros T N D M G NZ;unfold truncate_guard in G;cbn [eval] in G;rewrite N,(table_count_read _ _ _ T D M) in G.
cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;destruct (N.ltb_spec (w2n saved) (w2n current));[assumption|injection G as <-;contradiction].
Qed.
Lemma truncate_never_continues {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Continue,t).
Proof.
intro E;cbv beta iota zeta delta [truncate_body truncate_loop function_body guestFn_htab_truncate body] in E;do 2 (rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (eval _ _) in E;try discriminate E;destruct (bool_decide _) in E;try discriminate E;
lazymatch type of E with context [evaluate(?q,?st)]=>destruct (evaluate(q,st)) as [r ?] eqn:R in E end;
injection E as -> _;try clear E;rename R into E).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _) in E;try discriminate E;
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] in E;try discriminate E;destruct (_=?_) in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] z0] in E;try discriminate E;destruct r;try discriminate E;destruct (negb _) in E;discriminate E.
Qed.
Definition truncate_cost excess:=7+(7+5268402250320)*excess.
Definition counted_header {F} (s:state 64 F) tab saved n:=
mapped s /\ has_word s (strlit "t") tab /\ has_word s (strlit "n") saved /\
memaddrs s (tab+n2w 24)%w /\ exists current,gas_cell s tab 24=panSem.Word current /\ n=w2n current-w2n saved.
End Qz161.

Module Qz162.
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
Import Qzd2 Qz11 Qz161 Qzb5 Qzcb Qz107 Qz147.




Lemma truncate_entry_work {F} (s:state 64 F) loop_price :
(forall v,eval s (table_arg 8)=Some v ->
Qzcb.work_at (set_var (strlit "stride") v s) truncate_loop loop_price) ->
Qzcb.work_at s (function_body guestFn_htab_truncate) (5+(1+(loop_price+2))).
Proof.
intros Loop r t k E Good W.
eapply (fine_decl_at (strlit "stride") One (table_arg 8) (Seq truncate_loop (panLang.Return(panLang.Const(n2w 0)))) s t r k (1+(loop_price+2)));[|exact E|exact Good|exact W];intros v V u o h U ok H.
refine ((seq_after_work _ truncate_loop (panLang.Return(panLang.Const(n2w 0))) loop_price 2 (Loop v V) _) o u h U ok H).
intros mid _ res finish j _ _ Cost;rewrite source_work_unfold in Cost;injection Cost as <-;reflexivity.
Qed.
End Qz162.

Module Qz163.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1 Qz3 Qz5 Qz14a Qzd4 Qz18 Qzc Qz10 Qzb5 Qzcb Qz151 Qz152 Qz15e Qz15d Qz14f Qzc7.
Open Scope N_scope.
Import Qz15f.
Import Qz147.
Definition truncate_index_exp:=match truncate_body with Dec _ _ e _=>e|_=>Const(n2w 0) end.
Definition truncate_leaf_exp:=match truncate_body with Dec _ _ _ (Dec _ _ e _)=>e|_=>Const(n2w 0) end.
Definition truncate_delete_call:=match truncate_body with Dec _ _ _ (Dec _ _ _ q)=>q|_=>panLang.Skip end.
Theorem ordered_deletion_pass {F} (s:state 64 F) tab size nodes root live tag price :
mapped s -> has_word s (strlit "t") tab -> size+32<dimword 64 ->
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) ->
(root<>n2w 0 -> ordered_nodes s nodes (n2w size*n2w 8)%w live tag /\ live root) ->
deletion_key_price (lookup_table_price root (size*8)) size=Some price ->
Qzcb.work_at s truncate_body (27+price).
Proof.
intros M T Fit H O Calc r t k E Good W.
replace (27+price) with
((1+operand_steps truncate_index_exp)+((1+operand_steps truncate_leaf_exp)+(statement_steps truncate_delete_call+price)))
by (change (7+(10+(10+price))=27+price);lia).
eapply (fine_decl_at (strlit "pos") One truncate_index_exp _ s t r k _);[|exact E|exact Good|exact W].
intros pos _ u o j U ok J;set (first:=set_var (strlit "pos") pos s) in *.
eapply (fine_decl_at (strlit "leaf") One truncate_leaf_exp _ first u o j _);[|exact U|exact ok|exact J].
intros leaf _ v res h V nt K;set (second:=set_var (strlit "leaf") leaf first) in *.
refine ((discard_call_work second (strlit "htab_del") _ price _) res v h V nt K).
intros vs pc ls sh Args Lookup.
assert (Ts:has_word second (strlit "t") tab) by (unfold second,first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
cbn [extra.OPT_MMAP] in Args;change (eval second (Var Local(strlit "t"))=Some(ValWord tab)) in Ts.
rewrite Ts in Args;cbn [option.OPTION_BIND Basics.compose] in Args.
lazymatch type of Args with context [eval second ?e]=>destruct (eval second e) in Args end;[injection Args as <-|discriminate Args].
assert (Fn:FLOOKUP guest_table (strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;change (code second) with (code s) in Lookup;rewrite (proj1 M),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
intros rr fin total Run GoodRun Work;lazymatch type of Run with evaluate(_,?st)=_=>set (entry:=st) in * end;
eapply (ordered_deletion_price entry tab size nodes root live tag price rr fin total);[exact M|reflexivity|exact Fit|exact H|exact O|exact Calc|exact Run|exact GoodRun|exact Work].
Qed.
Definition ordered_access_table {F} (s:state 64 F) tab size := exists nodes root live tag,
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) /\
(root<>n2w 0 -> ordered_nodes s nodes (n2w size*n2w 8)%w live tag /\ live root).
Corollary bounded_ordered_pass {F} (s:state 64 F) tab size price :
mapped s -> has_word s (strlit "t") tab -> size+32<dimword 64 -> ordered_access_table s tab size ->
deletion_key_price (lookup_table_price (n2w 1) (size*8)) size=Some price ->
Qzcb.work_at s truncate_body (27+price).
Proof.
intros M T Fit (nodes & root & live & tag & Fields & Tree) Calc r t k E Good W.
unfold deletion_key_price in Calc;destruct (compare_and_repair_price size) as [c|] eqn:C;[|discriminate].
set (actual:=5+(5+(3+(lookup_table_price root (size*8)+(11+c))))).
assert (A:deletion_key_price (lookup_table_price root (size*8)) size=Some actual) by (unfold deletion_key_price;rewrite C;reflexivity).
pose proof (ordered_deletion_pass s tab size nodes root live tag actual M T Fit Fields Tree A r t k E Good W) as B.
change (Some(5+(5+(3+(lookup_table_price (n2w 1) (size*8)+(11+c)))))=Some price) in Calc;assert (Eq:5+(5+(3+(lookup_table_price (n2w 1) (size*8)+(11+c))))=price) by congruence;rewrite <-Eq;unfold actual in B;unfold lookup_table_price,lookup_loop_price in B|-*;
change (bool_decide((n2w 1:word 64)=n2w 0)) with false in *;destruct (bool_decide(root=n2w 0));unfold leaf_width_price in *;lia.
Qed.
Import Qz161 Qz162.




Import Qzd2 Qz107.
End Qz163.

Module Qz164.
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
Theorem fresh_heap_table_constructor {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ fresh_heap_table t tab len (N.max 2 (w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_range _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & L & M & Cu & Hu & Room & Limit & Tail & End).
change (w2n tab+88<=w2n keys) in Room.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
destruct (op_returns_word _ _ _ _ V) as (stride & ->).
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") raw) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
change (w2n(n2w 2:word 64)) with 2 in Guard.
assert (Result:ret=ValWord tab /\ fresh_heap_table z tab len (N.max 2 (w2n raw))).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (init_fields_result _ _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (init_fields_result before _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
destruct Result as (R & nodes & order & Range & A & B & D & Fd & G).
split;[exact R|exists nodes,order;unfold key_array_fields,gas_cell in *;rewrite <-End;exact (conj Range (conj A (conj B (conj D (conj Fd G)))))].
Qed.
End Qz164.

Module Qz165.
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
Import Parameters SourceSemantics.

Import Qz4a Qz18 Qz163 Qz164.
Lemma heap_header_mapped tab :
sourceBase<=w2n tab -> w2n tab<=w2n heap_limit -> w2n tab mod 8=0 ->
forall i,i<88 -> i mod 8=0 -> ordinaryDomain (tab+n2w i)%w.
Proof.
intros Low Hi Al i Bound Ia;change (2701131776<=w2n tab) in Low;change (w2n tab<=2952790016) in Hi.
pose proof (frame_slot_offset tab i ltac:(change (dimword 64) with 18446744073709551616;lia)) as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n tab+i-sourceBase)/8);split.
- change ((tab+n2w i)%w=(n2w sourceBase+n2w ((w2n tab+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n (tab+n2w i)%w) at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change ((w2n tab+i-2701131776)/8<3888119741);lia.
Qed.


Import Qz155 Qzc Qz10.


Import Qz156 Qzcb.
End Qz165.

Module Qz166.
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
Import Qz11 Qz80 Qz12f Qzcd Qzb5 Qz67 Qz155 Qz18 Qz156 Qz40.
Import Qz157 Qz158 Qz55 Qz68 Qz150.








Lemma returned_decl_grade {F} key sh e q (s t:state 64 F) out k :
evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) -> source_work statement_steps (Dec key sh e q) s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\
source_work statement_steps q (set_var key v s)=Some j /\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct (eval s e) as [v|];[|discriminate E];destruct (bool_decide _);[|discriminate E].
set (entry:=set_locals _ s) in *;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps q entry) as (j & J);rewrite J in W.
destruct (evaluate(q,entry)) as [r u] eqn:R;injection E as -> _;injection W as <-.
exists v,u,j;auto.
Qed.
Definition zero_leaf_guard:exp 64:=Cmp Equal (Var Local(strlit "leaf")) (Const(n2w 0)).
Lemma first_insert_exits {F} (s t:state 64 F):evaluate(first_insert_arm,s)<>(None,t).
Proof.
change (evaluate(DecCall (strlit "nl") One (strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")] publish_leaf,s)<>(None,t));rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[|discriminate];destruct (lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z];[destruct r|];try discriminate;destruct (_ && _)%bool;[|discriminate].
unfold publish_leaf;rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |- context[evaluate(?p,?st)]=>destruct (evaluate(p,st)) as [[r|] u] end;[discriminate|].
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body eval];destruct (_<=?_);discriminate.
Qed.


Import Qz2d Qz107 Qza1 Qz151.




Import Qz15a Qz165 Qz159 Qz4f.
Import Parameters.
End Qz166.

Module Qz167.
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
Import Qz11 Qz80 Qz12f Qzcd Qzb5 Qz67 Qz155 Qz18 Qz156 Qz40.
Import Qzf0 Qz166 Qz157 Qz4f Qz154 Qzc7 Qzb Qz150 Qzde.
Definition grow_amount name width:exp 64:=Panop Mul [Op Add[Var Local name;Const(n2w 1)];width].
Definition grow_stage key off width tail:=DecCall key One (strlit "alloc") [grow_amount (strlit "ncap") width]
(Seq (copy_call (Var Local key) (table_arg off) (grow_amount (strlit "nodecap") width))
(Seq (write_field off (Var Local key)) tail)).
Definition grow_finish:=Seq (write_field 16 (Panop Mul[table_arg 16;Const(n2w 2)]))
(Seq(write_field 80 (Var Local(strlit "ncap")))(panLang.Return(Const(n2w 0)))).
Definition grow_arrays:=grow_stage (strlit "keys") 32 (Var Local(strlit "stride"))
(grow_stage (strlit "nodes") 40 (Const(n2w 32)) (grow_stage (strlit "order") 48 (Const(n2w 8)) grow_finish)).
Definition grow_double:exp 64:=Panop Mul[Var Local(strlit "nodecap");Const(n2w 2)].
Lemma grow_shape:function_body guestFn_htab_grow=Dec (strlit "nodecap") One (table_arg 80)
(Dec (strlit "ncap") One grow_double (Dec (strlit "stride") One (table_arg 8) grow_arrays)).
Proof. reflexivity. Qed.
Definition trap_price_env f:=if bool_decide(f=strlit "trap_with") then normal_quote no_prices (function_body guestFn_trap_with) else None.
Lemma trap_price_sound {F}:@normal_env F trap_price_env.
Proof.
intros f ps b sh n L Q;unfold trap_price_env in Q;destruct (bool_decide _) eqn:T;[apply bool_decide_spec in T;subst f|discriminate Q].
assert (Fn:FLOOKUP guest_table (strlit "trap_with")=Some([(strlit "code",One)],(function_body guestFn_trap_with,One))) by (vm_compute;reflexivity).
rewrite Fn in L;injection L as _ <- _;exact(normal_quote_sound no_prices empty_prices_sound _ _ Q).
Qed.
Lemma returned_seq_grade {F} p q (s t:state 64 F) ret k :
(forall (a b:state 64 F) v,evaluate(p,a)<>(Some(panSem.Return v),b)) ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) -> source_work statement_steps (Seq p q) s=Some k ->
exists u j h,evaluate(p,s)=(None,u) /\ source_work statement_steps p s=Some j /\
evaluate(q,u)=(Some(panSem.Return ret),t) /\ source_work statement_steps q u=Some h /\ k=1+(j+h).
Proof.
intros N E W;destruct (seq_return_after _ _ _ _ _ N E) as (u & A & B).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite A,<-!source_work_unfold in W.
destruct (source_work_total statement_steps p s) as (j & J);destruct (source_work_total statement_steps q u) as (h & H).
rewrite J,H in W;injection W as <-;exists u,j,h;auto.
Qed.
Definition growth_locals {F} (s:state 64 F) cap stride:=
has_word s (strlit "nodecap") (n2w cap) /\ has_word s (strlit "stride") (n2w stride).


Lemma grow_amount_eval {F} (s:state 64 F) width cap step:
has_word s (strlit "nodecap") (n2w cap) -> eval s width=Some(ValWord(n2w step)) ->
eval s (grow_amount (strlit "nodecap") width)=Some(ValWord(n2w((cap+1)*step))).
Proof.
intros C X;unfold grow_amount;cbn [eval extra.OPT_MMAP];rewrite C,X.
change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w step)%w)=Some(ValWord(n2w((cap+1)*step)))).
rewrite (proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.




Definition growth_fits cap stride:=forall w,w=stride \/ w=32 \/ w=8 -> (cap+1)*w+32<dimword 64.
End Qz167.

Module Qz168.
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
Import Qz11 Qz80 Qz12f Qzcd Qzb5 Qz67 Qz155 Qz18 Qz156 Qz40.
Import Qzf0 Qz166 Qz157 Qz4f Qz154 Qzc7 Qzb Qz150 Qzde.
Import Qz167 Qz50.
Definition publishes_capacity {F} (p:prog 64):=forall (s t:state 64 F) tab next ret,
has_word s (strlit "t") tab -> has_word s (strlit "ncap") next ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> gas_cell t tab 80=panSem.Word next.
Lemma grow_finish_capacity {F}:@publishes_capacity F grow_finish.
Proof.
intros s t tab next ret T N E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite L;exact T).
assert (Nu:has_word u (strlit "ncap") next) by (unfold has_word;rewrite L;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Wrote & Ret).
destruct (stored_word _ _ _ (Var Local(strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Wrote) as (_ & Cell & _).
rewrite (return_zero_state _ _ _ Ret);exact Cell.
Qed.
Lemma grow_stage_capacity {F} key off width q:key<>strlit "t" -> key<>strlit "ncap" ->
@publishes_capacity F q -> @publishes_capacity F (grow_stage key off width q).
Proof.
intros K1 K2 Next s t tab cap ret T N E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & _ & _ & _ & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set (st0:=st) in * end.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Stores).
destruct (discard_done _ _ _ _ Copy) as (Lv & _).
destruct (return_after_store _ _ _ _ _ _ Stores) as (w & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & _).
apply (Next w u tab cap ret);[| |exact Tail];unfold has_word;rewrite Lw,Lv;unfold st0;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma array_growth_capacity {F}:@publishes_capacity F grow_arrays.
Proof. unfold grow_arrays;repeat (apply grow_stage_capacity;[discriminate|discriminate|]);apply grow_finish_capacity. Qed.
Theorem doubled_capacity {F} (s t:state 64 F) tab cap ret:
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros T D C E;rewrite grow_shape in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in Read;injection Read as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & Double & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in Double;rewrite FLOOKUP_UPDATE in Double.
change (Some (ValWord ((n2w cap:word 64)*n2w 2)%w)=Some v) in Double;rewrite word_mul_n2w,N.mul_comm in Double;injection Double as <-.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (stride & last & _ & End & ->).
lazymatch type of End with evaluate(_,?st)=_=>apply (array_growth_capacity st last tab (n2w(2*cap)) ret);[| |exact End] end;
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
End Qz168.

Module Qz169.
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
Import Qz11 Qz80 Qz12f Qzcd Qzb5 Qz67 Qz155 Qz18 Qz156 Qz40.
Import Qzf0 Qz166 Qz157 Qz4f Qz154 Qzc7 Qzb Qz150 Qzde.
Import Qz167 Qz50.
Import Qz168.
Definition free_arm:=match function_body guestFn_htab_new_node with Dec _ _ _ (Seq (If _ a _) _)=>a|_=>panLang.Skip end.
Definition node_finish:=match function_body guestFn_htab_new_node with Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Definition grow_call:prog 64:=Call (Some(None,None)) (strlit "htab_grow") [Var Local(strlit "t")].
Definition after_free:=Dec (strlit "next") One (table_arg 64) (Seq (If grow_node_test grow_call panLang.Skip) node_finish).
Lemma new_node_shape:function_body guestFn_htab_new_node=Dec (strlit "f") One (table_arg 72) (Seq (If free_node_test free_arm panLang.Skip) after_free).
Proof. reflexivity. Qed.




Lemma free_arm_exits {F} (s t:state 64 F):evaluate(free_arm,s)<>(None,t).
Proof.
unfold free_arm;cbn [function_body guestFn_htab_new_node body];do 2 (rewrite (evaluate_eqn (Dec _ _ _ _));cbn [evaluate_body];
destruct (eval _ _);[destruct (bool_decide _)|];try discriminate).
rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(?p,?st)]=>destruct (evaluate(p,st)) as [[r|] u] end;[discriminate|].
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];destruct (eval _ _);try discriminate;destruct (_<=?_);discriminate.
Qed.
End Qz169.

Module Qz16a.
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
Import Qz11 Qz80 Qz12f Qzcd Qzb5 Qz67 Qz155 Qz18 Qz156 Qz40.
Import Qz166 Qz157 Qz158 Qz165 Qz15a.
Import Parameters.








Definition storage_key_copy1:=copy_call (Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)).
Definition storage_key_copy2:=copy_call (Op Add[Var Global(strlit "sk_buf");Const(n2w 20)]) (Var Local(strlit "key")) (Const(n2w 32)).
Definition storage_key_return:prog 64:=panLang.Return(Var Global(strlit "sk_buf")).


Import Qz86 Qz54 Qzde.
Lemma global_frame_seq {F} a b: @global_frame F a -> @global_frame F b -> @global_frame F (Seq a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(a,s)) as [[o|] u] eqn:R;[injection E as <- <-;exact(A _ _ _ C R)|].
exact(eq_trans (B _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ R) C) E) (A _ _ _ C R)).
Qed.
Lemma global_frame_if {F} g a b:@global_frame F a -> @global_frame F b -> @global_frame F (If g a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity];destruct (negb _);[exact(A _ _ _ C E)|exact(B _ _ _ C E)].
Qed.
Lemma global_frame_decl {F} k sh e p: @global_frame F p -> @global_frame F (Dec k sh e p).
Proof.
intros P s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e);[destruct (bool_decide _)|];try solve [injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:R;injection E as <- <-;lazymatch type of R with evaluate(_,?st)=_=>exact(P st u _ C R) end.
Qed.
Lemma memcpy_globals {F}:@global_frame F (function_body guestFn_memcpy).
Proof.
apply global_frame_decl;repeat first [apply global_frame_seq|apply global_frame_if|
apply (@while_preserves_observation F _ globals)|apply elementary_globals;reflexivity].
Qed.
Lemma copy_globals_env {F}:@global_env F (fun f=>bool_decide(f=strlit "memcpy")).
Proof.
intros f Is;apply bool_decide_spec in Is;subst f;intros vs p ls sh L.
unfold lookup_code in L;rewrite (proj2 scan_code_lookup) in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact memcpy_globals.
Qed.
Lemma storage_key_range {F} (s t:state 64 F) buf ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) -> w2n buf+52<=dimword 64 ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n buf) 52.
Proof.
intros C Buf Fit E.
pose proof (globals_check_sound _ copy_globals_env (function_body guestFn_sk_make) eq_refl s t _ C E) as G.
change (evaluate(Seq storage_key_copy1 (Seq storage_key_copy2 storage_key_return),s)=(Some(panSem.Return ret),t)) in E.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy1 eq_refl) E) as (u & One & Tail).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy2 eq_refl) Tail) as (v & Two & End).
assert (Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ One) C).
assert (Gu:globals u=globals s) by exact (globals_check_sound _ copy_globals_env storage_key_copy1 eq_refl _ _ _ C One).
assert (D:eval u (Op Add[Var Global(strlit "sk_buf");Const(n2w 20)])=Some(ValWord(buf+n2w 20)%w)).
{ apply gas_address_eval;rewrite Gu;exact Buf. }
pose proof (frame_slot_offset buf 20 ltac:(lia)) as Sum.
destruct (copy_call_range s u (Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)) buf 20 C Buf eq_refl eq_refl ltac:(lia) One) as (_ & M1).
destruct (copy_call_range u v _ _ (Const(n2w 32)) _ 32 Cu D eq_refl eq_refl ltac:(rewrite Sum;lia) Two) as (_ & M2).
unfold storage_key_return in End;rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct (eval _ _) in End;try discriminate End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
split;[exact G|intros a R;change (memory v a=memory s a);rewrite M2 by (rewrite Sum;lia);apply M1;lia].
Qed.
Import Qz149.
End Qz16a.

Module Qz16b.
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
Definition node_header {F} (s:state 64 F) tab free next cap stride:=
forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w.
End Qz16b.

Module Qz16c.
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
Definition growth_header_post {F} (s t:state 64 F) tab cap field :=
gas_cell t tab field = if field=?80 then panSem.Word(n2w(2*cap)) else gas_cell s tab field.
Definition growth_header_spec {F} field cap stride (q:prog 64):=
forall (s t:state 64 F) tab heap ret,code s=guest_table -> has_word s (strlit "t") tab ->
growth_locals s cap stride -> has_word s (strlit "ncap") (n2w(2*cap)) ->
heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
evaluate(q,s)=(Some(panSem.Return ret),t) -> growth_header_post s t tab cap field.
Lemma growth_amount_named {F} (s:state 64 F) name width n d :
has_word s name (n2w n) -> eval s width=Some(ValWord(n2w d)) ->
eval s (grow_amount name width)=Some(ValWord(n2w((n+1)*d))).
Proof.
intros N D;unfold grow_amount;cbn [eval extra.OPT_MMAP];rewrite N,D.
change (Some(ValWord(((n2w n:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((n+1)*d)))).
rewrite (proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition growth_stage_entry {F} (s:state 64 F) tab heap cap stride:=
code s=guest_table /\ has_word s (strlit "t") tab /\ growth_locals s cap stride /\
has_word s (strlit "ncap") (n2w(2*cap)) /\ heap_ptr_at s heap /\
w2n tab+88<=w2n heap /\ w2n heap<=w2n heap_limit.
Lemma relocation_stage {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ (forall field,field+8<=88 -> field<>off -> gas_cell w tab field=gas_cell s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_range key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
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
Lemma growth_stage_header {F} key off width q cap stride d field :
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> field<>off -> field+8<=88 ->
(forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
@growth_header_spec F field cap stride q -> @growth_header_spec F field cap stride (grow_stage key off width q).
Proof.
intros Kt Ks Kn Kc Off Different Range Width Large Small Rest s t tab heap ret Code T Loc N Hp Below Limit E.
destruct (relocation_stage key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small
(conj Code (conj T (conj Loc (conj N (conj Hp (conj Below Limit)))))) E)
as (next & w & fin & (Cw & Tw & Locw & Nw & Hw & Low & Lim) & Space & Slot & Keep & End & Result).
pose proof (Rest w fin tab next ret Cw Tw Locw Nw Hw Low Lim End) as Last.
unfold growth_header_post in *;unfold gas_cell in *;rewrite <-Result.
rewrite Last;destruct (field=?80);[reflexivity|apply Keep;assumption].
Qed.
Lemma growth_finish_header {F} cap stride field:field<>16 -> field<88 -> @growth_header_spec F field cap stride grow_finish.
Proof.
intros Diff Range s t tab heap ret _ T _ N _ _ _ E.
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
unfold growth_header_post,gas_cell;rewrite (return_zero_state _ _ _ Ret);cbn [memory empty_locals set_locals].
destruct (N.eqb_spec field 80) as [->|D];[exact Stored|rewrite Other2,Other1;[reflexivity| |];intro Eq;apply offset_equal in Eq;try reflexivity;try (change (field<18446744073709551616);lia);lia].
Qed.
Definition allocated_growth_fits cap stride:=forall d,d=stride \/ d=32 \/ d=8 -> (2*cap+1)*d<dimword 64.
Theorem grow_header_result {F} (s t:state 64 F) tab heap cap stride field ret:
(field=0 \/ field=8 \/ field=64 \/ field=72 \/ field=80) ->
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
End Qz16c.

Module Qz16d.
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
Lemma read_one_scalar {F} (s:state 64 F) a v:eval s (panLang.Load One a)=Some v -> exists x,v=Val x.
Proof.
cbn [eval];destruct (eval s a) as [[[p]| | ]|];try discriminate;cbn [ValWord mem_load mem_load_f];destruct (classical_dec _);destruct (is_wf_shape _ _);intro E;try discriminate E;injection E as <-;eauto.
Qed.
Lemma store_scalar_other {F} (s t:state 64 F) a e addr x:
eval s a=Some(ValWord addr) -> eval s e=Some(Val x) -> evaluate(Store a e,s)=(None,t) ->
forall p,p<>addr -> memory t p=memory s p.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,V in E;cbn [ValWord flatten mem_stores] in E.
unfold mem_store in E;destruct (classical_dec _);[injection E as <-|discriminate E].
intros p Diff;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
Lemma node_finish_keeps {F} (s t:state 64 F) tab ret field :
field<64 ->
has_word s (strlit "t") tab -> evaluate(node_finish,s)=(Some(panSem.Return ret),t) -> gas_cell t tab field=gas_cell s tab field.
Proof.
intros Below T E;destruct (returned_decl _ _ _ _ _ _ _ E) as (n & u & Read & Run & ->).
destruct (read_one_scalar _ _ _ Read) as (x & ->).
set (st:=set_var (strlit "n") (Val x) s) in *.
assert (T1:has_word st (strlit "t") tab) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & End).
destruct (stored_value _ _ _ _ Put) as (value & V).
destruct (Qz9e.op_returns_word _ _ _ _ V) as (w & ->).
pose proof (store_scalar_other _ _ _ _ _ _ (increment_eval _ _ _ (n2w 64) T1) V Put) as O.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct (eval _ _) in End;try discriminate End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
apply (O (tab+n2w field)%w);intro Eq;apply offset_equal in Eq;[lia|change (field<18446744073709551616);lia|reflexivity].
Qed.




Definition growth_header {F} (s:state 64 F) tab heap cap stride:=
heap_ptr_at s heap /\ memaddrs s (tab+n2w 80)%w /\ gas_cell s tab 80=panSem.Word(n2w cap) /\
memaddrs s (tab+n2w 8)%w /\ gas_cell s tab 8=panSem.Word(n2w stride).
Lemma grow_call_header {F} (s t:state 64 F) tab heap cap stride field:
(field=0 \/ field=8 \/ field=64 \/ field=72 \/ field=80) ->
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> growth_header_post s t tab cap field.
Proof.
intros Field C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_header_result entry u tab heap cap stride field _ Field C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma grow_call_length {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> gas_cell t tab 0=gas_cell s tab 0.
Proof. apply (grow_call_header s t tab heap cap stride 0);auto. Qed.
End Qz16d.

Module Qz16e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdf Qze7 Qz1 Qze4 Qz5 Qz55 Qz56 Qz89 Qz76.
Open Scope N_scope.

Lemma validation_read_only {F} : @preserves_call F (strlit "validate_transaction").
Proof.
set (env:=fold_left read_grant (map strlit ["u256_fits_word";"validate_transaction"]) intrinsic_reads).
assert (Base:@read_env F intrinsic_reads) by
(exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F))).
assert (Env:@read_env F env) by
(exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ Base)).
apply Env;vm_compute;reflexivity.
Qed.






Import Qzd4.
End Qz16e.

Module Qz16f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz3 Qz49.
Open Scope N_scope.

Definition keeps_memory {F} (p:prog 64) := forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> memory t=memory s.
Lemma seq_memory {F} a b : @keeps_memory F a -> @keeps_memory F b -> @keeps_memory F (Seq a b).
Proof.
intros A B s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(a,s)) as [o u] eqn:First;destruct o;[injection E as <- <-;exact (A _ _ _ First)|].
rewrite (B _ _ _ E);exact (A _ _ _ First).
Qed.
Lemma shared_store_memory {F} k a e : @keeps_memory F (ShMemStore k a e).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s a) as [[[x]| | ]|],(eval s e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
unfold sh_mem_store in E;repeat match type of E with context [if ?b then _ else _]=>destruct b;try solve [injection E as <- <-;reflexivity] end;
destruct (ffi.call_FFI _ _ _ _);injection E as <- <-;reflexivity.
Qed.
Lemma zero_output_memory {F} f a b c : @keeps_memory F (ExtCall f a b c (panLang.Const(n2w 0))).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s a) as [[[x]| | ]|],(eval s b) as [[[y]| | ]|],(eval s c) as [[[z]| | ]|];try solve [injection E as <- <-;reflexivity].
change (w2n(n2w 0:word 64)) with 0 in E.
cbn [eval ValWord] in E.
match type of E with context [match ?read with Some _=>_ | None=>_ end]=>destruct read as [data|] end;try solve [injection E as <- <-;reflexivity].
change (w2n(n2w 0:word 64)) with 0 in E.
change (misc.read_bytearray z 0 (mem_load_byte (memory s) (memaddrs s) (be s))) with (Some ([]:list word8)) in E.
cbn iota in E;destruct (ffi.call_FFI (ffi s) (ffi.ExtCall f) data []) as [next bytes|out] eqn:Call.
all:try solve [injection E as <- <-;reflexivity].
pose proof (stack_removeProof.call_FFI_LENGTH _ _ _ _ _ _ Call) as Size.
destruct bytes;[injection E as <- <-;reflexivity|cbn [list.LENGTH] in Size;lia].
Qed.
Theorem trap_memory {F}:@keeps_memory F (function_body guestFn_trap_with).
Proof.
unfold function_body;cbn [guestFn_trap_with body];repeat apply seq_memory;
try apply shared_store_memory;try apply zero_output_memory.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (finite_map.FLOOKUP _ _);try solve [injection E as <- <-;reflexivity];destruct (eval s (Var Local (strlit "code")));try solve [injection E as <- <-;reflexivity];destruct (_ && _)%bool;injection E as <- <-;reflexivity.
Qed.
End Qz16f.

Module Qz170.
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
Import Qz1 Qz51 Qz50 Qz9e Qz3.
Open Scope N_scope.

Definition fixed_offset (base:mlstring) (a:exp 64) : option N :=
match a with
|Var Local k=>if decide(k=base) then Some 0 else None
|Op Add [Var Local k;Const w]=>if decide(k=base) then Some(w2n w) else None
| _=>None end.
Lemma fixed_address {F} key a off (s:state 64 F) base :
fixed_offset key a=Some off -> has_word s key base -> eval s a=Some(ValWord(base+n2w off)%w).
Proof.
destruct a;cbn [fixed_offset];try discriminate.
- destruct v;try discriminate;destruct (decide _) as [->|];[|discriminate];intros [= <-] K;rewrite (proj1 WORD_ADD_0);exact K.
- destruct b;try discriminate;destruct l as [|x [|y rest]];try discriminate;destruct x;try discriminate;destruct v;try discriminate;destruct y;try discriminate;destruct rest;try discriminate.
destruct (decide _) as [->|];[|discriminate];intros [= <-] K;rewrite n2w_w2n;apply increment_eval,K.
Qed.

Definition scalar_rhs (e:exp 64) :=
match e with Op _ _|panLang.Shift _ _ _|Const _=>true|_=>false end.
Lemma scalar_rhs_value {F} e (s:state 64 F) v :
scalar_rhs e=true -> eval s e=Some v -> exists w,v=ValWord w.
Proof.
destruct e;cbn [scalar_rhs];try discriminate;intros _ E.
- injection E as <-;eauto.
- eapply op_returns_word;exact E.
- cbn [eval] in E;destruct (eval s e1) as [[[a]| | ]|],(eval s e2) as [[[b]| | ]|];try discriminate.
destruct (wordLang.word_sh _ _ _) in E;[injection E as <-;eauto|discriminate].
Qed.

(** A fixed sequence of scalar stores has a computable write footprint modulo the
    guest word size, including the prefix executed before a failed store. *)
Fixpoint fixed_stores (base:mlstring) (p:prog 64) : option (list N) :=
match p with
|Seq (Store a e) b=>match fixed_offset base a,fixed_stores base b with
|Some off,Some rest=>if scalar_rhs e then Some(off::rest) else None |_,_=>None end
|panLang.Return _=>Some [] | _=>None end.
Lemma fixed_stores_sound {F} key p offsets :
fixed_stores key p=Some offsets -> forall (s t:state 64 F) base addr r,
has_word s key base -> (forall i,List.In i offsets -> addr<>(base+n2w i)%w) ->
evaluate(p,s)=(r,t) -> memory t addr=memory s addr.
Proof.
revert offsets;induction p;intros offsets Q st t base addr r K Out E;try discriminate Q.
- destruct p1;try discriminate Q;cbn [fixed_stores] in Q.
destruct (fixed_offset key e) as [off|] eqn:A;[|discriminate].
destruct (fixed_stores key p2) as [rest|] eqn:Tail;[|discriminate].
destruct (scalar_rhs e0) eqn:S;[|discriminate];injection Q as <-.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(Store e e0,st)) as [res u] eqn:B.
assert (Frame:locals u=locals st /\ memory u addr=memory st addr).
{ rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite (fixed_address _ _ _ _ _ A K) in B.
destruct (eval st e0) as [v|] eqn:V;[|injection B as <- <-;auto].
destruct (scalar_rhs_value _ _ _ S V) as [w ->];cbn [ValWord flatten mem_stores] in B;unfold mem_store in B.
destruct (classical_dec _);[|injection B as <- <-;auto];injection B as <- <-;split;[reflexivity|].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _) as [Eq|];[exfalso;exact (Out off (or_introl eq_refl) (eq_sym Eq))|reflexivity]. }
destruct Frame as (Loc & M);destruct res;[injection E as <- <-;exact M|].
rewrite (IHp2 rest eq_refl u t base addr r);[exact M|unfold has_word;rewrite Loc;exact K|intros i In;apply Out;right;exact In|exact E].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Example digit_offsets : fixed_stores (strlit "p") (function_body guestFn_u256_to_digits)=Some [0;8;16;24;32;40;48;56].
Proof. reflexivity. Qed.

Import Qz41 Qz4c.
Definition digit_clear key (n:N) : prog 64 :=
While (Cmp Lower (Var Local (strlit "i")) (Const(n2w n)))
(Seq (Store (indexed_address key (strlit "i") 8) (Const(n2w 0)))
(Assign Local (strlit "i") (increment (strlit "i") (n2w 1)))).

Lemma clear_digits_memory {F} key n (s t:state 64 F) addr r :
key<>strlit "i" -> n<dimword 64 ->
(forall base i,has_word s key base -> w2n i<n -> addr<>indexed_word base i 8) ->
evaluate(digit_clear key n,s)=(r,t) -> memory t addr=memory s addr.
Proof.
intros Different Small;unfold digit_clear;remember (clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0);intros st -> Safe Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (eval st (Cmp _ _ _)) as [[[w]| | ]|] eqn:G;try solve [injection Run as <- <-;reflexivity].
destruct (negb _) eqn:Z;[|injection Run as <- <-;reflexivity].
destruct (clock st=?0) eqn:C;[injection Run as <- <-;reflexivity|apply N.eqb_neq in C].
destruct (evaluate(Seq _ _,dec_clock st)) as [o u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as Time;change (clock u<=clock st-1) in Time.
assert (Facts:memory u addr=memory st addr /\ FLOOKUP(locals u)key=FLOOKUP(locals st)key).
{ rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
rewrite (evaluate_eqn (Store _ _)) in B;cbn [evaluate_body] in B.
destruct (eval (dec_clock st) (indexed_address key (strlit "i") 8)) as [a|] eqn:A;[|injection B as <- <-;auto].
destruct (indexed_inputs _ _ _ _ _ A) as (base & i & Base & Id & ->).
assert (Less:w2n i<n).
{ cbn [eval] in G;rewrite Id in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n,w2n_n2w,N.mod_small in G by exact Small.
destruct (N.ltb_spec (w2n i) n);[assumption|injection G as <-;discriminate Z]. }
cbn [eval ValWord flatten mem_stores] in B;unfold mem_store in B.
destruct (classical_dec _) in B;[|injection B as <- <-;auto].
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct (eval _ (increment _ _));[destruct (is_valid_value _ _ _ _)|];injection B as <- <-;
split;cbn [set_var set_locals locals set_memory set_clock dec_clock memory];try reflexivity.
all:try solve [rewrite FLOOKUP_UPDATE;destruct (decide _);congruence].
all:rewrite combin.APPLY_UPDATE_THM;destruct (decide _) as [Eq|];[exfalso;exact (Safe _ _ Base Less (eq_sym Eq))|reflexivity]. }
destruct Facts as (Mem & Slot);destruct o as [[]|];try solve [injection Run as <- <-;exact Mem].
all:refine (eq_trans (IH (clock u) ltac:(lia) u eq_refl _ Run) Mem);
intros base i Base Lt;apply Safe;[unfold has_word in *;rewrite <-Slot;exact Base|exact Lt].
Qed.
End Qz170.

Module Qz171.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz82 Qz55 Qz56 Qz16f Qz49 Qz170 Qz1 Qz41 Qz76.
Open Scope N_scope.

Inductive template :=
| literal (n:N) | local (k:mlstring) | plus (a b:template) | product (a b:template) | lower (a b:template).
Fixpoint expression (pat:template) : exp 64 := match pat with
| literal n=>Const(n2w n) |local k=>Var Local k
|plus a b=>Op Add [expression a;expression b] |product a b=>Panop Mul [expression a;expression b]
|lower a b=>Cmp Lower (expression a) (expression b) end.
Fixpoint matches (pat:template) (e:exp 64) :=match pat,e with
|literal n,Const w=>bool_decide(w=n2w n) |local k,Var Local x=>bool_decide(x=k)
|plus a b,Op Add [x;y]|product a b,Panop Mul [x;y]|lower a b,Cmp Lower x y=>matches a x && matches b y
|_,_=>false end.
Lemma matches_sound pat e:matches pat e=true -> e=expression pat.
Proof.
revert e;induction pat;intros e;destruct e;cbn [matches];try discriminate.
- intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct v;try discriminate;intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct b;try discriminate;destruct l as [|x [|y [|z l]]];try discriminate.
intros H;apply Bool.andb_true_iff in H as [A B];rewrite (IHpat1 _ A),(IHpat2 _ B);reflexivity.
- destruct p;try discriminate;destruct l as [|x [|y [|z l]]];try discriminate.
intros H;apply Bool.andb_true_iff in H as [A B];rewrite (IHpat1 _ A),(IHpat2 _ B);reflexivity.
- destruct c;try discriminate;intros H;apply Bool.andb_true_iff in H as [A B];rewrite (IHpat1 _ A),(IHpat2 _ B);reflexivity.
Qed.
Definition clear_base b := strlit(if b:bool then "q" else "r").
Definition clear_count b : N := if b:bool then 16 else 8.
Definition is_clear b (p:prog 64) := let i:=local(strlit "i") in match p with
|While g (Seq (Store a e) (Assign Local k next))=>
matches (lower i (literal(clear_count b))) g && matches (plus (local(clear_base b)) (product i (literal 8))) a &&
matches (literal 0) e && bool_decide(k=strlit "i") && matches (plus i (literal 1)) next
| _=>false end.


Definition clear_case p:=if is_clear true p then Some true else if is_clear false p then Some false else None.
Definition clear_site p:=match clear_case p with Some _=>true|_=>false end.



Definition named (a b:mlstring):=bool_decide(a=b).









Local Opaque function_body evaluate guest_table.
Lemma lookup_body f ps body sh (vs:list(panSem.v 64)) p ls rt :
FLOOKUP guest_table f=Some(ps,(body,sh)) -> lookup_code guest_table f vs=Some(p,(ls,rt)) -> p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;congruence. Qed.
Definition index_product i := product i (literal 8).
Definition sym k := local (strlit k).
Definition indexed k i := plus (sym k) (index_product i).
Definition division_destinations :=
[indexed "q" (sym "j");sym "r";indexed "vn" (sym "i");sym "vn";indexed "un" (sym "m");
indexed "un" (sym "i");sym "un";indexed "un" (plus (sym "i") (sym "j"));
indexed "un" (plus (sym "j") (sym "n"));indexed "r" (sym "i")].
Definition division_write (a e:exp 64) := existsb (fun pat=>matches pat a) division_destinations.








Section Blob.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=guest_table.










End Blob.
End Qz171.

Module Qz172.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qze1 Qz3 Qz5 Qz54 Qz55 Qz82 Qz171 Qz81.
Open Scope N_scope.



Definition gas_field_writers f := existsb (fun k=>bool_decide(f=strlit k))
["get_account";"get_code";"calculate_blob_gas_price"].










(** The division hypotheses are relative to the particular invocation of
    blob pricing. Other divisions elsewhere in the same transaction can use
    unrelated buffers. *)
End Qz172.

Module Qz173.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qzdf Qze7 Qze0 Qzf7 Qz1 Qz81 Qz3 Qz5 Qze6 Qze4 Qz16d Qz16e Qz55 Qzd4 Qze1 Qz172.
Open Scope N_scope.
Definition tx_body:=function_body guestFn_process_transaction.
Definition after_check:=match find_binding (strlit "price") tx_body with
|Some(DecCall _ _ _ _ b)=>b | _=>Skip end.




Definition tx_args: list(exp 64):=[loc "tx";loc "sender"].
Definition admission_binding:=DecCall (strlit "price") (Comb [One;One;One;One]) (strlit "check_transaction") tx_args after_check.
Definition intrinsic_add:=Op Add [RField 0 (loc "intrinsic");RField 1 (loc "intrinsic")].
Definition charge_binding:=DecCall (strlit "intrinsic") (Comb[One;One;One]) (strlit "validate_transaction") tx_args
(Seq Skip (Dec (strlit "intrinsic_gas") One intrinsic_add admission_binding)).
Definition binding_name k (p:prog 64):= match p with DecCall x _ _ _ _ =>bool_decide(x=strlit k)|_=>false end.
Definition decl_name k (p:prog 64):= match p with Dec x _ _ _=>bool_decide(x=strlit k)|_=>false end.






Lemma mapped_body {F} (s:state 64 F) name (args:list(panSem.v 64)) ps body proto b ls rt :
code s=guest_table -> FLOOKUP guest_table name=Some(ps,(body,proto)) ->
lookup_code (code s) name args=Some(b,(ls,rt)) -> b=body.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;congruence. Qed.



Definition transaction_reads {F} root (start validation admission debit:state 64 F) checked gas :=
eval admission tx_gas_load=Some(ValWord checked) /\
exists tx,has_word validation (strlit "tx") tx /\ has_word admission (strlit "tx") tx /\
has_word debit (strlit "tx") tx /\ gas_cell admission tx 144=panSem.Word checked /\
gas_cell debit tx 144=panSem.Word gas /\
(cell_calls root start (tx+n2w 144)%w gas_field_writers -> checked=gas).

(** All three states are extracted from the same returning guest transaction. *)



Lemma returning_launch_gas {F} root (start launch t:state 64 F) gas i tail ret :
code launch=guest_table -> reached root start (split_launch tail) launch ->
has_word launch (strlit "gas") gas -> has_word launch (strlit "intrinsic_gas") i ->
eval launch (RField 0 (loc "intrinsic"))=Some(ValWord i) ->
evaluate(split_launch tail,launch)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\ has_word u (strlit "gas") gas /\ has_word u (strlit "mgas") (regular_start gas i i) /\
has_word u (strlit "reservoir") (bank_start gas i i) /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C R G I Field Run.
destruct (returning_declaration _ _ _ _ _ _ _ _ _ R Run) as (exec & l1 & E & _ & D1 & B1).
cbn [sub loc eval extra.OPT_MMAP] in E;rewrite G,I in E;injection E as <-.
destruct (returning_declaration _ _ _ _ _ _ _ _ _ D1 B1) as (budget & l2 & V & _ & D2 & B2).
cbn [sub loc eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
destruct (decide(strlit "execution_gas"=strlit "intrinsic")) as [Bad|] in V;[discriminate Bad|]. cbn [eval loc] in Field;rewrite Field in V;injection V as <-.
destruct (returning_binding _ _ _ _ _ _ _ _ _ _ D2 B2) as (vs & pc & ls & sh & val & z & l3 & A & L & _ & Min & D3 & B3).
cbn [loc eval extra.OPT_MMAP set_var set_locals locals] in A;rewrite !FLOOKUP_UPDATE in A;injection A as <-.
cbn [set_var set_locals code] in L;rewrite C in L.
lazymatch type of Min with evaluate(_,set_locals _ ?st)=_ =>pose proof (guest_select true _ _ _ _ _ st _ _ L Min) as -> end.
destruct (returning_declaration _ _ _ _ _ _ _ _ _ D3 B3) as (bank & last & BV & _ & DT & BT).
cbn [sub loc eval extra.OPT_MMAP set_var set_locals locals] in BV;rewrite !FLOOKUP_UPDATE in BV;injection BV as <-.
lazymatch type of DT with reached _ _ _ ?u=>exists u,last end.
split;[exact DT|];split;[|split;[|split;[|exact BT]]];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first [exact G|reflexivity].
Qed.
Lemma returning_launch {F} root (start launch t:state 64 F) gas i tail ret :
code launch=guest_table -> reached root start (split_launch tail) launch ->
has_word launch (strlit "gas") gas -> has_word launch (strlit "intrinsic_gas") i ->
eval launch (RField 0 (loc "intrinsic"))=Some(ValWord i) ->
evaluate(split_launch tail,launch)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\ has_word u (strlit "mgas") (regular_start gas i i) /\
has_word u (strlit "reservoir") (bank_start gas i i) /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C R G I V E;destruct(returning_launch_gas _ _ _ _ _ _ _ _ C R G I V E)
as (u & last & Site & _ & Reg & Bank & Run);exists u,last;auto.
Qed.
End Qz173.

Module Qz174.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz173 Qzf7 Qze7 Qze0 Qz81 Qz1 Qz4d Qz9e Qz3 Qz5 Qzd4 Qze6.
Open Scope N_scope.

Definition returned_gas off : exp 64 := panLang.Load One (increment (strlit "out") (n2w off)).
Definition gross_used := sub (sub (loc "gas") (returned_gas 0)) (returned_gas 56).
Definition gross_tail := match declaration_named (strlit "used_before_refund") tx_body with
| Some(Dec _ _ _ tail)=>tail | _=>Skip end.
Definition gross_decl := Dec (strlit "used_before_refund") One gross_used gross_tail.









Import Qze4 Qze5 Qz67.






(** A returning transaction supplies the gas-row operands. A caller threading
    the two block counters need only identify their previous values here. *)
End Qz174.

Module Qz175.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzfc Qze0 Qzf7 Qz81 Qz173 Qz174 Qze7 Qz1 Qz3 Qz5 Qz4d Qzd4 Qz9e Qz157 Qzc Qz10.
Open Scope N_scope.
Definition transaction_prefix:=before_mark process_message_binding tx_body.
Example transaction_message_path:prefix_target process_message_binding [] tx_body=Some invoke_message.
Proof. reflexivity. Qed.
Example message_settlement_site:message_continuation=gross_decl.
Proof. reflexivity. Qed.




Lemma returned_bind_has_clock {F} key sh f args q (s t:state 64 F) ret :
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) -> clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate].
rewrite Z in E;discriminate.
Qed.
Lemma returned_continuation_reached {F} key sh f args q root (start s t:state 64 F) out vs body ls rt v z :
reached root start (DecCall key sh f args q) s ->
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return out),t) ->
extra.OPT_MMAP (eval s) args=Some vs -> lookup_code(code s) f vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->
reached root start q (set_var key v (set_locals(locals s) z)).
Proof.
intros R E Args Look Call;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R E) as
(vs' & b & l & r & val & mid & last & A & L & _ & Run & Cont & _).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-.
rewrite Call in Run;injection Run as <- <-;exact Cont.
Qed.
(** One evaluation fixes both the exact message grade and the two balances
    read from that message's returned record. *)
End Qz175.

Module Qz176.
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
Import Qz3 Qz5 Qz1 Qze9 Qz8c Qzed Qz54 Qz55 Qze0 Qz81 Qze3 Qzf7 Qzef Qzfb Qzd4 Qze6 Qz4d Qzee.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz67 Qza1 Qz175.
Import asm.
Import Qz5c Qzd0 Qz8f.
Definition access_need tail:=DecCall (strlit "need") One (strlit "add_sat") [fee_local "access_cost";RField 0 (fee_local "x")]
(Seq (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) tail).
Definition switch_access:=If (Cmp Equal (fee_local "warm") (panLang.Const(n2w 0)))
(panLang.Assign Local (strlit "access_cost") (panLang.Const(n2w 3000))) panLang.Skip.
Definition access_region tail:=Dec (strlit "access_cost") One (panLang.Const(n2w 100)) (Seq switch_access (access_need tail)).
Definition access_mark (p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "access_cost")|_=>false end.
Definition after_access p:=match find_binding (strlit "need") p with Some(DecCall _ _ _ _ (Seq _ tail))=>tail|_=>panLang.Skip end.











Definition access_debit {F} (p:prog 64) (origin paid next:state 64 F) out before after fee:Prop :=
exists (entry last:state 64 F) ev rv,
reached p origin (function_body guestFn_charge_gas) entry /\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) /\ gas_cell entry ev 64=panSem.Word before /\
has_word entry (strlit "amount") fee /\ evaluate(function_body guestFn_charge_gas,entry)=(Some(panSem.Return rv),paid) /\
gas_cell paid ev 64=panSem.Word after /\ w2n after+w2n fee=w2n before /\ 100<=w2n fee /\
memory_globals next=memory_globals paid /\ evaluate(after_access p,next)=(Some(panSem.Return out),last).
End Qz176.

Module Qz177.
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
Import Qz3 Qz5 Qz1 Qze9 Qz8c Qzed Qz82 Qz54 Qz55 Qze0 Qz81 Qzf7 Qzef Qzfb Qze7 Qz50 Qzd4 Qz16d Qze6 Qz4d Qz47 Qzee Qz68 Qz51.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf8 Qz67 Qzf9 Qza1 Qz2c Qzec.






Import asm.
Definition cancel_reservation :=
panLang.Store (gas_addr (strlit "ev") 184) (Op Sub [gas_load(strlit "ev") 184;RField 1 (loc "mcg")]).
Definition after_reserve p := match reserve_tail p with Seq _ q=>q|_=>panLang.Skip end.



Lemma subtraction_value {F} (s:state 64 F) x y v : eval s (Op Sub [x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ v=ValWord(a-b)%w.
Proof.
cbn [eval OPT_MMAP];destruct (eval s x) as [[[a]|xs|nm xs]|],(eval s y) as [[[b]|ys|nm' ys]|];try discriminate.
intros [= <-];exists a,b;auto.
Qed.
End Qz177.

Module Qz178.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz176 Qzf9 Qz177 Qzfc Qze0 Qzc Qz10 Qz81 Qz3 Qz5 Qz18 Qzc7 Qz80 Qzcf Qz106.
Open Scope N_scope.

Definition after_fee_mark (p:prog 64):=match p with
| Seq (If _ (Call _ f _) Skip) _=>bool_decide(f=strlit "warm_address")
| _=>false end.
Definition priced_access_prefix f:=before_mark after_fee_mark (function_body f).
Definition prefix_price f:=normal_quote (normal_lookup hash_precompile_table) (priced_access_prefix f).
Definition access_cut f:=let p:=function_body f in prefix_target after_fee_mark [] p=Some(after_access p).






Definition access_prefix_cap:=793210000270723822281.
End Qz178.

Module Qz179.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz81 Qze3 Qzf7 Qz8c Qz5 Qz3 Qz1 Qzd4 Qzf8 Qzf9 Qz176 Qz177 Qz55 Qz54.
Open Scope N_scope.

Definition gas_balance {F} (s:state 64 F) ev v:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\gas_cell s ev 64=panSem.Word v.






Fixpoint straight_gas (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| panLang.Skip=>true
| Seq a b|If _ a b=>straight_gas allow a && straight_gas allow b
| Call (Some(None,None)) f _=>allow f
| _=>false end.


Local Opaque evaluate guest_table.



Fixpoint prefix_gas (mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):bool:=
if mark p then true else match p with
| Dec _ _ _ q=>prefix_gas mark allow q
| Seq a b=>straight_gas allow a && prefix_gas mark allow b
| DecCall _ _ f _ q=>allow f && prefix_gas mark allow q
| _=>false end.



Import Qz82 Qzfb Qzed Qz42 Qz178 Qzef Qz67 Qz51 Qzf8 Qza1 Qze7.






Definition middle_calls (f:mlstring):bool:=existsb (fun x=>bool_decide (x=f))
(List.map strlit ["warm_address";"calculate_delegation_cost";"charge_gas";"ext_code_of"]).













Definition reservation_observed {F} f (next:state 64 F) out (before after fee:word 64):=
exists (site rest final:state 64 F) ev request child saved,
gas_balance next ev after /\ has_word site (strlit "gw") request /\
gas_cell rest ev 64=panSem.Word saved /\
FLOOKUP(locals rest)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\
evaluate(after_reserve(function_body f),rest)=(Some(panSem.Return out),final) /\
w2n fee+w2n saved+w2n child<=w2n before.
End Qz179.

Module Qz17a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qze1 ProtectedGlobal Qz179 Qz5 Qz3 Qz49 Qz16f Qz81 Qzf7 Qz8c Qz1.
Open Scope N_scope.

Fixpoint misses_words (protected dst:word 64) (ws:list(word_lab 64)):Prop:=
match ws with []=>True|_::rest=>protected<>dst /\ misses_words protected (dst+byte.bytes_in_word)%w rest end.
Lemma misses_words_sound protected dst ws dm m m':
misses_words protected dst ws ->mem_stores dst ws dm m=Some m' ->m' protected=m protected.
Proof.
revert dst m;induction ws as [|w ws IH];intros dst m Sep E;cbn [mem_stores] in E.
- injection E as <-;reflexivity.
- destruct Sep as [Here Tail];unfold mem_store in E;destruct(classical_dec _) in E;[|discriminate].
rewrite(IH _ _ Tail E),combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Definition table_writes_separate {F} root (start:state 64 F) addr:=
(forall e value s dst v,reached root start (Store e value) s ->eval s e=Some(ValWord dst) ->
eval s value=Some v ->misses_words addr dst (flatten v)) /\
(forall e value s dst,reached root start (StoreByte e value) s ->eval s e=Some(ValWord dst) ->addr<>byte_align dst).
Definition table_leaf (p:prog 64):=match p with StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Definition table_writes (_ _:exp 64):=true.
Local Opaque evaluate guest_table.
Lemma separated_stores {F} root (start:state 64 F) addr:table_writes_separate root start addr ->
(forall p,table_leaf p=true ->preserves_cell root start addr p) /\
(forall a e,table_writes a e=true ->preserves_cell root start addr (Store a e)).
Proof.
intros [Words Bytes];split.
- intros p Check;destruct p;cbn [table_leaf] in Check;try discriminate Check;
intros s t r R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;try solve [injection E as <- <-;reflexivity].
destruct(eval s e) as [[[dst]| | ]|] eqn:A;try solve [injection E as <- <-;reflexivity].
destruct(eval s e0) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
pose proof(Bytes _ _ _ _ R A) as Sep.
unfold mem_store_byte in E;destruct(memory s _) as [old];destruct(classical_dec _) in E;injection E as <- <-;[|reflexivity].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
- intros a e _ s t r R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[dst]| | ]|] eqn:A;try solve [injection E as <- <-;reflexivity].
destruct(eval s e) as [v|] eqn:V;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _) as [m|] eqn:P;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Words _ _ _ _ _ R A V) P).
Qed.
Fixpoint table_routine (depth:nat) (f:mlstring):bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>effect_body table_leaf table_writes (table_routine d) p|None=>false end end.
Lemma table_routine_sound {F} root (start:state 64 F) addr d:
code start=guest_table ->table_writes_separate root start addr ->cell_calls root start addr (table_routine d).
Proof.
intros Code Layout;destruct(separated_stores _ _ _ Layout) as [Leaf Words].
induction d as [|d IH];intros f vs p ls rt Safe L;cbn [table_routine] in Safe;
destruct(bool_decide(f=strlit "trap_with")) eqn:Trap.
1,3: apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite trap_lookup in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate];intros s t r R Run;rewrite(trap_memory _ _ _ Run);reflexivity.
- discriminate Safe.
- destruct(FLOOKUP guest_table f) as [[args [b sh]]|] eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(checked_effect_body _ _ _ Code _ _ _ IH Leaf Words _ Safe).
Qed.
End Qz17a.

Module Qz17b.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz16f.
Open Scope N_scope.

Fixpoint checked_writes (p:prog 64):bool:=match p with
| Store32 _ _=>false
| ExtCall _ _ _ _ (Const n)=>bool_decide(n=n2w 0)
| ExtCall _ _ _ _ _=>false
| Seq a b|If _ a b=>checked_writes a && checked_writes b
| While _ b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b)))) _ _=>checked_writes b
| _=>true end.
Definition checked_function (item:funname*(list(varname*shape)*(prog 64*shape))):=checked_writes (fst(snd(snd item))).
Example checked_guest_writes:List.forallb checked_function (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_fun_lookup name args p rt:FLOOKUP guest_table name=Some(args,(p,rt)) ->checked_writes p=true.
Proof.
unfold guest_table at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
pose proof checked_guest_writes as H;rewrite List.forallb_forall in H;exact(H _ L).
Qed.
Local Opaque guest_table evaluate.
Lemma checked_callee {F} (s:state 64 F) f args p ls sh:code s=guest_table ->entry_call s f args p ls sh ->checked_writes p=true.
Proof.
intros C (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[xs [b rt]]|] eqn:B;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(checked_fun_lookup _ _ _ _ B).
Qed.

Lemma child_decreases {F} p (s:state 64 F) q u:child_run p s q u ->eval_lt (q,u) (p,s).
Proof.
intro H;destruct H;unfold eval_lt;cbn [fst snd psize].
all:try match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as (? & _ & _ & ?) end.
all:try match goal with E:evaluate(_,_) = (_,_) |- _=>pose proof(evaluate_clock _ _ _ _ E) end.
all:cbn [set_var set_locals locals set_clock dec_clock clock] in *;try lia.
destruct(negb _);cbn [psize];lia.
Qed.

Lemma checked_child {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->checked_writes p=true ->checked_writes q=true.
Proof.
intros Step C Q;destruct Step;try exact Q;try solve [eapply checked_callee;eassumption].
all:cbn [checked_writes] in Q;apply Bool.andb_true_iff in Q as [A B];try assumption.
destruct(negb _);assumption.
Qed.

Lemma shared_read_memory {F} op vk k a:@keeps_memory F (ShMemLoad op vk k a).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(lookup_kvar vk k s) as [[[old]| | ]|];try solve[injection E as <- <-;reflexivity].
unfold sh_mem_load in E;repeat match type of E with context [match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;destruct vk;reflexivity.
Qed.

Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:table_writes_separate root start addr.
Lemma run_memory_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
clear IH.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
lazymatch type of Reach with reached _ _ ?cmd _=>exact(proj1 (separated_stores _ _ _ Layout) cmd eq_refl _ _ _ Reach E) end|
exact(proj2 (separated_stores _ _ _ Layout) _ _ eq_refl _ _ _ Reach E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact D.
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
End Footprint.

Lemma reached_checked {F} root (start:state 64 F) p s:
code start=guest_table ->checked_writes root=true ->reached root start p s ->checked_writes p=true.
Proof.
intros C Q Path;induction Path;[exact Q|exact(checked_child _ _ _ _ H (path_code _ _ C _ _ Path) IHPath)].
Qed.

Theorem reached_memory_cell {F} root (start:state 64 F) addr p s:
code start=guest_table ->checked_writes root=true ->table_writes_separate root start addr ->
reached root start p s ->memory s addr=memory start addr.
Proof.
intros C Q L Path;induction Path;[reflexivity|].
rewrite <-IHPath;pose proof(reached_checked _ _ _ _ C Q Path) as Safe.
destruct H;try reflexivity.
- exact(run_memory_cell _ _ _ C L (p,s) (reached_child _ _ _ _ _ _ Path (seq_left_run _ _ _)) (proj1(proj1(Bool.andb_true_iff _ _) Safe)) _ _ H).
- exact(run_memory_cell _ _ _ C L (p,dec_clock s) (reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ H H0 H1)) Safe _ _ H2).
- pose proof(reached_child _ _ _ _ _ _ Path (called_run _ _ _ _ _ _ _ H)) as Call.
exact(run_memory_cell _ _ _ C L (_,_) Call (checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ Path) H) _ _ H0).
- pose proof(reached_child _ _ _ _ _ _ Path (bound_run _ _ _ _ _ _ _ _ _ H)) as Call.
exact(run_memory_cell _ _ _ C L (_,_) Call (checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ Path) H) _ _ H0).
Qed.
End Qz17b.

Module Qz17c.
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


Section ClosedGlobal.
Variable key:mlstring.
Variable allow:funname->bool.
Definition destination_ok (dst:option(varkind*varname)):=match dst with
|Some(Global,k)=>bool_decide(k<>key)|_=>true end.
Fixpoint keeps_key (p:prog 64):bool:=match p with
| Seq a b|If _ a b=>keeps_key a && keeps_key b
| While _ b|Dec _ _ _ b=>keeps_key b
| DecCall _ _ f _ b=>allow f && keeps_key b
| Call kind f _=>allow f && match kind with
|Some(dst,h)=>destination_ok dst && match h with Some(_,(_,b))=>keeps_key b|None=>true end
|None=>true end
| Primitive _ _ _|ShMemLoad _ Local _ _=>true
| _=>elementary_global_frame key p end.
Definition entry_ok (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allow(fst item)) || keeps_key(fst(snd(snd item))).
Lemma lookup_entry_ok fs f xs b rt:
List.forallb entry_ok fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(xs,(b,rt)) ->allow f=true ->keeps_key b=true.
Proof.
intros T B A;rewrite FLOOKUP_FUPDATE_LIST in B;destruct(ALOOKUP _ _) as [v|] eqn:H;[|discriminate B].
injection B as ->;apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite List.forallb_forall in T;specialize(T _ H);unfold entry_ok in T;cbn [fst snd] in T;rewrite A in T;exact T.
Qed.
Lemma lookup_guest_entry f xs b rt:
List.forallb entry_ok (functions guestAst)=true ->FLOOKUP guest_table f=Some(xs,(b,rt)) ->allow f=true ->keeps_key b=true.
Proof. exact(lookup_entry_ok (functions guestAst) f xs b rt). Qed.
Local Opaque guestAst guest_table.
Hypothesis closed:List.forallb entry_ok(functions guestAst)=true.
Lemma allowed_callee {F} (s:state 64 F) f args p ls sh:
code s=guest_table ->entry_call s f args p ls sh ->allow f=true ->keeps_key p=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[xs [b rt]]|] eqn:B;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(lookup_guest_entry f xs b rt closed B A).
Qed.
Local Opaque guest_table evaluate.
Lemma child_keeps_key {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->keeps_key p=true ->keeps_key q=true.
Proof.
intros Step C Q;destruct Step;try exact Q;cbn [keeps_key] in Q;apply Bool.andb_true_iff in Q as [A B];try assumption;try solve[eapply allowed_callee;eassumption].
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.
Lemma run_keeps_key {F} (x:prog 64*state 64 F): code(snd x)=guest_table ->keeps_key(fst x)=true ->
forall r t,evaluate x=(r,t) -> FLOOKUP(globals t)key=FLOOKUP(globals(snd x))key.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q r t E.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) -> FLOOKUP(globals v)key=FLOOKUP(globals u)key).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root p st) Step)) (child_keeps_key _ _ _ _ Step Cs Q)). }
clear IH;destruct p;try solve [exact(elementary_globals key _ Q _ _ _ Cs E)|discriminate Q].
all:try lazymatch type of E with evaluate(ShMemLoad ?op ?vk ?k ?a,_)=_=>destruct vk;[rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval st a) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity];
destruct(lookup_kvar Local k st) as [[[old]| | ]|];try solve[injection E as <- <-;reflexivity];
unfold sh_mem_load in E;repeat match type of E with context [match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;reflexivity|discriminate Q] end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [destruct(OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;try exact D.
destruct k;[exact D|]. cbn [keeps_key destination_ok] in Q;apply Bool.andb_true_iff in Q as [_ H];apply Bool.andb_true_iff in H as [Ne _];apply bool_decide_spec in Ne.
cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|Diff];try exact D;exfalso;apply Ne;first [exact Eq|symmetry;exact Eq].
+ destruct o as [[dst [[label [binding body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
Theorem reached_keeps_key {F} root (start:state 64 F) p s:
code start=guest_table ->keeps_key root=true ->reached root start p s ->
keeps_key p=true /\ FLOOKUP(globals s)key=FLOOKUP(globals start)key.
Proof.
intros C Good Path;induction Path;[auto|].
destruct IHPath as [Safe At];pose proof(path_code _ _ C _ _ Path) as Cs.
split;[exact(child_keeps_key _ _ _ _ H Cs Safe)|rewrite <-At].
destruct H;try reflexivity.
- exact(run_keeps_key (p,s) Cs (proj1(proj1(Bool.andb_true_iff _ _) Safe)) _ _ H).
- exact(run_keeps_key (p,dec_clock s) Cs Safe _ _ H2).
- pose proof(child_keeps_key _ _ _ _ (called_run _ _ _ _ _ _ _ H) Cs Safe) as B.
exact(run_keeps_key (_,set_locals ls(dec_clock s)) Cs B _ _ H0).
- pose proof(child_keeps_key _ _ _ _ (bound_run _ _ _ _ _ _ _ _ _ H) Cs Safe) as B.
exact(run_keeps_key (_,set_locals ls(dec_clock s)) Cs B _ _ H0).
Qed.
End ClosedGlobal.
End Qz17c.

Module Qz17d.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition local_offset_expr key k:exp 64 :=
if k=?0 then Var Local key else Op Add [Var Local key;Const(n2w k)].
Lemma local_offset_value {F} (s:state 64 F) key k p:
has_word s key p -> eval s (local_offset_expr key k)=Some(ValWord(p+n2w k)%w).
Proof.
intros P;unfold local_offset_expr;destruct (N.eqb_spec k 0) as [->|_].
- rewrite (proj1 WORD_ADD_0);exact P.
- cbn [eval extra.OPT_MMAP];rewrite P;change (Some(ValWord(p+(n2w k+n2w 0))%w)=Some(ValWord(p+n2w k)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition writes_in {F} (s t:state 64 F) base size:=
globals t=globals s /\ unchanged_around_bytes s t base size.
Lemma byte_then_return {F} (s t:state 64 F) key off p dst value tail ret base size:
dst=local_offset_expr key off -> has_word s key p -> w2n p+off<dimword 64 ->
base<=w2n p+off<base+size ->
(forall u:state 64 F,has_word u key p -> evaluate(tail,u)=(Some(panSem.Return ret),t) ->
writes_in u t base size) ->
evaluate(Seq(StoreByte dst value)tail,s)=(Some(panSem.Return ret),t) ->
writes_in s t base size.
Proof.
intros -> P Fit In IH E.
destruct (seq_return_after _ _ _ _ _ (fun a b v R=>byte_assign_exit (StoreByte (local_offset_expr key off) value) eq_refl a b _ R) E) as (u & Write & End).
assert (R:base<=w2n(p+n2w off)%w<base+size) by (rewrite frame_slot_offset by lia;exact In).
destruct (byte_write_range _ _ s u _ _ _ (local_offset_value _ _ _ _ P) R Write) as (L & G & Outside).
assert (Pu:has_word u key p) by (unfold has_word;rewrite L;exact P).
destruct (IH u Pu End) as (Gt & Ot);split;[congruence|intros a A;rewrite Ot by exact A;exact (Outside a A)].
Qed.
Lemma return_writes_in {F} (s t:state 64 F) e ret base size:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) -> writes_in s t base size.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);try discriminate;destruct (_<=?_);try discriminate.
intros [= <- <-];split;[reflexivity|intros a A;reflexivity].
Qed.
Lemma st_be32_writes {F} (s t:state 64 F) p ret base size:
has_word s (strlit "p") p -> w2n p+4<=dimword 64 ->
base<=w2n p -> w2n p+4<=base+size ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return ret),t) -> writes_in s t base size.
Proof.
intros P Fit Lo Hi;unfold function_body;cbn [guestFn_st_be32 body].
eapply (byte_then_return _ _ _ 0 _ _ _ _ _ _ _ eq_refl P);[lia|lia|intros u P1].
eapply (byte_then_return _ _ _ 1 _ _ _ _ _ _ _ eq_refl P1);[lia|lia|intros v P2].
eapply (byte_then_return _ _ _ 2 _ _ _ _ _ _ _ eq_refl P2);[lia|lia|intros w P3].
eapply (byte_then_return _ _ _ 3 _ _ _ _ _ _ _ eq_refl P3);[lia|lia|intros z P4].
apply return_writes_in.
Qed.

Import Qz54 Qz14b Qz9e Qzf0.
Lemma bswap64_frame {F}:@preserves_frame F (function_body guestFn_bswap64).
Proof.
assert (Env:@observed_env F _ (fun s=>s) (fun _=>false)) by (intros f Bad;discriminate Bad).
exact (@read_only_observation F _ (fun s=>s) (fun _=>false) Env (function_body guestFn_bswap64) eq_refl).
Qed.
Lemma bswap64_word {F} (s t:state 64 F) ret:
evaluate(function_body guestFn_bswap64,s)=(Some(panSem.Return ret),t) -> exists w,ret=ValWord w.
Proof.
intro Run;do 2 (lazymatch type of Run with evaluate(?p,_) = _ =>
let E:=fresh in pose proof Run as E;cbv [function_body guestFn_bswap64 body] in E;
lazymatch type of E with evaluate(Seq ?a _,_)=_ =>
destruct (seq_return_after _ _ _ _ _ (fun st en v H=>falls_through_sound a eq_refl st en _ H) E) as (? & _ & Run');clear E Run;rename Run' into Run end end).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _) as [v|] eqn:V;try discriminate Run.
destruct (_<=?_);try discriminate Run;injection Run as <- _;exact(op_returns_word _ _ _ _ V).
Qed.

Lemma call_store_range {F} f body (s t:state 64 F) dst value tail ret p base size:
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
code s=guest_table -> eval s dst=Some(ValWord p) ->
(forall (u z:state 64 F) rv,code u=guest_table -> has_word u (strlit "p") p ->
evaluate(body,u)=(Some(panSem.Return rv),z) -> writes_in u z base size) ->
evaluate(Seq (Call(Some(None,None))f [dst;value]) tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ code u=guest_table /\ writes_in s u base size /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Fn Code D Price E.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & Args & L & Call & Run).
cbn [extra.OPT_MMAP] in Args;rewrite D in Args;destruct (eval s value);try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Price entry z rv Code eq_refl Call) as Effect end.
exists (set_locals(locals s) z);split;[reflexivity|split;[|split;[exact Effect|exact Run]]].
change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Call);exact Code.
Qed.
Lemma writes_in_trans {F} (s u t:state 64 F) base size:
writes_in s u base size -> writes_in u t base size -> writes_in s t base size.
Proof. intros (G & U) (G' & T);split;[congruence|intros a R;rewrite T by exact R;exact(U a R)]. Qed.
Lemma store32_lookup:FLOOKUP guest_table(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Definition aligned_store64:prog 64:=DecCall (strlit "w") One (strlit "bswap64") [Var Local(strlit "v")]
(Seq (Store (Var Local(strlit "p")) (Var Local(strlit "w"))) (panLang.Return(Const(n2w 0)))).
Lemma aligned_store64_writes {F} (s t:state 64 F) p ret base size:
code s=guest_table -> has_word s (strlit "p") p -> base<=w2n p -> w2n p+8<=base+size ->
evaluate(aligned_store64,s)=(Some(panSem.Return ret),t) -> writes_in s t base size.
Proof.
intros Code P Lo Hi E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & sh & rv & z & u & _ & L & Call & Run & ->).
assert (Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct (bswap64_word _ _ _ Call) as (w & ->).
pose proof(bswap64_frame (set_locals ls (dec_clock s)) _ _ Code Call) as Frame.
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Write & End).
lazymatch type of Write with evaluate(_,?st)=_=>set (st0:=st) in * end.
assert (Base:has_word st0 (strlit "p") p) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert (Val:has_word st0 (strlit "w") w) by apply bind_same.
destruct (stored_word st0 v (Var Local(strlit "p")) (Var Local(strlit "w")) p w Base Val Write) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Write) as (_ & G).
destruct (return_writes_in _ _ _ _ base size End) as (Gu & Ou).
assert (Gz:globals z=globals s) by exact (f_equal (@globals 64 F) Frame).
assert (Mz:memory z=memory s) by exact (f_equal (@memory 64 F) Frame).
split;[change (globals u=globals s);change (globals v=globals z) in G;congruence|].
intros a A;change (memory u a=memory s a);rewrite Ou by exact A;rewrite Other by (intro Eq;subst a;lia).
change (memory z a=memory s a);rewrite Mz;reflexivity.
Qed.

Lemma return_binding_exits {F} key sh f es a b v (s t:state 64 F):
evaluate(DecCall key sh f es (Seq (Store a b) (panLang.Return v)),s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (extra.OPT_MMAP _ _);try discriminate;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|];try discriminate;destruct (clock s=?0);try discriminate.
rewrite fix_clock_evaluate;destruct (evaluate(pc,_)) as [[r|] z];[destruct r|];try discriminate.
destruct (_ && _)%bool;try discriminate;rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate(Store a b,_)) as [[r|] z'];try discriminate.
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];destruct (eval _ _);try discriminate;destruct (_<=?_);discriminate.
Qed.
Lemma st_be64_writes {F} (s t:state 64 F) p ret base size:
code s=guest_table -> has_word s (strlit "p") p -> w2n p+8<=dimword 64 ->
base<=w2n p -> w2n p+8<=base+size ->
evaluate(function_body guestFn_st_be64,s)=(Some(panSem.Return ret),t) -> writes_in s t base size.
Proof.
intros Code P Fit Lo Hi Run.
cbv [function_body guestFn_st_be64 body] in Run;fold aligned_store64 in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run.
lazymatch type of Run with context [eval s ?g]=>destruct (eval s g) as [[[v]| | ]|] in Run end;try discriminate Run.
destruct (negb _) in Run.
- destruct (evaluate(aligned_store64,s)) as [[r|] z] eqn:Aligned in Run.
+ injection Run as -> ->;exact (aligned_store64_writes _ _ _ _ _ _ Code P Lo Hi Aligned).
+ exfalso;exact (return_binding_exits _ _ _ _ _ _ _ _ _ Aligned).
- rewrite (evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run.
destruct (call_store_range _ _ s t (Var Local(strlit "p")) _ _ _ p base size store32_lookup Code P
(fun u z rv _ Pu B=>st_be32_writes u z p rv base size Pu ltac:(lia) Lo ltac:(lia) B) Run)
as (u & Lu & Cu & W & Tail).
assert (Pu:has_word u (strlit "p") p) by (unfold has_word;rewrite Lu;exact P).
pose proof(local_offset_value u (strlit "p") 4 p Pu) as A.
assert (Off:w2n(p+n2w 4)%w=w2n p+4) by (apply frame_slot_offset;lia).
destruct (call_store_range _ _ _ _ _ _ _ _ (p+n2w 4)%w base size store32_lookup Cu A
(fun v z rv _ Pv B=>st_be32_writes v z _ rv base size Pv ltac:(lia) ltac:(lia) ltac:(lia) B) Tail)
as (v' & _ & _ & V & End).
exact (writes_in_trans _ _ _ _ _ W (writes_in_trans _ _ _ _ _ V (return_writes_in _ _ _ _ _ _ End))).
Qed.
End Qz17d.

Module Qz17e.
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
Lemma finish_unused_header {F} (s t:state 64 F) tab next cap stride ret :
has_word s (strlit "t") tab -> node_header s tab (n2w 0) next cap stride ->
evaluate(node_finish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ node_header t tab (n2w 0) (next+n2w 1)%w cap stride.
Proof.
intros T Head Run;pose proof (proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct (Head 64 next (or_intror(or_introl eq_refl))) as (Dn & N).
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Writes & ->).
change (eval s (table_arg 64)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn N) in Read;injection Read as <-.
set (pre:=set_var (strlit "n") (ValWord next) s) in *.
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Np:has_word pre (strlit "n") next) by apply bind_same.
destruct (return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 64) Tp) (increment_eval _ _ _ (n2w 1) Np) Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L,Np in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|intros off w Case];change (memaddrs z (tab+n2w off)%w /\ memory z (tab+n2w off)%w=panSem.Word w).
change (memaddrs z=memaddrs s) in Dom;rewrite Dom.
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:try (split;[exact Dn|exact Slot]).
all:rewrite Other by (intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);apply Head;auto.
Qed.
Definition next_capacity (next:word 64) cap:=if cap<?w2n next then 2*cap else cap.

Lemma prepare_unused_header {F} (s t:state 64 F) tab heap next cap stride :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "next") next ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(If grow_node_test grow_call panLang.Skip,s)=(None,t) ->
has_word t (strlit "t") tab /\ node_header t tab (n2w 0) next (next_capacity next cap) stride.
Proof.
intros Code T N Head Hp Low Lim Small Fit Large Run.
destruct (Head _ _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head _ _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (Test:eval s grow_node_test=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at s tab 80 _ T Dc C),N;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite Test in Run.
unfold next_capacity;destruct (cap<?w2n next).
2:{ change (evaluate(panLang.Skip,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;injection Run as <-;auto. }
change (evaluate(grow_call,s)=(None,t)) in Run.
assert (G:growth_header s tab heap cap stride) by (unfold growth_header;auto).
pose proof (fun field Which=>grow_call_header s t tab heap cap stride field Which Code T G Low Lim Fit Large Run) as Post.
split;[unfold has_word;rewrite (proj1(discard_done _ _ _ _ Run));exact T|].
intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:split;[rewrite (proj1(evaluate_invariants _ _ _ _ Run));first [exact Dc|exact Ds|exact (proj1 (Head 72 _ (or_introl eq_refl)))|exact (proj1 (Head 64 _ (or_intror(or_introl eq_refl))))]|].
all:unfold growth_header_post in Post;rewrite Post by auto;try reflexivity;first [exact S|exact (proj2 (Head 72 _ (or_introl eq_refl)))|exact (proj2 (Head 64 _ (or_intror(or_introl eq_refl))))].
Qed.
Theorem unused_allocation_header {F} (s t:state 64 F) tab heap next cap stride ret :
code s=guest_table -> has_word s (strlit "t") tab ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ node_header t tab (n2w 0) (next+n2w 1)%w (next_capacity next cap) stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run.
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
destruct (prepare_unused_header two u tab heap next cap stride Code T2 (bind_same _ _ _) Head Hp Low Lim Small Fit Large Guard) as (Tu & Hu).
exact (finish_unused_header u finish tab next (next_capacity next cap) stride ret Tu Hu End).
Qed.
End Qz17e.

Module Qz17f.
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




Import Qz157 Qz34.
Definition existing_key_address:exp 64:=Op Add[Var Local(strlit "keys");Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]].
Definition first_difference_call tail:=DecCall (strlit "d") One (strlit "htab_first_diff")
[Var Local(strlit "key");existing_key_address;Var Local(strlit "klen")] tail.
End Qz17f.
