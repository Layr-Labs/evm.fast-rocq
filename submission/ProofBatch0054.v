From Candidate Require Import ProofBatch0006 ProofBatch0001 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0007 ProofBatch0002 ProofBatch0010 ProofBatch0009 ProofBatch0011 ProofBatch0037 ProofBatch0008 ProofBatch0043 ProofBatch0020 ProofBatch0029 ProofBatch0012 ProofBatch0053 ProofBatch0028 ProofBatch0046 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0038 ProofBatch0023 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0035 ProofBatch0004 ProofBatch0013 ProofBatch0024 ProofBatch0033 ProofBatch0045 ProofBatch0042 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0021 ProofBatch0022 ProofBatch0014 ProofBatch0044 ProofBatch0026 ProofBatch0025 ProofBatch0041 ProofBatch0034 ProofBatch0019 ProofBatch0048 ProofBatch0031.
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
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qzd80.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qzd7f Qz15a.
Lemma read_valid_lookup_field {F} (s:state 64 F) nodes i off w:
valid_field s nodes i off w ->lookup_word(memory s)nodes i off=w.
Proof. intros [H _];unfold lookup_word,node_link in *;rewrite H;reflexivity. Qed.
Theorem ordered_lookup_covered {F} (s:state 64 F) nodes bits live tag (accept:word 64->Prop):
ordered_nodes s nodes bits live tag ->
(forall i,live i ->tag i=bits ->accept i) ->
forall depth i,live i ->w2n bits-w2n(tag i)<=N.of_nat depth ->
covered_lookup_leaves depth (memory s) nodes bits accept i.
Proof.
intros Ordered Pay;induction depth as[|d IH];intros i L Room;
destruct(Ordered i L) as(T & Le & Branch);cbn [covered_lookup_leaves];
destruct(bool_decide(i=n2w 0));try exact I;
rewrite(read_valid_lookup_field _ _ _ _ _ T);
destruct(bool_decide(tag i=bits)) eqn:E;try solve[exact (Pay i L (proj1 (bool_decide_spec _) E))].
all:assert(D:tag i<>bits) by(intro Eq;assert(bool_decide(tag i=bits)=true) by(apply bool_decide_spec;exact Eq);congruence).
all:destruct(Branch D) as(l & h & A & B & LL & HH & U & V).
- destruct(Ordered l LL) as(_ & Bound & _);lia.
- rewrite(read_valid_lookup_field _ _ _ _ _ A),(read_valid_lookup_field _ _ _ _ _ B);
split;apply IH;auto;lia.
Qed.
End Qzd80.

Module Qzd81.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Lemma covered_boolean_lookup depth m nodes bits test i:
covered_lookup_leaves depth m nodes bits (fun leaf=>test leaf=true) i ->
check_lookup_tree depth m nodes bits test i=true.
Proof.
revert i;induction depth as[|d IH];intro i;cbn [covered_lookup_leaves check_lookup_tree];
destruct(bool_decide(i=n2w 0));try reflexivity;destruct(bool_decide(lookup_word m nodes i 24=bits));try tauto.
intros[A B];apply Bool.andb_true_iff;auto.
Qed.
Theorem indexed_successful_delete {F}(s t:state 64 F)tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf /\tag leaf=(bytes*n2w 8)%w /\leaf<>n2w 0 /\memory t=selected_delete(memory s)tab leaf.
Proof.
intros T C Table Run;destruct(selected_lookup_memory s t tab C Table Run) as(u & v & leaf & Tab & Frame & NZ & Find & Effect).
assert(M:memory u=memory s) by exact(f_equal (@memory 64 F) Frame).
pose proof T as(_ & _ & [_ Bytes] & _ & [_ Nodes] & _ & [_ Root] & (Ord & Live & _) & _).
set(bits:=(bytes*n2w 8)%w).
set(test:=fun i:word 64=>if classical_dec(live i /\tag i=bits) then true else false).
assert(Chk:check_table_leaves (N.to_nat(w2n bits))(memory u)tab test=true).
{ rewrite M;unfold check_table_leaves,load_table;unfold gas_cell in Bytes,Nodes,Root;rewrite Bytes,Nodes,Root.
apply covered_boolean_lookup;eapply(ordered_lookup_covered s nodes bits live tag (fun leaf=>test leaf=true) Ord);[|exact Live|lia].
intros i L H;unfold test;destruct(classical_dec _);tauto. }
destruct(checked_table_lookup u v tab _ _ test Tab Chk Find) as(i & V & [Z|Test]);injection V as <-;[contradiction|].
unfold test in Test;destruct(classical_dec(live leaf /\tag leaf=bits)) as[[L T']|Bad];[exists leaf;auto|discriminate].
Qed.
Theorem indexed_guest_delete_frame {F}(s t:state 64 F) tab nodes order root bytes current cap live tag (p:heap_assertion):
indexed_rollback_table s tab nodes order root bytes current cap live tag ->0<w2n current ->
code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
disjoint_cells(cells p)(journal_cell tab nodes order cap) ->holds p(memory s) ->holds p(memory t).
Proof.
intros T Positive Code Tab Run Sep H;destruct(indexed_successful_delete _ _ _ _ _ _ _ _ _ _ _ T Code Tab Run) as(i & L & Leaf & _ & ->).
exact(indexed_delete_frame s tab nodes order root bytes current cap live tag i p T L Leaf Positive Sep H).
Qed.
End Qzd81.

Module Qzd82.
Import Qzd62.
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
Theorem active_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Run.
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n heap_limit)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Theorem active_tx_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->
gas_cell s tx(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. exact(active_record_set s t bs pl rows n bo arr tx log builder false row tab key value ret). Qed.
End Qzd82.

Module Qzd83.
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
Import Qz2a0 Qz1 Qz159 Qz17e Qz15f Qz17 Qz63 Qz7e Qz50 Qzc2c Qz5 Qz93 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition journal_key_copy_call:=copy_call(Var Local(strlit "kc"))(Var Local(strlit "key"))(Var Local(strlit "klen")).
Definition copied_key_before record_tail:=DecCall(strlit "kc")One(strlit "alloc")[Var Local(strlit "klen")](Seq journal_key_copy_call record_tail).
Lemma copied_key_continuation_frame {F} record_tail root(start s t:state 64 F)hp bytes ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "klen")bytes ->
reached root start (copied_key_before record_tail) s ->evaluate(copied_key_before record_tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start record_tail z /\evaluate(record_tail,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\locals z=locals s |+(strlit "kc",ValWord hp) /\
(globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes)) /\forall a,w2n a+8<=w2n hp \/w2n hp+w2n bytes<=w2n a ->memory z a=memory s a) /\memaddrs z=memaddrs s /\be z=be s /\
w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit.
Proof.
intros M Hp Fit Size At Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & fin & Args & L & Enter & Alloc & Next & Body & Frame & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "klen")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st mid bytes v(proj1 M) eq_refl Alloc) as(base & Ptr & Room & Limit & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
change(evaluate(Seq journal_key_copy_call record_tail,en)=(Some(panSem.Return ret),fin))in Body.
destruct(returning_sequence journal_key_copy_call record_tail en fin ret eq_refl Body)as(z & Copy & Tail).
assert(Dst:has_word en(strlit "kc")hp)by(apply bind_same).
assert(N:has_word en(strlit "klen")bytes)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Size).
assert(C:code en=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
destruct(Qz15f.copy_call_range en z (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen")) hp (w2n bytes) C Dst ltac:(rewrite n2w_w2n;exact N)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Lz & W).
assert(Gz:globals z=globals en)by(exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl en z _ C Copy)).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dm & _ & Bm & _);destruct(evaluate_invariants _ _ _ _ Copy)as(Dz & _ & Bz & _).
exists z,fin;split;[eapply reached_child;[exact Next|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Frame|split;[exact Cl|split;[exact Lz|]]]]].
split;[split;[rewrite Gz;exact G|intros a Outside;rewrite(W a Outside);change(memory mid a=memory s a);now rewrite Mem]|split;[rewrite Dz;exact Dm|split;[rewrite Bz;exact Bm|auto]]].
Qed.
End Qzd83.

Module Qzd84.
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
Section ReturningInvariant.
Context {F}(start:state 64 F) (lower:N)(output:state 64 F->Prop).
Local Abbreviation root:=Qz1d.entry_call.
Hypothesis same_data:forall (s t:state 64 F),memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->output s ->output t.


Lemma inv_frame (s t:state 64 F):state_frame t=state_frame s ->output s ->output t.
Proof. intros E H;apply(same_data s t);try exact H;[exact(f_equal memory E)|exact(f_equal globals E)|exact(f_equal memaddrs E)|exact(f_equal be E)]. Qed.










End ReturningInvariant.
End Qzd84.

Module Qzd85.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz7e Qz19d Qz1d Qz46c Qz349 Qz5f2 Qz5f3 Qz5f4 Qz9d7 Qz34b Qzdb Qz633.
Import Qz9d8 Qz5f5 Qz5fa Qz3a5 Qz3e Qz1a2.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Import Qz639 Qz5f5 Qz5f4 Qz34b Qz3e.
Import Qz9d8 Qz9da Qz9d9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz50 Qz4d1 Qz9db Qz196 Qz46.
Import extra.
Example actual_system_out_bind:system_out_bind=system_route /\system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. split;reflexivity. Qed.
Theorem system_incorporation_message {F}(start before:state 64 F) out:
code start=guest_table ->reached Qz1d.entry_call start system_incorporate_then_mark before ->has_word before(strlit "out")out ->
exists caller entry returned msg,
reached Qz1d.entry_call start system_route caller /\has_word caller(strlit "m")msg /\
reached Qz1d.entry_call start message_wrapper entry /\has_word entry(strlit "msg")msg /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
state_frame entry=state_frame caller /\memory before=memory returned /\clock before=clock returned /\clock entry<clock caller.
Proof.
intros C P0 Out;destruct system_output_ancestry as(_ & SeqC & Bind).
destruct(recover_sole_parent _ _ _ _ _ SeqC C P0 eq_refl)as(cont & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ Bind C P1 eq_refl)as(call & P2 & X2).
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1) as [[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
rewrite(proj2 actual_system_out_bind)in X2.
pose proof(path_code _ _ C _ _ P2)as Cc.
destruct(binding_child_cases _ _ _ _ _ _ _ _ X2)as[(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
{ destruct Entry as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl L)as Eq;exact(False_rect _ (system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl Look)as ->.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "m"))as[v|]eqn:M in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite Cc,output_wrapper_decl in Look;destruct(_ && _)%bool eqn:Ok in Look;[injection Look as Loc Shape|discriminate Look].
apply andb_true_iff in Ok as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' b b' Eq Rem];subst.
destruct(shaped_one v (eq_sym Eq))as[msg ->].
unfold has_word in Out;cbn [set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as <-.
lazymatch type of Exec with evaluate(_,?st)=_=>exists call,st,returned,msg end.
split;[rewrite <-(proj1 actual_system_out_bind);exact P2|split;[exact M|split]].
- rewrite(proj2 actual_system_out_bind)in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
- repeat split;try reflexivity;try exact Exec;cbn[set_locals clock dec_clock set_clock];lia.
Qed.
End Qzd85.

Module Qzd86.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import Qz31c Qz4dc Qz9ba Qz9be Qz9c0 Qz9bc Qz9b6 Qz4bf Qz9c1 Qz60f Qz5f2 Qz743 Qz1a3 Qz2ff Qz516.
Theorem system_message_target {F}(start last:state 64 F) msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_route last ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists ptr,sourceBase<=w2n ptr /\allocated_region last msg /\gas_cell last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(reached_system_first_read_target start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(system_target_origin start sys ptr C Root Target)as(key & Member & Actual).
destruct(system_static_target start sys key Map0 B Root Member)as(other & G & Low & Floor);rewrite Actual in G;injection G as <-.
assert(Last:has_word last(strlit "target")ptr).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ C _ _ Root) Route);exact Target. }
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_target_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists ptr;auto.
Qed.
End Qzd86.

Module Qzd87.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qz4d6 Qz4da Qze6 Qz321.
Lemma caller_follows_spine {F} mark goal(u:state 64 F)p s:
caller_path mark goal u p s ->follows_route(spine_route mark p)p s goal u.
Proof.
intro Path;induction Path.
- destruct goal;cbn[spine_route];rewrite H;split;reflexivity.
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply dec_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply seq_right_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply continuation_run;eassumption|exact IHPath]].
Qed.
Local Opaque route_site evaluate guestAst guest_table.
Lemma output_prefix_target {F}(s t:state 64 F) q msg ptr:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=panSem.Word ptr ->
follows_route out_path route_body s q t ->q=route_site /\has_word t(strlit "msg")msg /\gas_cell t msg 24=panSem.Word ptr /\
exists out,has_word t(strlit "out")out /\w2n out+96<=w2n heap_limit.
Proof.
intros C Msg (hp & fp & sp & P & O & End) Gas H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz7e.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[reflexivity|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+ split.
* unfold gas_cell in Gas|-*;cbn [set_var set_locals memory];rewrite Clean.
-- cbn[set_var set_locals memory]in *;rewrite Mem;exact Gas.
-- left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* exists hp;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(w2n hp+96<=scratchStart);unfold ordered_arenas in Order;lia.
Qed.
End Qzd87.

Module Qzd88.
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
Import Qz6d6 Qz39b Qz638 Qz1d Qz5d5 Qz2f0 Qz22 Qz63c Qz63b.
Import SourceSemantics Parameters.
Import alignment.
Import Qz4d0 Qz50 Qz19d Qz162 Qz4cb Qz437 Qz39b.
Import ffi.
Import Qz4d2 Qz4be Qz4d1 Qz9d3 Qzd87 Qz4d6 Qz4d5 Qz4da Qz34b.
Definition message_target_load:exp 64:=panLang.Load One(Op Add [Var Local(strlit "msg");Const(n2w 24)]).
Lemma system_guard_on_return {F}(s t:state 64 F) msg ptr ret:
has_word s(strlit "msg")msg ->gas_cell s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(route_site,s)=(Some(panSem.Return ret),t) ->eval s route_guard=Some(ValWord(n2w 0)).
Proof.
intros Msg Cell Low Run;rewrite(proj2 wrapper_route),evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
set(sel:=If route_guard create_branch process_call) in Run.
assert(G:exists w,eval s route_guard=Some(ValWord w))by(unfold sel in Run;rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body] in Run;destruct(eval s route_guard)as[[[w]| |]|]eqn:R;try discriminate Run;exists w;reflexivity).
destruct G as(w & G);rewrite G;enough(w=n2w 0)by congruence.
change(eval s(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as <-;rewrite Cell in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Theorem ordinary_target_packet {F}(s t:state 64 F) msg ptr out:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord out)),t) ->
(forall en mid frame,reached message_wrapper s process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->clock t<=clock mid ->returned_frame_marks mid frame) ->
returned_packet t out.
Proof.
intros C Msg Region Cell Bound Run Child.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)as(route & last & Path & Visit & _ & R).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route) in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & base & Out & Fit).
destruct(ordinary_route_marks route last _ (path_code _ _ C _ _ Visit) (system_guard_on_return route last msg ptr _ Arg Read Bound R) R)
as(en & mid & base' & frame & Out' & Sub & Call & Fields);unfold has_word in Out,Out';rewrite Out in Out';injection Out' as <-.
pose proof(reached_trans _ _ _ _ _ _ Visit Sub)as RR;pose proof(inner_exit_after_outer _ _ _ _ RR)as Time;rewrite Run,Call in Time.
destruct(Child en mid frame RR Call Time)as(Low & End & sp & fp & X & Y & Top & Al & Safe).
destruct(Fields sp fp X Y (separate_message_fields _ _ Fit Low End) Al Safe)as(E & S & published & Fm & Ordered);injection E as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ R)as(fin & Entire & Memory);rewrite Run in Entire;injection Entire as <-.
exists sp,published;split;[|auto];lazymatch goal with |- holds(saved_arena_packet ?b _ _) _=>apply(proj2(saved_arena_packet_exact t b sp published ltac:(pose proof(w2n_lt heap_limit);lia)))end.
unfold gas_cell in *;pose proof(f_equal fst Memory)as Same;change(memory t=memory last)in Same;rewrite Same;auto.
Qed.
End Qzd88.

Module Qzd89.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9e0 Qz9df Qz46 Qze5 Qzdb Qz39b Qz5 Qz3 Qz2a3 Qz390 Qz38f Qz2b7 Qz2b8 Qzc Qz10 Qz51 Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition frame_mark_cells child sp fp:heap_assertion:=
separating_conjunction(word_points_to(child+n2w 208)%w (Word sp))
(word_points_to(child+n2w 224)%w (Word fp)).
Lemma frame_mark_cells_exact {F}(s:state 64 F) child sp fp: frame_record child ->
holds(frame_mark_cells child sp fp)(memory s) <->
gas_cell s child 208=Word sp /\ gas_cell s child 224=Word fp.
Proof.
intros(_ & Fit & _);change(w2n child+280<=2965299200)in Fit.
cbn[frame_mark_cells separating_conjunction word_points_to holds cells];split;[tauto|].
intros H;split;[|exact H];intros a -> Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzd89.

Module Qzd8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz1 Qz46 Qze5 Qzdb Qzd89 Qz9df Qz2da Qz152 Qz2e4 Qz7f Qz39b Qz2a5 Qz390.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition active_child {F}(s:state 64 F) child:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord child).
Lemma active_mark_separate child sp fp a i:
frame_record child ->cells(frame_mark_cells child sp fp)a ->i<=200 ->a<>(child+n2w i)%w.
Proof.
intros(_ & Fit & _) [->| ->] Small Eq;change(w2n child+280<=2965299200)in Fit;
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma active_frame_read {F}(s:state 64 F) child i:
mapped s ->frame_record child ->active_child s child ->i<280 ->i mod 8=0 ->
exists w,eval s(gas_load(strlit "ev")i)=Some(ValWord w).
Proof.
intros M Fr Ev Bound Al;destruct(gas_cell s child i)as[w]eqn:V;exists w.
exact(frame_slot_read s child i w Ev (scalar_frame_access s child i M Fr Bound Al) V).
Qed.
Theorem refill_child_marks {F}(s t:state 64 F) child ret:
mapped s ->frame_record child ->active_child s child ->captured_frame_packet s child ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
active_child t child /\captured_frame_packet t child.
Proof.
intros M Fr Ev (sp & fp & X & Y & Bound & Al & Safe) Run.
destruct(active_frame_read s child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L).
destruct(active_frame_read s child 192 M Fr Ev ltac:(lia) eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ Check s t _ (proj1 M) Run);exact Ev|].
assert(H:holds(frame_mark_cells child sp fp)(memory t)).
{ apply(holds_local _ (memory s) (memory t));[|apply(proj2(frame_mark_cells_exact s child sp fp Fr));auto].
intros a In;apply(refill_frame_writes s t child left spill ret Ev L S Run).
intros i I;apply(active_mark_separate child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(frame_mark_cells_exact t child sp fp Fr))in H as(P & Q);exists sp,fp;auto.
Qed.
Theorem halt_child_marks {F}(s t:state 64 F) child err ret:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->captured_frame_packet s child ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->captured_frame_packet t child.
Proof.
intros M Fr Ev Err (sp & fp & X & Y & Bound & Al & Safe) Run.
destruct(active_frame_read s child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L).
destruct(active_frame_read s child 184 M Fr Ev ltac:(lia) eq_refl)as(spent & S).
assert(H:holds(frame_mark_cells child sp fp)(memory t)).
{ apply(holds_local _ (memory s) (memory t));[|apply(proj2(frame_mark_cells_exact s child sp fp Fr));auto].
intros a In;apply(halt_frame_writes s t child spent left err ret Ev Err S L Run).
intros i I;apply(active_mark_separate child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(frame_mark_cells_exact t child sp fp Fr))in H as(P & Q);exists sp,fp;auto.
Qed.
End Qzd8a.

Module Qzd8b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz2f5.
Import Qz351 Qz2ee.
Example closed_active_frame:forallb(entry_ok(strlit "ev")leaves_frame_ptr)(functions guestAst)=true /\forallb(entry_ok(strlit "cur_cont")leaves_frame_ptr)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example prologue_keeps_active:keeps_key(strlit "ev")leaves_frame_ptr prologue=true /\keeps_key(strlit "cur_cont")leaves_frame_ptr prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_active_globals {F}(s t:state 64 F) r:code s=guest_table -> evaluate(prologue,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(run_keeps_key _ _ (proj1 closed_active_frame)(prologue,s) C (proj1 prologue_keeps_active) r t E)|exact(run_keeps_key _ _ (proj2 closed_active_frame)(prologue,s) C (proj2 prologue_keeps_active) r t E)].
Qed.
End Qzd8b.

Module Qzd8c.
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
Import Qz468 Qz4ae Qz4ab.
Import Qzd8b Qz466 Qz45f Qz464 Qz52 Qz94f.




Definition active_cell {F}(s:state 64 F) ev rec a (w:word_lab 64):=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\memory s a=w.
Lemma active_cell_frame {F}(s t:state 64 F) ev rec a w:memory_globals t=memory_globals s ->active_cell s ev rec a w ->active_cell t ev rec a w.
Proof. intro Eq;unfold active_cell;rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);auto. Qed.
Lemma mapped_handler_cell {F}(s t:state 64 F) ev rec err ret a w:
mapped s ->empty_word s ->active_cell s ev rec a w ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
handler_outside ev rec a ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->active_cell t ev rec a w.
Proof.
intros M [empty Empty] (Ev & Rec & Tag) Sep (Room & Access) Outside Err Run.
pose proof(proj1 M) as C.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
split;[exact Et|split;[exact Ct|rewrite Safe;assumption]].
Qed.
End Qzd8c.

Module Qzd8d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition mark_offsets (a child:word 64):=a=(child+n2w 208)%w \/a=(child+n2w 224)%w.
End Qzd8d.

Module Qzd8e.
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
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2e4 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz4df.
Import Qzaee Qzaef Qz94f Qze5.
Import Qzaf0 Qzd8d Qz9e0.



Import Qz9d3 Qz9e1 Qz9df Qzdb.
Definition quiet_system_message {F}(s:state 64 F) child:=exists msg addr,
gas_cell s child 112=panSem.Word msg /\gas_cell s msg 136=panSem.Word(n2w 0) /\
gas_cell s msg 104=panSem.Word addr /\
(addr=n2w 0 \/installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)).


Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
End Qzd8e.

Module Qzd8f.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Theorem frame_new_publishes_message {F} (s t:state 64 F) msg ret:mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order (w2n child) (globals t) /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg.
Proof.
intros Map Msg Run.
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
exact(constructor_returns_message en last'' child msg ret Mz Order Base K (proj1 Cells) Rest).
Qed.
Theorem frame_open_publishes_message {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg.
Proof.
intros Map Ev Cont K Msg E.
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
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
destruct Position as(ptr & Cur & Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[exact Gap|split;[exact Cells|]]]]].
change(memory z(child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Field|rewrite frame_slot_offset by (pose proof(proj1 Cells);lia);lia].
Qed.
End Qzd8f.

Module Qzd90.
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
Import Qz3 Qz5 Qz1 Qz63 Qz49 Qz2a6 Qz2ad Qz2ae Qz17 Qz70 Qz51 Qz52 Qz31 Qz96 Qz7f Qze5 Qz4d Qz199 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz46 Qz2af Qz4c Qzdb.
Import Qz180 Qz196 Qzd7.
Import Qz2b2 Qz964 Qz962.
Definition saved_table_slot {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e<=w2n a /\ a=(e+n2w 136)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma table_field_tail {F} keys off rhs p: off<>n2w 136 ->scalar_field keys rhs ->@saved_table_slot F keys p ->
@saved_table_slot F keys (Seq(Store(Qz1.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;rewrite (proj2 Sep);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.

Lemma returned_table_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@frame_effect F f args ->@saved_table_slot F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e<=w2n a /\ a=(e+n2w 136)%w) ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma bind_table_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@saved_table_slot F (k::keys) p ->@saved_table_slot F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_table_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_table_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@saved_table_slot F (k::keys) p ->@saved_table_slot F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(returned_table_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition table_binding:=Qz962.pointer_suffix 2 after_logged_frame.
Definition after_table_store:=match table_binding with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem saved_deletion_handle {F}:@saved_table_slot F [strlit "msg"] after_table_store.
Proof.
do 2(apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|]).
apply(bind_table_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|].
apply(assign_table_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4(apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
Theorem saved_deletion_count {F}:@saved_suffix F 96 after_table_store.
Proof.
do 2(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_call_safe F _)).
apply saved_suffix_store;[split;vm_compute;congruence|].
apply saved_suffix_count;[discriminate|].
do 4(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply saved_suffix_return.
Qed.
End Qzd90.

Module Qzd91.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2a7 Qzd90 Qz17 Qzdb Qz4c Qz7f Qz63 Qz153 Qze5 Qz2ee Qz4d Qz843.
Import extra.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition account_snapshot:=match after_table_store with Seq _ (Seq _ p)=>p|_=>Skip end.
Definition storage_snapshot_code:=match account_snapshot with DecCall _ _ _ _ (Seq _ p)=>p|_=>Skip end.

Lemma loaded_local_handle {F}(s:state 64 F) key msg off v:
has_word s key msg ->
eval s(panLang.Load One(Qz1.increment key(n2w off)))=Some v ->
v=ValWord(load_table(memory s)msg off).
Proof.
intros M;cbn [eval];rewrite(increment_eval _ _ _ _ M).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s(msg+n2w off)%w)as[w]eqn:Read;intros[= <-];unfold load_table;rewrite Read;reflexivity.
Qed.

Lemma loaded_message_handle {F}(s:state 64 F) msg off v:
has_word s(strlit "msg")msg ->
eval s(panLang.Load One(source_slot off))=Some v ->
v=ValWord(load_table(memory s)msg off).
Proof. apply loaded_local_handle. Qed.

Lemma count_snapshot_value {F}(s z:state 64 F) tab p ls sh ret:
code s=guest_table ->
lookup_code(code s)(strlit "htab_count")[ValWord tab]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->
ret=ValWord(load_table(memory s)tab 24) /\ memory z=memory s /\globals z=globals s /\memaddrs s(tab+n2w 24)%w.
Proof.
intros Code Lookup Run.
assert(Fn:FLOOKUP guest_table(strlit "htab_count")=Some([(strlit "t",One)],(function_body guestFn_htab_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_ && _)%bool in Lookup;[|discriminate Lookup];injection Lookup as <- <- <-.
change (function_body guestFn_htab_count) with (panLang.Return(table_arg 24)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
lazymatch type of Run with context[set_locals ?ls (dec_clock s)]=>set(entry:=set_locals ls (dec_clock s)) in Run end.
assert(T:has_word entry(strlit "t")tab)by reflexivity.
lazymatch type of Run with context[eval ?en ?x]=>destruct(eval en x)as[v|]eqn:V in Run end;[|discriminate Run].
assert(Accessible:memaddrs s(tab+n2w 24)%w).
{ destruct(classical_dec(memaddrs s(tab+n2w 24)%w))as[Yes|No];[exact Yes|].
pose proof(inaccessible_slot entry _ _ (increment_eval entry _ _ (n2w 24) T) No)as Absent.
change(eval entry(table_arg 24)=None)in Absent;change(eval entry(table_arg 24)=Some v)in V;congruence. }
pose proof(loaded_local_handle entry _ tab 24 v T V)as Value;subst v.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-;repeat split;assumption ||reflexivity.
Qed.

Theorem account_count_published {F}(s t:state 64 F)e msg ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
memaddrs s(load_table(memory s)msg 152+n2w 24)%w /\exists u last:state 64 F,gas_cell u e 264=panSem.Word(load_table(memory s)(load_table(memory s)msg 152)24) /\
(forall a,a<>(e+n2w 264)%w ->memory u a=memory s a) /\
mapped u /\globals u=globals s /\has_word u(strlit "msg")msg /\has_word u(strlit "e")e /\
evaluate(storage_snapshot_code,u)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros Map E M Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & mid & last & Args & Look & Count & Next & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(source_slot 152)]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 152)))as[val|]eqn:Read;[|discriminate].
injection Args as <-;rewrite(loaded_message_handle s msg _ _ M Read)in Look.
destruct(count_snapshot_value s mid _ _ _ _ v (proj1 Map) Look Count)as(-> & Mem & G & Dom).
destruct(return_after_store _ _ _ _ _ _ Next)as(u & Write & Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:has_word entry(strlit "e")e)by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Ptr) (eq_refl:eval entry (Var Local(strlit "acc_n"))=Some(ValWord _)) Write)as(_ & Field & Keep).
destruct(store_keeps_bindings _ _ _ _ Write)as(L & Gu).
split;[exact Dom|exists u,last];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[apply(mapped_preserved _ _ _ _ Write);exact(mapped_preserved _ _ _ _ Count Map)|].
split;[exact(eq_trans Gu G)|].
split;[unfold has_word;rewrite L;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M|].
split;[unfold has_word;rewrite L;exact Ptr|auto].
Qed.

Import Qzca Qz8c Qz150.
Definition after_access_snapshots:=match storage_snapshot_code with Seq _ (Seq _ q)=>q|_=>Skip end.
Theorem storage_count_published {F}(s t:state 64 F)e msg ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(storage_snapshot_code,s)=(Some(panSem.Return ret),t) ->
memaddrs s(load_table(memory s)msg 160+n2w 24)%w /\exists u,gas_cell u e 272=panSem.Word(load_table(memory s)(load_table(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 272)%w ->memory u a=memory s a) /\
has_word u(strlit "e")e /\globals u=globals s /\
evaluate(after_access_snapshots,u)=(Some(panSem.Return ret),t).
Proof.
intros Map E M Run.
lazymatch type of Run with _=>change(storage_snapshot_code)with
(Seq(Call(Some(Some(Local,strlit "acc_n"),None))(strlit "htab_count")[panLang.Load One(source_slot 160)])
(Seq(Store(destination_slot 272)(Var Local(strlit "acc_n")))after_access_snapshots))in Run end.
lazymatch type of Run with evaluate(Seq ?p ?q,s)=_=>destruct(seq_return_after p q s t ret (frame_statement_exit p eq_refl) Run)as(v & Call & Next) end.
destruct(assignment_call _ _ _ _ _ Call)as(vs & b & ls & sh & w & mid & Args & Look & Count & ->).
cbn [extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 160)))as[val|]eqn:Read;[|discriminate].
injection Args as <-;rewrite(loaded_message_handle s msg _ _ M Read)in Look.
destruct(count_snapshot_value s mid _ _ _ _ w (proj1 Map) Look Count)as(-> & Mem & G & Dom).
destruct(return_after_store _ _ _ _ _ _ Next)as(u & Write & Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:has_word entry(strlit "e")e)by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Ptr) (eq_refl:eval entry (Var Local(strlit "acc_n"))=Some(ValWord _)) Write)as(_ & Field & Keep).
destruct(store_keeps_bindings _ _ _ _ Write)as(L & G').
split;[exact Dom|exists u];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[unfold has_word;rewrite L;exact Ptr|split;[exact(eq_trans G' G)|exact Tail]].
Qed.

Import Qz2b2 Qz199.
Lemma frame_scalar_store {F}(s t:state 64 F)e off rhs:
has_word s(strlit "e")e ->empty_word s ->scalar_field [] rhs ->
evaluate(Store(destination_slot off)rhs,s)=(None,t) ->
has_word t(strlit "e")e /\ empty_word t /\
(forall x,x<>(e+n2w off)%w ->memory t x=memory s x).
Proof.
intros E Empty Scalar Put.
destruct(stored_value _ _ _ _ Put)as(v & V).
destruct(scalar_field_value [] s rhs v ltac:(intros k Bad;inversion Bad) Empty Scalar V)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ E) V Put)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
split;[unfold has_word;rewrite L;exact E|split;[unfold empty_word;rewrite G;exact Empty|exact Keep]].
Qed.
Lemma after_snapshot_frame {F}(s t:state 64 F)e a ret:
has_word s(strlit "e")e ->empty_word s ->
a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->
evaluate(after_access_snapshots,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros E Empty A B C Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & P & R).
destruct(frame_scalar_store _ _ e 120 (Var Global(strlit "evm_empty")) E Empty eq_refl P)as(Eu & Hu & Ku).
destruct(return_after_store _ _ _ _ _ _ R)as(v & Q & T).
destruct(frame_scalar_store _ _ e 144 (Var Global(strlit "evm_empty")) Eu Hu eq_refl Q)as(Ev & Hv & Kv).
destruct(return_after_store _ _ _ _ _ _ T)as(z & W & End).
destruct(frame_scalar_store _ _ e 216 (panLang.Const(n2w 0)) Ev Hv Logic.I W)as(_ & _ & Kz).
apply return_local_state in End;subst t;change(memory z a=memory s a);rewrite Kz,Kv,Ku by assumption;reflexivity.
Qed.

Import Qzd8.
Theorem published_snapshot_counts {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
(msg+n2w 160)%w<>(e+n2w 264)%w ->
(load_table(memory s)msg 160+n2w 24)%w<>(e+n2w 264)%w ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
(forall i,i=152 \/i=160 ->memaddrs t(load_table(memory s)msg i+n2w 24)%w) /\
gas_cell t e 264=panSem.Word(load_table(memory s)(load_table(memory s)msg 152)24) /\
gas_cell t e 272=panSem.Word(load_table(memory s)(load_table(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 264)%w ->a<>(e+n2w 272)%w ->a<>(e+n2w 120)%w ->
a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory s a).
Proof.
intros Map Empty E Msg Sm St Run.
destruct(account_count_published s t e msg ret Map E Msg Run)
as(D1 & u & last & Acc & K1 & Mu & Gu & Ms & Eu & R1 & Mem).
destruct(storage_count_published u last e msg ret Mu Eu Ms R1)
as(D2 & v & Stor & K2 & Ev & Gv & R2).
assert(EmptyV:empty_word v)by(unfold empty_word in *;rewrite Gv,Gu;exact Empty).
assert(Final:forall a,a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory v a).
{ intros a X Y Z;rewrite Mem;exact(after_snapshot_frame v last e a ret Ev EmptyV X Y Z R2). }
assert(Handle:load_table(memory u)msg 160=load_table(memory s)msg 160)by(unfold load_table;rewrite K1 by exact Sm;reflexivity).
split.
{ intros i [->| ->];[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D1|].
rewrite <-Handle;change(memaddrs t ((load_table(memory u) msg 160)+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj2 Map);rewrite(proj2 Mu)in D2;exact D2. }
unfold gas_cell in *;split.
- rewrite Final,K2 by frame_offsets;exact Acc.
- split;[rewrite Final by frame_offsets|intros a A B C D H;rewrite Final,K2,K1 by assumption;reflexivity].
rewrite Handle in Stor;rewrite Stor;unfold load_table at 1;rewrite K1 by exact St;reflexivity.
Qed.

Import Qz39b.
Definition outside_snapshot (e a:word 64):=forall off,List.In off [168;176;264;272;120;144;216] ->
a<>(e+n2w off)%w.
Lemma copy_access_handle {F}(s t:state 64 F)e msg dst src:
has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(Store(destination_slot dst)(panLang.Load One(source_slot src)),s)=(None,t) ->
gas_cell t e dst=panSem.Word(load_table(memory s)msg src) /\
(forall a,a<>(e+n2w dst)%w ->memory t a=memory s a).
Proof.
intros E Msg Run;destruct(stored_value _ _ _ _ Run)as(v & V).
rewrite(loaded_message_handle s msg src v Msg V)in V.
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ E) V Run)as(_ & Eq & Keep);auto.
Qed.
Lemma load_cell_word {F}(s:state 64 F) tab off:gas_cell s tab off=panSem.Word(load_table(memory s)tab off).
Proof. unfold load_table,gas_cell;destruct(memory s _);reflexivity. Qed.
Definition copied_access_handles {F}(s:state 64 F) msg(t:state 64 F)e:=
load_table(memory t)e 168=load_table(memory s)msg 152 /\
load_table(memory t)e 176=load_table(memory s)msg 160.
Theorem constructor_snapshot_tables {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
(forall i,i=152 \/ i=160 ->
outside_snapshot e(msg+n2w i)%w /\
outside_snapshot e(load_table(memory s)msg i+n2w 24)%w) ->
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
(forall frame:heap_assertion,(forall a,cells frame a ->outside_snapshot e a) ->holds frame(memory s) ->holds frame(memory t)) /\
copied_access_handles s msg t e /\ saved_table t e 168 264 /\ saved_table t e 176 272.
Proof.
intros Map Empty E Msg Sep Run;pose proof Run as Whole.
change after_table_store with
(Seq(Store(destination_slot 168)(panLang.Load One(source_slot 152)))
(Seq(Store(destination_slot 176)(panLang.Load One(source_slot 160)))account_snapshot)) in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & U & R).
destruct(return_after_store _ _ _ _ _ _ R)as(v & V & Tail).
destruct(store_keeps_bindings _ _ _ _ U)as(Lu & Gu).
destruct(store_keeps_bindings _ _ _ _ V)as(Lv & Gv).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Lu;exact E).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite Lu;exact Msg).
destruct(copy_access_handle s u e msg 168 152 E Msg U)as(A & K1).
destruct(copy_access_handle u v e msg 176 160 Eu Mu V)as(B & K2).
assert(Pre:forall a,outside_snapshot e a ->memory v a=memory s a).
{ intros a Out;rewrite K2,K1;[reflexivity|apply Out;cbn;tauto|apply Out;cbn;tauto]. }
assert(Msv:forall i,i=152 \/ i=160 ->load_table(memory v)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite Pre by exact(proj1(Sep i I));reflexivity. }
assert(S160:=Sep 160 (or_intror eq_refl)).
assert(Ev:has_word v(strlit "e")e)by(unfold has_word;rewrite Lv;exact Eu).
assert(Mv:has_word v(strlit "msg")msg)by(unfold has_word;rewrite Lv;exact Mu).
assert(SM:load_table(memory u)msg 160=load_table(memory s)msg 160).
{ unfold load_table;rewrite K1 by(apply(proj1 S160);cbn;tauto);reflexivity. }
rewrite SM in B.
destruct(published_snapshot_counts v t e msg ret (mapped_preserved _ _ _ _ V(mapped_preserved _ _ _ _ U Map))
ltac:(unfold empty_word;rewrite Gv,Gu;exact Empty) Ev Mv
ltac:(apply(proj1 S160);cbn;tauto)
ltac:(rewrite Msv by auto;apply(proj2 S160);cbn;tauto) Tail)as(Accessible & C & D & Keep).
rewrite !Msv in C,D by auto.
assert(Final:forall i,i=152 \/i=160 ->
load_table(memory t)(load_table(memory s)msg i)24=load_table(memory v)(load_table(memory s)msg i)24).
{ intros i I;pose proof(proj2(Sep i I))as Off;unfold load_table at 1 3;rewrite Keep by(apply Off;cbn;tauto);reflexivity. }
assert(Dom:forall i,i=152 \/i=160 ->memaddrs t(load_table(memory s)msg i+n2w 24)%w).
{ intros i I;rewrite <-(Msv i I);exact(Accessible i I). }
split.
{ intros frame SepF;apply(holds_local frame (memory s)(memory t));intros a Cell;pose proof(SepF a Cell)as Out.
rewrite Keep by(apply Out;cbn;tauto);apply Pre;exact Out. }
split.
{ unfold copied_access_handles;split;unfold load_table at 1.
- rewrite Keep,K2 by frame_offsets;unfold gas_cell in A;rewrite A;reflexivity.
- rewrite Keep by frame_offsets;unfold gas_cell in B;rewrite B;reflexivity. }
split.
- exists(load_table(memory s)msg 152),(load_table(memory v)(load_table(memory s)msg 152)24),(load_table(memory t)(load_table(memory s)msg 152)24).
split;[unfold gas_cell;rewrite Keep,K2 by frame_offsets;exact A|split;[exact C|]].
split;[apply load_cell_word|split;[apply Dom;auto|rewrite Final by auto;lia]].
- exists(load_table(memory s)msg 160),(load_table(memory v)(load_table(memory s)msg 160)24),(load_table(memory t)(load_table(memory s)msg 160)24).
split;[unfold gas_cell;rewrite Keep by frame_offsets;exact B|split;[exact D|]].
split;[apply load_cell_word|split;[apply Dom;auto|rewrite Final by auto;lia]].
Qed.

Lemma snapshot_suffix_footprint {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
forall a,outside_snapshot e a ->memory t a=memory s a.
Proof.
intros Map Empty E Msg Run a Out.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & First & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & Second & Tail).
destruct(store_keeps_bindings _ _ _ _ First)as(L & G).
destruct(store_keeps_bindings _ _ _ _ Second)as(L' & G').
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite L;exact E).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite L;exact Msg).
destruct(copy_access_handle s u e msg 168 152 E Msg First)as(_ & K1).
destruct(copy_access_handle u v e msg 176 160 Eu Mu Second)as(_ & K2).
destruct(account_count_published v t e msg ret (mapped_preserved _ _ _ _ Second(mapped_preserved _ _ _ _ First Map))
ltac:(unfold has_word;rewrite L';exact Eu) ltac:(unfold has_word;rewrite L';exact Mu) Tail)
as(_ & q & last & _ & K3 & Mq & Gq & Mmsg & Eq & Body & End).
destruct(storage_count_published q last e msg ret Mq Eq Mmsg Body)as(_ & z & _ & K4 & Ez & Gz & Done).
assert(EmptyZ:empty_word z)by(unfold empty_word;rewrite Gz,Gq,G',G;exact Empty).
rewrite End,(after_snapshot_frame z last e a ret Ez EmptyZ),K4,K3,K2,K1 by (exact Done || (apply Out;cbn;tauto));reflexivity.
Qed.
End Qzd91.

Module Qzd92.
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
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2ac Qz2a9 Qz2ab.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import Qz17.
Theorem frame_bitmap_low_cells {F} (s t:state 64 F) e msg fp sp len gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) bm,(forall a,w2n a<w2n fp ->memory u a=memory s a) /\gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
gas_cell u e 80=panSem.Word bm /\ has_word u (strlit "e") e /\ has_word u (strlit "msg") msg /\
w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert (Transfer:forall i,i<80 -> gas_cell u e i=gas_cell s e i).
{ intros i Small;unfold gas_cell;rewrite Other;[change (memory z (e+n2w i)%w=memory s (e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia|].
intro Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (MapU:mapped s -> mapped u) by (intro Map;apply (mapped_preserved _ _ _ _ Put);exact (mapped_preserved _ _ _ _ Call Map)).
assert(Far:forall a,w2n a<w2n fp ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;left;lia|intro Eq;subst a;rewrite frame_slot_offset in Above by lia;lia]. }
exists u,last,bm;repeat first [assumption|reflexivity|split];try solve [unfold has_word;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
End Qzd92.

Module Qzd93.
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
Import Qz3 Qz5 Qz1 Qz63 Qz49 Qz2a6 Qz2ad Qz2ae Qz17 Qz70 Qz51 Qz52 Qz31 Qz96 Qz7f Qze5 Qz4d Qz199 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz46 Qz2af Qz4c Qzdb.
Import Qz180 Qz196 Qzd7.
Import Qz2b2.
Definition low_frame_effect {F} f args:=forall (s t:state 64 F) vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->empty_word s ->w2n a<w2n fp ->
extra.OPT_MMAP(eval s) args=Some vs ->lookup_code(code s) f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Lemma low_constructor_effect {F} (s t:state 64 F) fp sp e bytes a v:
w2n sp<=w2n e ->w2n a<w2n fp ->scratch_constructor_post s t fp sp bytes v ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->empty_word s ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp (w & Empty);destruct Post as(base & low & R & Order & Alloc & End & Gl & Same).
split;[exists low;rewrite Gl,!FLOOKUP_UPDATE;repeat split;auto;lia|].
split;[exists w;rewrite Gl,FLOOKUP_UPDATE;exact Empty|split;[apply Same;left;lia|exists base;exact R]].
Qed.
Lemma low_list_effect {F} : @low_frame_effect F (strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (low_constructor_effect entry t fp sp e 24 a ret Below Hi
(scratch_list_region entry t fp sp (n2w 4) ret (proj1 M) eq_refl Fp Sp Order B) Fp Empty).
Qed.
Lemma low_table_effect {F} : @low_frame_effect F (strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (low_constructor_effect entry t fp sp e 88 a ret Below Hi
(scratch_table_region entry t fp sp (n2w 20) (n2w 4) ret (proj1 M) eq_refl eq_refl Fp Sp Order B) Fp Empty).
Qed.

Lemma low_count_effect {F} args:@low_frame_effect F (strlit "htab_count") args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP guest_table(strlit "htab_count")=Some([(strlit "t",One)],(function_body guestFn_htab_count,One))) by (vm_compute;reflexivity).
pose proof(Lookup) as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(returned_expression _ _ _ _ Run) as R;destruct(read_one_scalar _ _ _ R) as ([w] & ->).
rewrite evaluate_eqn in Run;cbn [function_body guestFn_htab_count body evaluate_body] in Run;cbv [function_body guestFn_htab_count body] in R;rewrite R in Run.
destruct(_<=?_) in Run;[injection Run as <-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition low_tail_preserves_message {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e+280<=dimword 64 /\w2n a<w2n fp) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma low_field_tail {F} keys off rhs p: w2n off<280 ->scalar_field keys rhs ->@low_tail_preserves_message F keys p ->
@low_tail_preserves_message F keys (Seq(Store(Qz1.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;intro Eq;subst a;destruct Ar as(sp & _ & _ & Ord & Below);destruct Sep as(Room & Sep);unfold word_add in Sep;rewrite w2n_n2w in Sep;rewrite N.mod_small in Sep by lia;lia.
Qed.

Lemma low_returned_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@low_frame_effect F f args ->@low_tail_preserves_message F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e+280<=dimword 64 /\w2n a<w2n fp) ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(tauto) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma low_bind_field_tail {F} keys k f args p:k<>strlit "e" ->@low_frame_effect F f args ->
@low_tail_preserves_message F (k::keys) p ->@low_tail_preserves_message F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(low_returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma low_assign_field_tail {F} keys k f args p:k<>strlit "e" ->@low_frame_effect F f args ->
@low_tail_preserves_message F (k::keys) p ->@low_tail_preserves_message F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(low_returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem low_frame_tail_outside {F}:@low_tail_preserves_message F [strlit "msg"] after_bitmap.
Proof.
apply(low_bind_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@low_list_effect F)).
do 3 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(low_bind_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@low_table_effect F)).
do 3 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(low_bind_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@low_count_effect F _)).
apply low_field_tail;[vm_compute;reflexivity|cbn;auto|].
apply(low_assign_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@low_count_effect F _)).
do 4 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End Qzd93.

Module Qzd94.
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
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qzdb Qz2af Qz2ad Qz2a6 Qz17 Qz46 Qze5 Qz2b0 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2b1.
Import Qz2b2 Qz2b3 Qzd92 Qzd93 Qz5f Qz4c2 Qz72.
Theorem frame_new_preserves_heap {F} (s t:state 64 F) msg fp sp len gas bank ret:
mapped s ->guest_arenas s ->empty_word s ->has_word s (strlit "msg") msg ->
FLOOKUP(globals s) frame_key=Some(ValWord fp) ->FLOOKUP(globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros Map Arena Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
pose proof(frame_new_keeps_arenas s t _ Map Arena E Logic.I)as Final.
destruct Arena as(h0 & f0 & s0 & (_ & F0 & _) & (_ & _ & Floor0 & _)).
change(FLOOKUP(globals s) frame_key=Some(ValWord f0))in F0;rewrite Fp in F0;injection F0 as <-.
destruct Final as(h1 & f1 & s1 & (_ & F1 & _) & (_ & _ & Floor1 & _)).
destruct(frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & Key & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:gas_cell u msg 120=panSem.Word len) by (unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len).
destruct(initialized_frame_fields u last e msg lo hi len gas bank ret (MapU Map) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run)as(_ & _ & _ & _ & spare & LastFloor & _).
change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord lo))in LastFloor.
rewrite Gt,LastFloor in F1;injection F1 as <-.
destruct(frame_bitmap_low_cells u last e msg lo hi len gas bank ret (proj1(MapU Map)) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run)
as (v & endstate & bm & Far' & _ & _ & _ & Ev & Mv & Base & Size & Globals & MapV & Mt' & _ & Tail).
assert(Ar:scratch_below v lo e) by (exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:empty_word v) by (unfold empty_word;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals [strlit "msg"] v) by (intros k [<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(low_frame_tail_outside v endstate lo e a ret (MapV(MapU Map)) Ar EmptyV Ev K ltac:(pose proof(w2n_lt sp);lia) Tail),Far',Far by lia;reflexivity.
Qed.
End Qzd94.

Module Qzd95.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz191 Qz7e Qz51 Qz50.
Open Scope N_scope.
Local Opaque evaluate.
Lemma caller_path_exit_frame {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\state_frame t=state_frame last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite H0;destruct(bool_decide _) eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
destruct H0 as (vs & Args & Look & Cl).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qzd95.

Module Qzd96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2a7 Qzd90 Qzd91 Qz153 Qz17 Qz191 Qz7e Qz50 Qzd95 Qze5 Qz7f Qz2f0 Qz1d Qz2ff Qz39b Qz843 Qz22 Qz19f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Lemma publication_child_word {F}(s t:state 64 F)ret:
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
exists child,has_word s(strlit "e")child /\ret=ValWord child.
Proof.
intro Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & _).
change(evaluate(Store(destination_slot 168)(panLang.Load One(source_slot 152)),s)=(None,u))in Put.
rewrite evaluate_eqn in Put;cbn [evaluate_body]in Put.
unfold destination_slot,Qz1.increment in Put;cbn [eval extra.OPT_MMAP]in Put.
destruct(FLOOKUP(locals s)(strlit "e"))as[[[child]| | ]|]eqn:E;try discriminate Put.
exists child;split;[exact E|exact(returns_binding_sound (strlit "e") after_table_store eq_refl s t child ret E Run)].
Qed.

Local Transparent guest_table.
Theorem installed_frame_new_snapshots input ctxt s0 k s t msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists u child,reached Qz1d.entry_call start after_table_store u /\ret=ValWord child /\
has_word u(strlit "e")child /\has_word u(strlit "msg")msg /\
(forall a,outside_snapshot child a ->memory t a=memory u a) /\
((forall i,i=152 \/i=160 ->outside_snapshot child(msg+n2w i)%w /\
outside_snapshot child(load_table(memory u)msg i+n2w 24)%w) ->
(forall frame:heap_assertion,(forall a,cells frame a ->outside_snapshot child a) ->holds frame(memory u) ->holds frame(memory t)) /\
copied_access_handles u msg t child /\saved_table t child 168 264 /\ saved_table t child 176 272).
Proof.
intros D start Site Msg Whole.
destruct(checked_prefix_path _ _ _ _ frame_new_publication_path _ _ _ _ _ Site Whole)
as(u & last & Path & At & Slots & Run).
destruct(publication_child_word u last ret Run)as(e & E & Ret).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
exists u,e;split;[exact At|split;[exact Ret|split;[exact E|split;[exact Mu|]]]].
assert(Code:code s0=guest_table) by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact Code|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ u (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Run)as(z & End & Same);rewrite Whole in End;injection End as <-.
assert(Mem:memory t=memory last)by exact(f_equal (@memory 64 _) Same).
assert(Dom:memaddrs t=memaddrs last)by exact(f_equal (@memaddrs 64 _) Same).
split;[rewrite Mem;exact(snapshot_suffix_footprint u last e msg ret (path_mapped _ _ _ _ Map At) Empty E Mu Run)|].
intro Sep.
destruct(constructor_snapshot_tables u last e msg ret (path_mapped _ _ _ _ Map At) Empty E Mu Sep Run)as(Frame & Handles & A & B).
split;[rewrite Mem;exact Frame|split;[unfold copied_access_handles in *;rewrite Mem;exact Handles|split;apply(transfer_saved_table last t);assumption]].
Qed.

Import Parameters.
Import Qz46 Qz5f Qz19d Qz2b3 Qzdb.
Lemma outside_child_record e a:w2n e+280<=dimword 64 ->
(w2n a<w2n e \/w2n e+280<=w2n a) ->outside_snapshot e a.
Proof.
intros Room Sep off I Eq;subst a.
assert(Small:off<280)by(cbn in I;intuition lia).
rewrite(frame_slot_offset e off ltac:(lia))in Sep;lia.
Qed.

Theorem older_message_snapshots input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child /\copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start At Msg (_ & Fp & Sp) (_ & _ & Floor & Order & Upper & _) Older Room Run FitCode Tables.
destruct(installed_frame_new_snapshots input ctxt s0 k s t msg ret D At Msg Run)
as(u & e & Site & R & _ & _ & Suffix & Publish).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=guest_table)by exact(path_code _ _ C _ _ At).
destruct(frame_new_record s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child & R' & (Low & Fit & _) & Gap);rewrite R in R';injection R' as <-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ s (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
pose proof(frame_new_payload_memory s t msg fp sp _ _ _ ret (path_mapped _ _ _ _ Map At) Empty Msg Fp Sp Order Older Room
(load_cell_word s msg 120) FitCode (load_cell_word s msg 40)(load_cell_word s msg 48) Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate || reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n e+280<=w2n(msg+n2w i)%w)by(intros i I;rewrite frame_slot_offset by lia;lia).
assert(Stable:forall i,i<=160 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite <-(Suffix _ (outside_child_record e (msg+n2w i)%w ltac:(lia) (or_intror (MsgAbove i I)))).
rewrite Preserved by(rewrite frame_slot_offset by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->outside_snapshot e(msg+n2w i)%w /\outside_snapshot e(load_table(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply outside_child_record;try lia.
- right;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite frame_slot_offset by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_ & Handles & Pair);split;[unfold copied_access_handles in *;destruct Handles as(A & B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
End Qzd96.

Module Qzd97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2a7 Qzd90 Qzd91 Qz153 Qz17 Qz191 Qz7e Qz50 Qzd95 Qze5 Qz7f Qz2f0 Qz1d Qz2ff Qz39b Qz843 Qz22 Qz19f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qzd96 Qz2b4 Qz2b0 Qz150 Qzdb Qza8 Qz63 Qz49 Qz4a Qz2a6 Qz29a Qz46 Qze5 Qze4 Qz5f Qz4d Qzd8 Qz4c Qz196 Qz64 Qz2b3 Qz3c.
Theorem continuation_record_writes {F} (s t:state 64 F) child parent kind msg ret :
code s=guest_table -> child_arena s child -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\
(forall a,w2n a<w2n rec \/ w2n rec+104<=w2n a -> memory t a=memory s a).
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
exists rec;split;[exact Cur|split;[lia|intros a Above]].
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (destruct Above;[left|right];lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.

Lemma record_frames_snapshot {F}(s t:state 64 F)(e rec tab:word 64) field saved:
w2n e+280<=dimword 64 ->w2n rec+104<=w2n e ->scratchStart<=w2n rec ->
field<280 ->saved<280 ->w2n tab+32<=scratchStart ->
load_table(memory s)e field=tab ->saved_table s e field saved ->memaddrs t=memaddrs s ->
(forall a,w2n a<w2n rec \/w2n rec+104<=w2n a ->memory t a=memory s a) ->
load_table(memory t)e field=tab /\ saved_table t e field saved.
Proof.
intros Room Gap Floor Fld Saved Low Handle (ptr & n & current & P & N & Count & Dom & Le) Domain Keep.
assert(Ptr:ptr=tab)by(unfold load_table in Handle;unfold gas_cell in P;rewrite P in Handle;exact Handle);subst ptr.
assert(H:forall i,i<280 ->gas_cell t e i=gas_cell s e i).
{ intros i I;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by lia;lia. }
assert(C:gas_cell t tab 24=gas_cell s tab 24).
{ unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by
(unfold scratchStart in Low;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold load_table;change(theWord(gas_cell t e field)=tab);rewrite H,P by exact Fld;reflexivity|].
exists tab,n,current;rewrite !H,C,Domain by assumption;auto.
Qed.

Import Qz4c2 Qz2b2 Qz19d Qz4ac Qzd7 Qz630 Qzdb Qz72 Qz2f0 Qz150.
Local Transparent guest_table.
Theorem older_opened_snapshots input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D Site ltac:(cbn;auto))as(parent & Ev).
assert(Prev:continuation_word s)by exact(installed_frame_words input ctxt s0 k _ _ _ (strlit "cur_cont") D Site ltac:(cbn;auto)).
destruct(frame_open_link s t parent kind msg ret Ev Prev Kind Msg Run)as(active & record & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
assert(Tick:=returning_binding_consumes_clock _ _ _ _ _ _ _ _ Body).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Look & New & Tail & ->).
assert(Arg:vs=[ValWord msg])by(cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity).
subst vs.
assert(NewSite:reached Qz1d.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists [ValWord msg];split;[exact Args|split;[exact Look|cbn [set_var set_locals clock]in *;lia]]. }
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(older_message_snapshots input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e & -> & Handles & A & B).
destruct(frame_new_cells_and_order entry u _ Ms New)as(e' & [= <-] & Arena & Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:has_word v(strlit "child")e)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=returns_binding_sound _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as <-.
assert(Cv:code v=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:guest_arenas v)by exact(frame_new_keeps_arenas entry u _ Ms (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered)))) New Logic.I).
assert(Pv:continuation_word v)by exact(continuation_word_preserved _ entry u _ Prev New).
assert(P:has_word v(strlit "parent")parent /\has_word v(strlit "kind")kind /\has_word v(strlit "msg")msg)
by(unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P & K & M).
destruct(continuation_record_writes v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec & Cur & Gap & Keep).
destruct(frame_open_tail_record_floor v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' & Cur' & Floor);rewrite Cur in Cur';injection Cur' as <-.
destruct Handles as(Addr & Stor).
change(load_table(memory v)e 168=load_table(memory s)msg 152)in Addr.
change(load_table(memory v)e 176=load_table(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(record_frames_snapshot v z e rec _ 168 264 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_introl eq_refl)) Addr A Dom Keep)as(Addr' & A').
destruct(record_frames_snapshot v z e rec _ 176 272 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_intror eq_refl)) Stor B Dom Keep)as(Stor' & B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.

Import Qz51 Qzc Qz10.
End Qzd97.

Module Qzd98.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Definition bypass_child (p sibling child:word 64):=if bool_decide(child=p) then sibling else child.
Definition bypass_live (live:word 64->Prop) p leaf i:=live i /\i<>p /\i<>leaf.
Definition branch_backlinks (m:repair_memory) nodes bits (live:word 64->Prop)(tag:word 64->word 64):=
forall i off,live i ->tag i<>bits ->(off=8 \/off=16) ->
lookup_word m nodes (lookup_word m nodes i off) 0=i.
Theorem ordered_after_bypass {F}(s:state 64 F) (after:repair_memory) nodes bits live tag parent sibling leaf:
ordered_nodes s nodes bits live tag ->
branch_backlinks(memory s)nodes bits live tag ->lookup_word(memory s)nodes leaf 0=parent ->
bypass_live live parent leaf sibling ->w2n(tag parent)<w2n(tag sibling) ->
(forall i,live i ->lookup_word after nodes i 24=tag i) ->
(forall i off,bypass_live live parent leaf i ->tag i<>bits ->(off=8 \/off=16) ->
lookup_word after nodes i off=bypass_child parent sibling (lookup_word(memory s)nodes i off)) ->
ordered_nodes (set_memory after s)nodes bits(bypass_live live parent leaf)tag.
Proof.
intros Ordered Parents Back Sib Strict Tags Kids i Keep.
destruct Keep as(L & NP & NL);pose proof(Ordered i L) as(T & Bound & Branch).
assert(Valid:forall j off value,valid_field s nodes i off j ->lookup_word after nodes i off=value ->
valid_field(set_memory after s)nodes i off value).
{ intros j off v [_ Dom] Eq;split;[|exact Dom];unfold node_link;change(after(node_field_word nodes i(n2w off))=Word v).
rewrite <-(Eq);apply loaded_word. }
split;[exact(Valid _ _ _ T (Tags i L))|split;[exact Bound|]].
intro Internal;destruct(Branch Internal) as(l & h & LL & HH & VL & VH & SL & SH).
assert(Next:forall j off,valid_field s nodes i off j ->(off=8 \/off=16) ->live j ->w2n(tag i)<w2n(tag j) ->
valid_field(set_memory after s)nodes i off(bypass_child parent sibling j) /\
bypass_live live parent leaf(bypass_child parent sibling j) /\w2n(tag i)<w2n(tag(bypass_child parent sibling j))).
{ intros j off Slot Lane LJ SJ;pose proof(read_valid_lookup_field _ _ _ _ _ Slot) as Read.
split;[apply(Valid _ _ _ Slot);rewrite(Kids i off (conj L(conj NP NL)) Internal Lane),Read;reflexivity|].
assert(NotLeaf:j<>leaf) by(intro Eq;pose proof(Parents i off L Internal Lane) as P;rewrite Read,Eq,Back in P;congruence).
unfold bypass_child;destruct(bool_decide(j=parent)) eqn:E.
- apply bool_decide_spec in E;rewrite E in SJ;split;[exact Sib|exact(N.lt_trans _ _ _ SJ Strict)].
- assert(D:j<>parent) by(intro X;assert(bool_decide(j=parent)=true) by(apply bool_decide_spec;assumption);congruence).
split;[repeat split;assumption|exact SJ]. }
destruct(Next l 8 LL (or_introl eq_refl) VL SL) as(A & B & C).
destruct(Next h 16 HH (or_intror eq_refl) VH SH) as(D & E & G).
exists(bypass_child parent sibling l),(bypass_child parent sibling h);auto 7.
Qed.
End Qzd98.

Module Qzd99.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Lemma order_away_header tab nodes order cap (j:word 64) off:
array_ranges tab nodes order cap ->w2n j<=cap ->off<88 ->order_slot order j<>(tab+n2w off)%w.
Proof. intros(A & B & C) J O E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ C J),frame_slot_offset in E;pose proof(w2n_lt order);lia. Qed.
Lemma order_away_node tab nodes order cap (i j:word 64) off:
array_ranges tab nodes order cap ->w2n i<=cap ->w2n j<=cap ->off<32 ->
order_slot order j<>node_field_word nodes i(n2w off).
Proof. intros R I J O Eq;exact(proj1(compacted_node_separate _ _ _ _ i i j off R I I J O)(eq_sym Eq)). Qed.
Lemma bounded_repair_keeps_order m tab nodes order leaf cap j:
array_ranges tab nodes order cap ->w2n j<=cap ->w2n leaf<=cap ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
after_delete_links m tab nodes leaf(order_slot order j)=m(order_slot order j).
Proof.
intros R J L Path.
assert(H:forall off,off<88 ->order_slot order j<>(tab+n2w off)%w) by(exact(fun off=>order_away_header _ _ _ _ _ _ R J)).
assert(N:forall i off,w2n i<=cap ->off<32 ->order_slot order j<>node_field_word nodes i(n2w off))
by(intros i off I O;exact(order_away_node _ _ _ _ _ _ _ R I J O)).
unfold after_delete_links;destruct(bool_decide(leaf=load_table m tab 56)) eqn:E.
- unfold free_leaf_memory;rewrite put_away by(apply H;lia);rewrite put_away by(apply N;lia);rewrite put_away by(apply H;lia);reflexivity.
- assert(D:leaf<>load_table m tab 56) by(intro Eq;assert(bool_decide(leaf=load_table m tab 56)=true) by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D) as(P & G & S);unfold after_nonroot_repair,free_leaf_memory,relink_memory.
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact L|lia]).
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact P|lia]).
rewrite put_away;[rewrite put_away by(apply N;[exact S|lia]);reflexivity|].
unfold relink_address;lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;[apply H;lia|].
lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;apply N;[exact G|lia|exact G|lia].
Qed.
Theorem compacted_order_contents m tab leaf cap j:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n j<=cap ->
w2n leaf<=cap ->(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
selected_delete m tab leaf(order_slot order j)=
if bool_decide(pos=last) then m(order_slot order j) else
if bool_decide(j=pos) then Word moved else m(order_slot order j).
Proof.
intros nodes order pos last moved R P M J L Path;set(ready:=prepared_delete m tab leaf).
assert(Head:load_table ready tab 56=load_table m tab 56) by(exact(prepared_root_word _ _ _ cap R P M)).
lazymatch goal with |- _ = ?rhs =>change(after_delete_links ready tab nodes leaf(order_slot order j)=rhs) end.
rewrite(bounded_repair_keeps_order ready tab nodes order leaf cap j R J L ltac:(rewrite Head;intro Ne;exact(prepared_path_bounds _ _ _ cap R P M L (Path Ne)))).
unfold ready,prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
rewrite put_away by(exact(order_away_header tab nodes order cap j 24 R J ltac:(lia))).
unfold shuffled_from_input;fold order moved;unfold shuffled_memory;destruct(bool_decide(pos=last));[reflexivity|].
rewrite put_away by(exact(order_away_node tab nodes order cap moved j 16 R M J ltac:(lia))).
destruct(bool_decide(j=pos)) eqn:E.
- apply bool_decide_spec in E;subst j;apply put_at.
- apply put_away;intro Same;apply(f_equal w2n) in Same;destruct R as(_ & _ & OR).
rewrite(order_slot_unsigned _ _ _ OR J),(order_slot_unsigned _ _ _ OR P) in Same.
assert(Eq:j=pos) by(apply w2n_11;lia);assert(bool_decide(j=pos)=true) by(apply bool_decide_spec;exact Eq);congruence.
Qed.
End Qzd99.

Module Qzd9a.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd99.
Lemma node_lane_injective nodes cap (i j:word 64) x y:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
node_field_word nodes i(n2w x)=node_field_word nodes j(n2w y) ->i=j /\x=y.
Proof.
intros Room I J X Y Eq;apply(f_equal w2n) in Eq.
assert(Small:forall n,n<32 ->w2n(n2w n:word 64)=n) by(intros n N;rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
rewrite(bounded_node_field nodes i(n2w x)cap Room I ltac:(rewrite Small by exact X;exact X)),
(bounded_node_field nodes j(n2w y)cap Room J ltac:(rewrite Small by exact Y;exact Y)),!Small in Eq by assumption.
destruct(N.lt_trichotomy(w2n i)(w2n j)) as[Less|[Same|More]];try lia;split;[apply w2n_11;exact Same|lia].
Qed.
Definition child_lane off:=off=8 \/off=16.
Theorem repaired_child_word m tab nodes p g sib leaf cap i off:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->child_lane off ->
let changed:=if bool_decide(g=n2w 0) then false else
if bool_decide(theWord(m(node_field_word nodes g(n2w 8)))=p) then
bool_decide(i=g) && bool_decide(off=8) else bool_decide(i=g) && bool_decide(off=16) in
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i off=
if changed then sib else lookup_word m nodes i off.
Proof.
intros Sep P G S L I Lane changed;destruct Sep as(T & Safe & R).
assert(O:off<32) by(destruct Lane;lia).
assert(Off:w2n(n2w off:word 64)<32) by(destruct Lane as[->| ->];reflexivity).
assert(H:forall field,field<88 ->node_field_word nodes i(n2w off)<>(tab+n2w field)%w)
by(intros field B Eq;exact(header_outside_nodes tab nodes cap i(n2w off)field (conj T(conj Safe R)) I Off B (eq_sym Eq))).
assert(A:forall j,w2n j<=cap ->node_field_word nodes i(n2w off)<>node_field_word nodes j(n2w 0))
by(intros j J Eq;destruct(node_lane_injective nodes cap i j off 0 Safe I J O ltac:(lia) Eq);unfold child_lane in Lane;lia).
assert(Left:theWord(put_link m(node_field_word nodes sib(n2w 0))g(node_field_word nodes g(n2w 8)))=theWord(m(node_field_word nodes g(n2w 8)))).
{ rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap g sib 8 0 Safe G S ltac:(lia) ltac:(lia) Eq);lia]. }
unfold lookup_word,free_leaf_memory,relink_memory;rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact L);
rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact P).
unfold changed,relink_address;destruct(bool_decide(g=n2w 0)).
- rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact S);reflexivity.
- rewrite Left;destruct(bool_decide(theWord(m(node_field_word nodes g(n2w 8)))=p)).
all:lazymatch goal with |- context[bool_decide(?a = ?b) && bool_decide(?o = ?x)]=>destruct(bool_decide(a=b)) eqn:Ei;destruct(bool_decide(o=x)) eqn:Eo end.
all:cbn [andb];try solve[apply bool_decide_spec in Ei,Eo;subst;rewrite put_at;reflexivity].
all:rewrite put_away;[rewrite put_away by(apply A;exact S);reflexivity|].
all:intro Eq;lazymatch type of Eq with _ = node_field_word ?ns ?gr (n2w ?x) =>destruct(node_lane_injective nodes cap i g off x Safe I G O ltac:(lia) Eq) as[Di Do] end;
assert(bool_decide(i=g)=true) by(apply bool_decide_spec;assumption);
match type of Do with ?o = ?x =>assert(bool_decide(off=x)=true) by(apply bool_decide_spec;assumption) end;congruence.
Qed.
End Qzd9a.

Module Qzd9b.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd99.
Definition indexed_order_entries (m:repair_memory) nodes order (current:word 64) (live:word 64->Prop) (tag:word 64->word 64) bits:=
forall j,w2n j<w2n current ->exists i,m(order_slot order j)=Word i /\live i /\tag i=bits /\lookup_word m nodes i 16=j.
Theorem compacted_order_survivors m tab leaf cap current live tag bits (parent:word 64):
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->w2n current<=cap ->
array_ranges tab nodes order cap ->w2n leaf<=cap ->w2n pos<=cap ->
(forall i,live i ->w2n i<=cap) ->tag parent<>bits ->
indexed_order_entries m nodes order current live tag bits ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
forall j,w2n j<w2n(current-n2w 1)%w ->exists k,
selected_delete m tab leaf(order_slot order j)=Word k /\live k /\tag k=bits /\k<>parent /\k<>leaf.
Proof.
intros nodes order pos Count Positive Cap R L P Bounds Internal Entries Path j J.
set(last:=(current-n2w 1)%w) in *.
assert(Small:w2n last<w2n current) by exact(positive_word_predecessor current Positive).
destruct(Entries last Small) as(moved & Last & ML & MT & MP).
destruct(Entries j ltac:(lia)) as(old & Old & OL & OT & OP).
assert(M:w2n(theWord(m(order_slot order(load_table m tab 24-n2w 1)%w)))<=cap) by(rewrite Count;fold last;rewrite Last;exact(Bounds moved ML)).
pose proof(compacted_order_contents m tab leaf cap j R P M ltac:(lia) L Path) as Result.
fold nodes order in Result;fold pos in Result;rewrite Count in Result;fold last in Result;rewrite Last in Result.
destruct(bool_decide(pos=last)) eqn:Same.
- apply bool_decide_spec in Same;exists old;rewrite Result,Old;split;[reflexivity|split;[exact OL|split;[exact OT|split]]].
+ intro Eq;subst old;contradiction.
+ intro Eq;subst old;change(pos=j) in OP;assert(j=last) by congruence;rewrite H in J;lia.
- destruct(bool_decide(j=pos)) eqn:At.
+ apply bool_decide_spec in At;exists moved;rewrite Result;repeat split;try assumption;try reflexivity;intro Eq;subst moved;try congruence.
change(pos=last) in MP;assert(j=last) by congruence;rewrite H in J;lia.
+ exists old;rewrite Result,Old;repeat split;try assumption;try reflexivity;intro Eq;subst old;try congruence.
assert(j=pos) by(symmetry;exact OP);assert(bool_decide(j=pos)=true) by(apply bool_decide_spec;assumption);congruence.
Qed.
End Qzd9b.

Module Qzd9c.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd99.
Import Qzd9a Qzd9b.
Lemma prepared_other_field m tab leaf cap i off:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
let last:=(load_table m tab 24-n2w 1)%w in let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
(i<>moved \/off<>16) ->lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off.
Proof.
intros nodes order pos last moved R P M I O Dist.
pose proof(range_nodes_separated _ _ _ _ R) as Sep.
assert(Width:w2n(n2w off:word 64)<32) by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64) with 18446744073709551616;lia]).
pose proof(header_outside_nodes tab nodes cap i(n2w off)24 Sep I Width ltac:(lia)) as Head.
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold lookup_word;rewrite put_away by congruence;unfold shuffled_from_input;fold order moved;unfold shuffled_memory.
destruct(bool_decide(pos=last));[reflexivity|].
rewrite put_away;[rewrite put_away by(exact(proj1(compacted_node_separate _ _ _ _ _ _ _ _ R I M P O)));reflexivity|].
intro Eq;destruct(node_lane_injective nodes cap i moved off 16 (proj1(proj2 Sep)) I M O ltac:(lia) Eq);tauto.
Qed.
Theorem prepared_internal_children m tab leaf cap current bits live tag i:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n i<=cap ->tag i<>bits ->
(forall j,live j ->w2n j<=cap) ->indexed_order_entries m nodes order current live tag bits ->
forall off,child_lane off ->
lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off.
Proof.
intros nodes order pos Count Positive R P I Internal Bound Slots off Lane.
destruct(Slots _ (positive_word_predecessor current Positive)) as(moved & Cell & L & Tag & _).
apply(prepared_other_field m tab leaf cap i off);fold nodes order pos;rewrite ?Count,?Cell;try assumption.
- exact(Bound moved L).
- destruct Lane;lia.
- left;change(i<>moved);intro E;subst i;contradiction.
Qed.
End Qzd9c.

Module Qzd9d.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd99.
Import Qzd9a.
Definition splice_changed (m:repair_memory) nodes p g i off:=
if bool_decide(g=n2w 0) then false else
if bool_decide(lookup_word m nodes g 8=p) then bool_decide(i=g) && bool_decide(off=8)
else bool_decide(i=g) && bool_decide(off=16).
Lemma splice_changed_spec m nodes p g i off:
child_lane off ->i<>n2w 0 ->
(lookup_word m nodes i off=p ->i=g) ->
(g<>n2w 0 ->lookup_word m nodes g 8<>lookup_word m nodes g 16 /\
(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)) ->
splice_changed m nodes p g i off=bool_decide(lookup_word m nodes i off=p).
Proof.
intros Lane NZ Back Edges;unfold splice_changed;destruct(bool_decide(g=n2w 0)) eqn:G.
- symmetry;destruct(bool_decide(lookup_word m nodes i off=p)) eqn:Found;[|reflexivity].
apply bool_decide_spec in Found,G;specialize(Back Found);congruence.
- assert(Live:g<>n2w 0) by(intro Eq;assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;assumption);congruence).
destruct(Edges Live) as(Dist & Edge).
destruct(bool_decide(i=g)) eqn:I.
+ apply bool_decide_spec in I;subst i;destruct Lane as[->| ->];
destruct(bool_decide(lookup_word m nodes g 8=p)) eqn:A;
destruct(bool_decide(lookup_word m nodes g 16=p)) eqn:B;try reflexivity;
try (apply bool_decide_spec in A);try(apply bool_decide_spec in B);try congruence.
all:destruct Edge as[H|H];match type of H with ?P=>assert(bool_decide P=true) by(apply bool_decide_spec;exact H) end;congruence.
+ destruct(bool_decide(lookup_word m nodes i off=p)) eqn:Found.
* apply bool_decide_spec in Found;assert(bool_decide(i=g)=true) by(apply bool_decide_spec;auto);congruence.
* destruct(bool_decide(lookup_word m nodes g 8=p));reflexivity.
Qed.
End Qzd9d.

Module Qzd9e.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Lemma tag_outside_journal tab nodes order cap i:
array_ranges tab nodes order cap ->w2n i<=cap ->
~journal_cell tab nodes order cap(node_field_word nodes i(n2w 24)).
Proof.
intros R I [(off & F & E)|[(j & off & J & F & E)|(j & J & E)]].
- apply (header_outside_nodes tab nodes cap i(n2w 24)off(range_nodes_separated _ _ _ _ R) I ltac:(reflexivity) ltac:(destruct F as[->|[->| ->]];lia));symmetry;exact E.
- destruct R as(T & N & O);assert(Safe:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
apply(f_equal w2n) in E;rewrite(bounded_node_field nodes i(n2w 24)cap Safe I ltac:(reflexivity)) in E.
assert(S:w2n(n2w off:word 64)<24) by(destruct F as[->|[->| ->]];reflexivity).
rewrite(bounded_node_field nodes j(n2w off)cap Safe J ltac:(lia)) in E;change(w2n(n2w 24:word 64)) with 24 in E.
destruct(N.lt_trichotomy(w2n i)(w2n j)) as[Less|[Same|More]];lia.
- exact(proj1(compacted_node_separate _ _ _ _ i i j 24 R I I J ltac:(lia)) E).
Qed.
Theorem indexed_delete_tag {F}(s:state 64 F) tab nodes order root bytes current cap live tag leaf i:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->w2n i<=cap ->
selected_delete(memory s)tab leaf(node_field_word nodes i(n2w 24))=memory s(node_field_word nodes i(n2w 24)).
Proof.
intros Table L T Positive I.
set(a:=node_field_word nodes i(n2w 24)).
apply(indexed_delete_frame s tab nodes order root bytes current cap live tag leaf
(word_points_to a(memory s a)) Table L T Positive).
- intros b Eq W;change(b=a) in Eq;subst b;exact(tag_outside_journal _ _ _ _ _ (proj1 Table) I W).
- reflexivity.
Qed.
End Qzd9e.

Module Qzd9f.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Record journal_parent_links(m:repair_memory) nodes root bits (live:word 64->Prop)(tag:word 64->word 64):Prop:={
journal_live_nonzero:forall i,live i ->i<>n2w 0;
journal_root_parent:lookup_word m nodes root 0=n2w 0;
journal_children_back:branch_backlinks m nodes bits live tag;
journal_children_distinct:forall i,live i ->tag i<>bits ->lookup_word m nodes i 8<>lookup_word m nodes i 16;
journal_parent_edge:forall i,live i ->i<>root -> let p:=lookup_word m nodes i 0 in
live p /\tag p<>bits /\(lookup_word m nodes p 8=i \/lookup_word m nodes p 16=i)
}.
Lemma journal_sibling_role {F}(s:state 64 F) nodes root bits live tag leaf:
ordered_nodes s nodes bits live tag ->
journal_parent_links(memory s)nodes root bits live tag ->live leaf ->leaf<>root ->
let p:=lookup_word(memory s)nodes leaf 0 in let sibling:=repair_sibling(memory s)nodes leaf p in
live p /\tag p<>bits /\bypass_live live p leaf sibling /\w2n(tag p)<w2n(tag sibling).
Proof.
intros Ord Links L Nonroot p sib;destruct Links as[NZ RP Back Dist Parent].
destruct(Parent leaf L Nonroot) as(P & Internal & Edge);fold p in P,Internal,Edge.
split;[exact P|split;[exact Internal|]].
destruct(Ord p P) as(_ & _ & Kids);destruct(Kids Internal) as(l & h & A & B & LL & HH & SL & SH).
pose proof(read_valid_lookup_field _ _ _ _ _ A) as Left;pose proof(read_valid_lookup_field _ _ _ _ _ B) as Right.
specialize(Dist p P Internal);rewrite Left,Right in Dist,Edge.
unfold sib,repair_sibling;change(theWord(memory s(node_field_word nodes p(n2w 8)))) with(lookup_word(memory s)nodes p 8);
change(theWord(memory s(node_field_word nodes p(n2w 16)))) with(lookup_word(memory s)nodes p 16);rewrite Left,Right.
destruct(bool_decide(l=leaf)) eqn:Hit.
- apply bool_decide_spec in Hit;split;[split;[exact HH|split;[intro E;rewrite E in SH;lia|congruence]]|exact SH].
- assert(D:l<>leaf) by(intro X;assert(bool_decide(l=leaf)=true) by(apply bool_decide_spec;assumption);congruence).
split;[split;[exact LL|split;[intro E;rewrite E in SL;lia|exact D]]|exact SL].
Qed.
End Qzd9f.

Module Qzda0.
Import Base Classical.
Import words.
Import panSem.
Import Qzd9f Qz15a Qzd80 Qz849 Qz83a Qz157 Qzd98.
Open Scope N_scope.

Theorem relocated_journal_parents {F} (s:state 64 F) (m:repair_memory) nodes moved root bits live tag :
journal_parent_links (memory s) nodes root bits live tag ->
ordered_nodes s nodes bits live tag ->live root ->
(forall i off,live i ->off<32 -> m(node_field_word moved i(n2w off))=memory s(node_field_word nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros [NZ Top Back Dist Parent] Ord Root Same.
assert(Field:forall i off,live i ->off<32 ->lookup_word m moved i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root eq_refl);exact Top.
- intros i off L Int Lane;assert(Fit:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
Qed.
End Qzda0.

Module Qzda1.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd99.
Import Qzd9a.
Lemma unchanged_repair_field m tab nodes p g sib leaf cap i off:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
off<32 ->(i<>p \/off<>0) ->(i<>leaf \/off<>0) ->
(g=n2w 0 \/i<>g \/(off<>8 /\off<>16)) ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i off=
lookup_word(put_link m(node_field_word nodes sib(n2w 0))g)nodes i off.
Proof.
intros Sep P G S L I O NP NL NG;pose proof(proj1(proj2 Sep)) as Safe.
assert(W:w2n(n2w off:word 64)<32) by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64) with 18446744073709551616;lia]).
assert(H:forall field,field<88 ->node_field_word nodes i(n2w off)<>(tab+n2w field)%w)
by(intros f F Eq;exact(header_outside_nodes tab nodes cap i(n2w off) f Sep I W F(eq_sym Eq))).
assert(N:forall j y,w2n j<=cap ->y<32 ->(i<>j \/off<>y) ->
node_field_word nodes i(n2w off)<>node_field_word nodes j(n2w y))
by(intros j y J Y Ne Eq;destruct(node_lane_injective nodes cap i j off y Safe I J O Y Eq);tauto).
unfold lookup_word,free_leaf_memory,relink_memory.
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact L|lia|exact NL]).
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact P|lia|exact NP]).
rewrite put_away;[reflexivity|];unfold relink_address;destruct(bool_decide(g=n2w 0)) eqn:E;[apply H;lia|].
assert(NZ:g<>n2w 0) by(intro X;assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;assumption);congruence).
lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;apply N;first[exact G|lia|tauto].
Qed.
Theorem repaired_parent m tab nodes p g sib leaf cap i:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
i<>p ->i<>leaf ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i 0=
if bool_decide(i=sib) then g else lookup_word m nodes i 0.
Proof.
intros Sep P G S L I DP DL;rewrite(unchanged_repair_field _ _ _ _ _ _ _ cap i 0 Sep P G S L I ltac:(lia) (or_introl DP)(or_introl DL)ltac:(right;right;split;discriminate)).
unfold lookup_word;destruct(bool_decide(i=sib)) eqn:E;[apply bool_decide_spec in E;subst i;rewrite put_at;reflexivity|].
rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap i sib 0 0 (proj1(proj2 Sep)) I S ltac:(lia)ltac:(lia) Eq) as[D _];
assert(bool_decide(i=sib)=true) by(apply bool_decide_spec;assumption);congruence].
Qed.
Theorem repaired_leaf_position m tab nodes p g sib leaf cap i:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
(g=n2w 0 \/i<>g) ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i 16=lookup_word m nodes i 16.
Proof.
intros Sep P G S L I DG;rewrite(unchanged_repair_field _ _ _ _ _ _ _ cap i 16 Sep P G S L I ltac:(lia) ltac:(right;discriminate) ltac:(right;discriminate)ltac:(tauto)).
unfold lookup_word;rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap i sib 16 0 (proj1(proj2 Sep)) I S ltac:(lia)ltac:(lia) Eq);lia].
Qed.
End Qzda1.

Module Qzda2.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd99.
Import Qzd9a.
Theorem repaired_root m tab nodes p g sib leaf cap:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->
load_table(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)tab 56=
if bool_decide(g=n2w 0) then sib else load_table m tab 56.
Proof.
intros Sep P G S L;assert(A:forall i off,w2n i<=cap ->w2n off<32 ->
(tab+n2w 56)%w<>node_field_word nodes i off)
by(intros i off I O;exact(header_outside_nodes tab nodes cap i off 56 Sep I O ltac:(lia))).
unfold load_table,free_leaf_memory,relink_memory.
rewrite put_away by frame_offsets;rewrite put_away by(apply A;[exact L|reflexivity]);
rewrite put_away by frame_offsets;rewrite put_away by(apply A;[exact P|reflexivity]).
unfold relink_address;destruct(bool_decide(g=n2w 0));[rewrite put_at;reflexivity|].
lazymatch goal with |- context[put_link _ (if ?e then _ else _) _ _]=>destruct e end;
rewrite put_away by(apply A;[exact G|reflexivity]);rewrite put_away by(apply A;[exact S|reflexivity]);reflexivity.
Qed.
Theorem freed_root m tab nodes leaf cap:
nodes_separate tab nodes cap ->w2n leaf<=cap ->
load_table(free_leaf_memory(put_link m(tab+n2w 56)%w(n2w 0))tab nodes leaf)tab 56=n2w 0.
Proof. intros S B;unfold load_table,free_leaf_memory;rewrite put_away by frame_offsets;
rewrite put_away by(exact(header_outside_nodes tab nodes cap leaf(n2w 0)56 S B ltac:(reflexivity) ltac:(lia)));
rewrite put_at;reflexivity. Qed.
End Qzda2.

Module Qzda3.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Import Qzd9f.
Definition bypass_root (root p sibling:word 64):=if bool_decide(root=p) then sibling else root.
Definition reroute_parent (sibling grand i old:word 64):=if bool_decide(i=sibling) then grand else old.
Lemma bypass_same p sibling:bypass_child p sibling p=sibling.
Proof. unfold bypass_child;destruct(bool_decide(p=p)) eqn:E;[reflexivity|assert(bool_decide(p=p)=true) by(apply bool_decide_spec;reflexivity);congruence]. Qed.
Lemma bypass_other p sibling c:c<>p ->bypass_child p sibling c=c.
Proof. intro D;unfold bypass_child;destruct(bool_decide(c=p)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. Qed.
Theorem bypass_parent_links m after nodes root bits live tag leaf p sib g:
journal_parent_links m nodes root bits live tag ->live root ->live leaf ->leaf<>root ->tag leaf=bits ->
lookup_word m nodes leaf 0=p ->lookup_word m nodes p 0=g ->
bypass_live live p leaf sib ->lookup_word m nodes sib 0=p ->
((lookup_word m nodes p 8=leaf /\lookup_word m nodes p 16=sib) \/
(lookup_word m nodes p 8=sib /\lookup_word m nodes p 16=leaf)) ->
(forall i off,live i ->tag i<>bits ->child_lane off ->live(lookup_word m nodes i off)) ->
(forall i,bypass_live live p leaf i ->lookup_word after nodes i 0=reroute_parent sib g i(lookup_word m nodes i 0)) ->
(forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child p sib(lookup_word m nodes i off)) ->
journal_parent_links after nodes (bypass_root root p sib) bits (bypass_live live p leaf)tag.
Proof.
intros Links Root L NR Leaf Pl Pg Sib Ps Pair ChildLive Par Ch.
destruct Links as[NZ Rp Back Dist Parent].
destruct(Parent leaf L NR) as(P & PI & AtParent);rewrite Pl in P,PI,AtParent.
pose proof Sib as(SL & SP & SD).
assert(Grole:p<>root ->bypass_live live p leaf g /\tag g<>bits /\(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)).
{ intro Ne;destruct(Parent p P Ne) as(GL & GI & E);rewrite Pg in GL,GI,E.
assert(GP:g<>p).
{ intro Eq;subst g;destruct E as[E|E];assert(B:=Dist p P PI);
destruct Pair as[(A & B')|(A & B')];congruence. }
split;[split;[exact GL|split;[exact GP|congruence]]|auto]. }
assert(NonLeaf:forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word m nodes i off<>leaf /\lookup_word m nodes i off<>sib).
{ intros i off(V & Ne & _) Internal Lane;pose proof(Back i off V Internal Lane) as B;split;intro Eq;rewrite Eq in B;congruence. }
assert(Changed:forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
let c:=lookup_word m nodes i off in
bypass_live live p leaf(bypass_child p sib c) /\ lookup_word after nodes(bypass_child p sib c)0=i).
{ intros i off Keep Internal Lane c;destruct(NonLeaf i off Keep Internal Lane) as(NL & NS).
pose proof(Back i off(proj1 Keep)Internal Lane) as B;fold c in B,NL,NS.
destruct(classical_dec(c=p)) as[Eq|D].
- rewrite Eq,bypass_same in *;split;[exact Sib|rewrite(Par sib Sib);unfold reroute_parent;destruct(bool_decide(sib=sib)) eqn:S].
+ congruence.
+ assert(bool_decide(sib=sib)=true) by(apply bool_decide_spec;reflexivity);congruence.
- rewrite bypass_other by exact D;assert(K:bypass_live live p leaf c) by(split;[exact(ChildLive i off(proj1 Keep)Internal Lane)|auto]).
split;[exact K|rewrite(Par c K);unfold reroute_parent;destruct(bool_decide(c=sib)) eqn:E;[apply bool_decide_spec in E;contradiction|exact B]]. }
constructor.
- intros i K;exact(NZ i(proj1 K)).
- unfold bypass_root;destruct(bool_decide(root=p)) eqn:E.
+ apply bool_decide_spec in E;rewrite(Par sib Sib);unfold reroute_parent;destruct(bool_decide(sib=sib)) eqn:D;[congruence|assert(bool_decide(sib=sib)=true) by(apply bool_decide_spec;reflexivity);congruence].
+ assert(K:bypass_live live p leaf root) by(split;[exact Root|split;[intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;assumption);congruence|congruence]]).
rewrite(Par root K);unfold reroute_parent;destruct(bool_decide(root=sib)) eqn:D;[apply bool_decide_spec in D;exfalso;apply(NZ p P);congruence|exact Rp].
- intros i off K Internal Lane;rewrite(Ch i off K Internal Lane);exact(proj2(Changed i off K Internal Lane)).
- intros i K Internal;rewrite(Ch i 8 K Internal(or_introl eq_refl)),(Ch i 16 K Internal(or_intror eq_refl)).
destruct(NonLeaf i 8 K Internal(or_introl eq_refl)) as(_ & A);destruct(NonLeaf i 16 K Internal(or_intror eq_refl)) as(_ & B).
pose proof(Dist i(proj1 K)Internal);unfold bypass_child;destruct(bool_decide(lookup_word m nodes i 8=p)) eqn:X;destruct(bool_decide(lookup_word m nodes i 16=p)) eqn:Y;try(apply bool_decide_spec in X);try(apply bool_decide_spec in Y);congruence.
- intros i K NotRoot;pose proof K as(V & NP & NL);rewrite(Par i K);unfold reroute_parent.
destruct(bool_decide(i=sib)) eqn:E.
+ apply bool_decide_spec in E;assert(D:p<>root) by(intro X;unfold bypass_root in NotRoot;assert(bool_decide(root=p)=true) as Q by(apply bool_decide_spec;congruence);rewrite Q in NotRoot;contradiction).
destruct(Grole D) as(GK & GI & GE);split;[exact GK|split;[exact GI|]].
rewrite(Ch g 8 GK GI(or_introl eq_refl)),(Ch g 16 GK GI(or_intror eq_refl));destruct GE as[->| ->];rewrite bypass_same;auto.
+ assert(NS:i<>sib) by(intro X;assert(bool_decide(i=sib)=true) by(apply bool_decide_spec;assumption);congruence).
assert(IR:i<>root).
{ intro X;unfold bypass_root in NotRoot;destruct(bool_decide(root=p)) eqn:B;[apply bool_decide_spec in B|];congruence. }
destruct(Parent i V IR) as(Q & QI & Edge);set(q:=lookup_word m nodes i 0) in *.
assert(QP:q<>p) by(intro X;rewrite X in Edge;destruct Pair as[(A & B)|(A & B)];destruct Edge;congruence).
assert(QK:bypass_live live p leaf q) by(split;[exact Q|split;congruence]).
split;[exact QK|split;[exact QI|]];rewrite(Ch q 8 QK QI(or_introl eq_refl)),(Ch q 16 QK QI(or_intror eq_refl)).
destruct Edge as[Eleft|Eright];[left;rewrite Eleft|right;rewrite Eright];apply bypass_other;exact NP.
Qed.
End Qzda3.

Module Qzda4.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Import Qzd9f Qzd9b.
Import Qzda1 Qzda2 Qzda3.
Theorem indexed_nonroot_effect {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in let sib:=repair_sibling m nodes leaf p in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
let g:=lookup_word m nodes p 0 in let after:=selected_delete m tab leaf in
load_table after tab 56=bypass_root root p sib /\
(forall i,bypass_live live p leaf i ->lookup_word after nodes i 0=reroute_parent sib g i(lookup_word m nodes i 0)) /\
(forall i,live i ->tag i=bits ->lookup_word after nodes i 16=lookup_word(prepared_delete m tab leaf)nodes i 16) /\
(forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child p sib(lookup_word m nodes i off)).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
pose proof Tree as(Order & RootLive & Idx & Leaves).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
destruct(journal_sibling_role s nodes root bits live tag leaf Order Links L Nonroot) as(P & IP & Sib & Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=lookup_word m nodes p 0).
set(ready:=prepared_delete m tab leaf).
destruct(Leaves leaf L Leaf) as(PB & _);change(w2n(lookup_word m nodes leaf 16)<=cap) in PB.
destruct(Entries _ (positive_word_predecessor current Pos)) as(moved & Cell & ML & MT & MP).
assert(M:w2n(theWord(m(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite Cell;exact(Idx _ ML)).
assert(Head:load_table ready tab 56=root) by(rewrite <-H;apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->lookup_word ready nodes i 0=lookup_word m nodes i 0).
{ intros i I;rewrite <-N;apply(prepared_other_field _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->child_lane off ->lookup_word ready nodes i off=lookup_word m nodes i off).
{ intros i off V Internal Lane;rewrite <-N;apply(prepared_internal_children _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:repair_sibling ready nodes leaf p=sib).
{ unfold sib,repair_sibling;change(theWord(ready(node_field_word nodes p(n2w 8)))) with(lookup_word ready nodes p 8);
change(theWord(ready(node_field_word nodes p(n2w 16)))) with(lookup_word ready nodes p 16);
rewrite(Kid _ 8 P IP (or_introl eq_refl)),(Kid _ 16 P IP (or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g /\tag g<>bits /\(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap) by(destruct(classical_dec(g=n2w 0)) as[->|D];[apply N.le_0_l|exact(Idx _ (proj1(Grole D)))]).
assert(Final:selected_delete m tab leaf=free_leaf_memory(relink_memory ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with |- _ = ?rhs =>change(after_delete_links ready tab (load_table m tab 40) leaf=rhs) end;rewrite N;unfold after_delete_links;rewrite Head.
destruct(bool_decide(leaf=root)) eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold after_nonroot_repair;fold (lookup_word ready nodes leaf 0);rewrite(Pr leaf (Idx _ L));
fold p;fold (lookup_word ready nodes p 0);rewrite(Pr p (Idx _ P));fold g.
lazymatch goal with |- _ = ?rhs =>change(free_leaf_memory(relink_memory ready tab nodes p g (repair_sibling ready nodes leaf p))tab nodes leaf=rhs) end;rewrite SibReady;reflexivity. }
cbv zeta;split.
- rewrite Final,(repaired_root _ _ _ _ _ _ _ cap (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L)),Head.
unfold bypass_root;destruct(bool_decide(root=p)) eqn:B;destruct(bool_decide(g=n2w 0)) eqn:E;try reflexivity.
+ apply bool_decide_spec in B;assert(Q:g=n2w 0) by(unfold g;rewrite <-B;exact RootPar).
assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;exact Q);congruence.
+ apply bool_decide_spec in E;assert(D:p<>root) by(intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;congruence);congruence).
destruct(Parent p P D) as(GV & _);exfalso;apply(NZ g GV);exact E.
- split.
+ intros i(V & NP & NL);rewrite Final,(repaired_parent _ _ _ _ _ _ _ cap i (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib))(Idx _ L)(Idx _ V) NP NL),(Pr i (Idx _ V));reflexivity.
+ split.
* intros i V It;rewrite Final;apply(repaired_leaf_position _ _ _ _ _ _ _ cap i (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L) (Idx _ V)).
destruct(classical_dec(g=n2w 0));[auto|right;intro Eq;destruct(Grole n) as(_ & GI & _);congruence].
* intros i off(V & _ & _) Internal Lane;rewrite Final.
rewrite(repaired_child_word ready tab nodes p g sib leaf cap i off (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L) (Idx _ V) Lane).
change((if splice_changed ready nodes p g i off then sib else lookup_word ready nodes i off)=bypass_child p sib (lookup_word m nodes i off));rewrite(splice_changed_spec ready nodes p g i off Lane (NZ _ V)).
-- rewrite(Kid i off V Internal Lane);reflexivity.
-- rewrite(Kid i off V Internal Lane);intro Child;pose proof(Back i off V Internal Lane) as B;rewrite Child in B;symmetry;exact B.
-- intro G;destruct(Grole G) as(GV & GI & Edge);rewrite(Kid g 8 GV GI (or_introl eq_refl)),(Kid g 16 GV GI (or_intror eq_refl));auto.
Qed.
Theorem indexed_nonroot_splice {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in let sib:=repair_sibling m nodes leaf p in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
ordered_nodes(set_memory(selected_delete m tab leaf)s) nodes bits (bypass_live live p leaf)tag.
Proof.
intros m bits p sib T Links Entries Pos L Tag D.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Order & _ & Bounds & _) & _).
destruct(journal_sibling_role s nodes root bits live tag leaf Order Links L D) as(_ & _ & S & Strict).
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(_ & _ & _ & Kids).
apply(ordered_after_bypass s _ nodes bits live tag p sib leaf Order (journal_children_back _ _ _ _ _ _ Links) eq_refl S Strict).
- intros i V;unfold lookup_word,m;rewrite(indexed_delete_tag s tab nodes order root bytes current cap live tag leaf i T L Tag Pos (Bounds i V)).
exact(read_valid_lookup_field _ _ _ _ _ (proj1(Order i V))).
- exact Kids.
Qed.
End Qzda4.

Module Qzda5.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd99 Qz64.
Lemma stable_journal_header tab nodes order cap f:
array_ranges tab nodes order cap ->f<88 ->f<>24 ->f<>56 ->f<>72 ->
~journal_cell tab nodes order cap(tab+n2w f)%w.
Proof.
intros R F A B C [(off & D & E)|[(j & off & J & D & E)|(j & J & E)]].
- destruct D as[->|[->| ->]];apply offset_equal in E;try congruence;change(dimword 64) with 18446744073709551616;lia.
- exact(header_outside_nodes tab nodes cap j(n2w off) f (range_nodes_separated _ _ _ _ R) J ltac:(destruct D as[->|[->| ->]];reflexivity) F E).
- exact(order_away_header tab nodes order cap j f R J F (eq_sym E)).
Qed.
Theorem indexed_delete_stable_header {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf f:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
f<88 ->f<>24 ->f<>56 ->f<>72 ->
selected_delete(memory s)tab leaf(tab+n2w f)%w=memory s(tab+n2w f)%w.
Proof.
intros T L Tag Pos F0 A B C;set(a:=(tab+n2w f)%w).
apply(indexed_delete_frame s tab nodes order root bytes current cap live tag leaf (word_points_to a(memory s a)) T L Tag Pos).
- intros b Eq Inside;change(b=a) in Eq;subst b;exact(stable_journal_header tab nodes order cap f (proj1 T)F0 A B C Inside).
- reflexivity.
Qed.
End Qzda5.

Module Qzda6.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.

Import Qzd9a Qzd9b.
Import Qzd9c Qzd99.
Lemma prepared_moved_position m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
let last:=(load_table m tab 24-n2w 1)%w in let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n moved<=cap ->pos<>last ->
lookup_word(prepared_delete m tab leaf)nodes moved 16=pos.
Proof.
intros nodes order pos last moved R M Ne.
pose proof(header_outside_nodes tab nodes cap moved(n2w 16)24 (range_nodes_separated _ _ _ _ R) M ltac:(reflexivity)ltac:(lia)) as H.
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold lookup_word;rewrite put_away by congruence;unfold shuffled_from_input;fold order moved;unfold shuffled_memory.
destruct(bool_decide(pos=last)) eqn:E;[apply bool_decide_spec in E;contradiction|rewrite put_at;reflexivity].
Qed.
Theorem compacted_order_inverse m tab leaf current cap live tag bits j k:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->w2n current<=cap ->array_ranges tab nodes order cap ->
w2n leaf<=cap ->w2n pos<=cap ->(forall i,live i ->w2n i<=cap) ->
indexed_order_entries m nodes order current live tag bits ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
w2n j<w2n(current-n2w 1)%w ->selected_delete m tab leaf(order_slot order j)=Word k ->
lookup_word(prepared_delete m tab leaf)nodes k 16=j.
Proof.
intros nodes order pos C Pos Size R L P Bound Entries Path J Read;set(last:=(current-n2w 1)%w) in *.
pose proof(positive_word_predecessor current Pos) as Last;fold last in Last.
destruct(Entries last Last) as(moved & End & ML & MT & MP).
destruct(Entries j ltac:(lia)) as(old & Pre & OL & OT & OP).
assert(M:w2n(theWord(m(order_slot order(load_table m tab 24-n2w 1)%w)))<=cap) by(rewrite C;fold last;rewrite End;exact(Bound _ ML)).
assert(Other:old<>moved) by(intro E;rewrite E,MP in OP;rewrite <-OP in J;lia).
pose proof(compacted_order_contents m tab leaf cap j R P M ltac:(lia) L Path) as View.
fold nodes order in View;fold pos in View;rewrite C in View;fold last in View;rewrite End in View.
assert(OldPos:lookup_word(prepared_delete m tab leaf) nodes old 16=j).
{ rewrite <-OP;unfold nodes;apply(prepared_other_field _ _ _ cap);fold nodes order pos;try assumption.
- exact(Bound _ OL).
- lia.
- left;rewrite C;fold last;rewrite End;exact Other. }
destruct(bool_decide(pos=last)) eqn:Same.
- rewrite Read,Pre in View;injection View as ->;exact OldPos.
- destruct(bool_decide(j=pos)) eqn:At.
+ apply bool_decide_spec in At;rewrite Read in View;injection View as ->;rewrite At;pose proof(prepared_moved_position m tab leaf cap R M) as Move;fold nodes order pos in Move;rewrite C in Move;fold last in Move;rewrite End in Move;apply Move;intro E;assert(bool_decide(pos=last)=true) by(apply bool_decide_spec;exact E);congruence.
+ rewrite Read,Pre in View;injection View as ->;exact OldPos.
Qed.
End Qzda6.

Module Qzda7.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Import Qzd9f Qzd9b.
Import Qzda1 Qzda2 Qzda3.
Import Qzda4.
Theorem indexed_nonroot_parents {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
journal_parent_links(selected_delete m tab leaf)nodes(load_table(selected_delete m tab leaf)tab 56)
bits(bypass_live live p leaf)tag.
Proof.
intros m bits p T Links Entries Pos L Tag D.
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(R & Par & _ & Ch);fold m p in R,Par,Ch;rewrite R.
set(sib:=repair_sibling m nodes leaf p);set(g:=lookup_word m nodes p 0).
pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Ord & Root & _) & _).
destruct(journal_sibling_role s nodes root bits live tag leaf Ord Links L D) as(P & PI & S & _).
fold m p sib in P,PI,S,Par,Ch.
pose proof Links as K;destruct K as[NZ RP Back Dist Parent].
destruct(Parent leaf L D) as(_ & _ & E);fold p in E.
assert(Pair:(lookup_word m nodes p 8=leaf /\lookup_word m nodes p 16=sib) \/
(lookup_word m nodes p 8=sib /\lookup_word m nodes p 16=leaf)).
{ unfold sib,repair_sibling;change(theWord(m(node_field_word nodes p(n2w 8)))) with(lookup_word m nodes p 8).
destruct(bool_decide(lookup_word m nodes p 8=leaf)) eqn:Hit.
- apply bool_decide_spec in Hit;left;auto.
- assert(Ne:lookup_word m nodes p 8<>leaf) by(intro X;assert(bool_decide(lookup_word m nodes p 8=leaf)=true) by(apply bool_decide_spec;assumption);congruence).
right;split;[reflexivity|tauto]. }
apply(bypass_parent_links m (selected_delete m tab leaf)nodes root bits live tag leaf p sib g Links Root L D Tag eq_refl eq_refl S).
- destruct Pair as[[_ A]|[A _]];[rewrite <-A;apply Back;first[assumption|right;reflexivity]|rewrite <-A;apply Back;first[assumption|left;reflexivity]].
- exact Pair.
- intros i off V Int Lane;destruct(Ord i V) as(_ & _ & Next);destruct(Next Int) as(l & h & A & B & LL & HH & _).
unfold m;destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A)|rewrite(read_valid_lookup_field _ _ _ _ _ B)];assumption.
- exact Par.
- exact Ch.
Qed.
End Qzda7.

Module Qzda8.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Import Qzd9f Qzd9b.
Import Qzda1 Qzda2 Qzda3.
Import Qzda4.
Import Qzda6.
Theorem nonroot_surviving_ordinals {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
indexed_order_entries(selected_delete m tab leaf) nodes order (current-n2w 1)%w (bypass_live live p leaf) tag bits /\
forall i,bypass_live live p leaf i ->tag i=bits ->w2n(lookup_word(selected_delete m tab leaf)nodes i 16)<=cap.
Proof.
intros m bits p T Links Entries Pos L Tag D;pose proof T as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & _).
pose proof Tree as(_ & _ & Idx & Leaves).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(C:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
pose proof(proj1(Leaves leaf L Tag)) as P;change(w2n(lookup_word m nodes leaf 16)<=cap) in P.
pose proof(rollback_tree_links s nodes root bits cap live tag leaf Tree L Tag D) as Path;change(bounded_delete_links m nodes leaf cap) in Path.
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(_ & _ & LeafPos & _);fold m bits in LeafPos.
destruct(Entries _ (positive_word_predecessor current Pos)) as(moved & End & ML & MT & MP).
assert(M:w2n(theWord(m(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite End;exact(Idx _ ML)).
destruct(journal_parent_edge _ _ _ _ _ _ Links leaf L D) as(_ & PI & _);fold p in PI.
split.
- intros j J.
pose proof(compacted_order_survivors m tab leaf cap current live tag bits p) as Q;rewrite N,O,C in Q.
destruct(Q eq_refl Pos Cap R (Idx _ L) P Idx PI Entries (fun _=>Path) j J) as(k & Read & Alive & Terminal & NP & NL).
exists k;split;[exact Read|split;[split;[exact Alive|auto]|split;[exact Terminal|]]].
rewrite(LeafPos k Alive Terminal).
pose proof(compacted_order_inverse m tab leaf current cap live tag bits j k) as Inverse;rewrite N,O,C in Inverse.
exact(Inverse eq_refl Pos Cap R (Idx _ L) P Idx Entries (fun _=>Path) J Read).
- intros i(V & _ & _) It;rewrite(LeafPos i V It).
pose proof(prepared_field_view m tab leaf cap i 16) as Field;rewrite N,O,C in Field.
destruct(Field R P M (Idx _ V) ltac:(lia)) as[Old|[_ Changed]];rewrite ?Old,?Changed;[exact(proj1(Leaves i V It))|exact P].
Qed.
End Qzda8.

Module Qzda9.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Import Qzd9f Qzd9b.
Import Qzda1 Qzda2 Qzda3.
Import Qzda4.
Import Qzda5 Qzda6 Qzda7 Qzda8.
Definition linked_journal_table {F}(s:state 64 F)tab nodes order root bytes current cap live tag:=
indexed_rollback_table s tab nodes order root bytes current cap live tag /\
journal_parent_links(memory s) nodes root (bytes*n2w 8)%w live tag /\
indexed_order_entries(memory s)nodes order current live tag (bytes*n2w 8)%w.
Theorem delete_linked_nonroot {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let p:=lookup_word m nodes leaf 0 in let after:=selected_delete m tab leaf in
linked_journal_table s tab nodes order root bytes current cap live tag ->0<w2n current ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->leaf<>root ->
linked_journal_table(set_memory after s)tab nodes order(load_table after tab 56)bytes(current-n2w 1)%w cap(bypass_live live p leaf)tag.
Proof.
intros m p after(T & Links & Entries) Pos L Leaf D;set(bits:=(bytes*n2w 8)%w) in *.
pose proof T as(R & Size & Bytes & Count & Nodes & OrderSlot & Root & Tree & _).
pose proof Tree as(Ord & RootLive & Idx & _).
pose proof(indexed_nonroot_parents s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as Parents.
destruct(nonroot_surviving_ordinals s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as(Items & Positions).
fold m p after bits in Parents,Items,Positions.
split;[|exact(conj Parents Items)].
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->
leaf_table_slot s tab off v ->leaf_table_slot(set_memory after s)tab off v).
{ intros off v Small A B C [Dom Old];split;[exact Dom|].
change(selected_delete(memory s)tab leaf(tab+n2w off)%w=Word v);rewrite(indexed_delete_stable_header s tab nodes order root bytes current cap live tag leaf off T L Leaf Pos Small A B C);exact Old. }
assert(Count':leaf_table_slot(set_memory after s)tab 24(current-n2w 1)%w).
{ split;[exact(proj1 Count)|];change(after(tab+n2w 24)%w=Word(current-n2w 1)%w).
rewrite(loaded_word after(tab+n2w 24)%w);f_equal;exact(indexed_selected_count s tab nodes order root bytes current cap live tag leaf T L Leaf Pos). }
assert(Root':leaf_table_slot(set_memory after s)tab 56(load_table after tab 56)).
{ split;[exact(proj1 Root)|exact(loaded_word after(tab+n2w 56)%w)]. }
split;[exact R|split;[pose proof(positive_word_predecessor current Pos);lia|]].
split;[apply Keep;try discriminate;try lia;exact Bytes|split;[exact Count'|split;[apply Keep;try discriminate;try lia;exact Nodes|split;[apply Keep;try discriminate;try lia;exact OrderSlot|split;[exact Root'|]]]]].
split.
- split;[exact(indexed_nonroot_splice s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)|].
split.
+ destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as(New & _).
fold m after p in New;rewrite New;unfold bypass_root;destruct(bool_decide(root=p)) eqn:Same.
* exact(proj1(proj2(proj2(journal_sibling_role s nodes root bits live tag leaf Ord Links L D)))).
* split;[exact RootLive|split;[intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;exact X);congruence|congruence]].
+ split;[intros i(V & _);exact(Idx i V)|].
intros i V It;split;[exact(Positions i V It)|].
intro Nonroot;destruct Parents as[NZ Top Back Dist Parent].
destruct(Parent i V Nonroot) as(Q & Internal & Edge).
set(q:=lookup_word after nodes i 0) in *.
split;[exact Q|split;[exact Internal|]].
change(w2n(lookup_word after nodes q 0)<=cap).
destruct(classical_dec(q=load_table after tab 56)) as[->|Ne];[rewrite Top;apply N.le_0_l|].
exact(Idx _ (proj1(proj1(Parent q Q Ne)))).
- intros j J;destruct(Items j J) as(i & Read & V & _);exists i;auto.
Qed.
End Qzda9.

Module Qzdaa.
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
Import Qz184 Qz51e Qz577 Qz547 Qz15a Qz526.
Import Qz583 Qzda9 Qzd9f Qzda0 Qz849 Qzd9b.
Definition staged_journal {F} (s:state 64 F) tab nodes order root bytes pos nl cap live tag :=
staged_leaf_index s tab nodes order root bytes pos nl cap live tag /\
journal_parent_links(memory s)nodes root (bytes*n2w 8)%w live tag /\
forall j,w2n j<w2n(pos+n2w 1)%w -> exists i,memory s(order_slot order j)=Word i /\
((live i /\ tag i=(bytes*n2w 8)%w) \/ i=nl) /\ lookup_word(memory s)nodes i 16=j.
End Qzdaa.

Module Qzdab.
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
Import Base Classical.
Import words.
Import panSem.
Import Qzd9f Qz15a Qzd80 Qz849 Qz83a Qz157 Qzd98.
Open Scope N_scope.

Theorem copied_journal_parents {F} (s:state 64 F) (m:repair_memory) nodes moved root bits live tag :
journal_parent_links (memory s) nodes root bits live tag ->
ordered_nodes s nodes bits live tag ->live root ->
(forall i off,live i ->(off=0 \/ off=8 \/ off=16) -> m(node_field_word moved i(n2w off))=memory s(node_field_word nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros [NZ Top Back Dist Parent] Ord Root Same.
assert(Field:forall i off,live i ->(off=0 \/ off=8 \/ off=16) ->lookup_word m moved i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(auto));exact Top.
- intros i off L Int Lane;assert(Fit:off=0 \/ off=8 \/ off=16) by tauto.
rewrite(Field i off L Fit).
destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(auto)),(Field i 16 L ltac:(auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(auto)).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P ltac:(auto)),(Field _ 16 P ltac:(auto));auto.
Qed.
Theorem growing_journal_allocator {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(journal_parent_links(memory s)old root (n2w size*n2w 8)%w live tag /\
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=(n2w size*n2w 8)%w) \/ i=nl) /\ lookup_word(memory s)old i 16=j)) ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,insertion_table_layout t tab heap nodes ord count size stride (2*cap) /\
staged_leaf_index t tab nodes ord root(n2w size)pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n /\ journal_parent_links(memory t)nodes root (n2w size*n2w 8)%w live tag /\
(forall j,w2n j<w2n count ->exists i,memory t(order_slot ord j)=Word i /\((live i /\ tag i=(n2w size*n2w 8)%w) \/ i=nl) /\ lookup_word(memory t)nodes i 16=j).
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End [Greater Bound] BL Fit Large (Links & Inverse) Run.
destruct Lay as (R & KLo & KEnd & P & Width & Len & Str & K & N & Count & O).
pose proof R as (Lo & NR & OR).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 N) (proj2 O) T Head Hp Lim Al AO End Greater Fit Large Run) as (nn & oo & PN & PO & AN & _ & Above & R2 & Root & Copy & OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(relocate_staged_leaf s t tab old order nn oo root(n2w size)pos nl cap live tag p n d (mapped_preserved _ _ _ _ Run M) ltac:(lia) AN R2 Dom Root Copy OC BL P Stage Par) as (Stage2 & Par2).
assert(Slots:growth_leaf_slots s tab size count).
{ split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n heap_limit) with 2952790016 in Lim.
destruct(grown_node_table_layout s t tab heap idx size stride count cap ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Slots (conj Greater Bound) ltac:(lia) Width ltac:(change(dimword 64) with 18446744073709551616;nia) Run)
as (nodes & ord & stop & Layout & _).
pose proof Layout as (_ & _ & _ & _ & _ & _ & _ & _ & [_ Node] & _ & [_ Order]).
rewrite Node in PN;injection PN as <-;rewrite Order in PO;injection PO as <-.
split;[exact(proj1(unused_allocation_header s t tab heap idx cap stride ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run))|exists nodes,ord;split;[exact Layout|split;[exact Stage2|split;[exact Par2|split]]]].
- destruct Stage as(_ & Tree & _);destruct Tree as(Ordered & Top & Bounds & _).
apply(copied_journal_parents s (memory t) old nodes root (n2w size*n2w 8)%w live tag Links Ordered Top).
intros i off V [->|[->| ->]];first [exact(Copy i 0 (Bounds i V) eq_refl)|exact(Copy i 1 (Bounds i V) eq_refl)|exact(Copy i 2 (Bounds i V) eq_refl)].
- intros j J;destruct(Inverse j J) as(i & Entry & Leaf & Ordinal).
exists i;split;[rewrite(OC j ltac:(lia));exact Entry|split;[exact Leaf|]].
assert(Ix:w2n i<=cap) by(destruct Leaf as[(V & _)| ->];[destruct Stage as(_ & (_ & _ & B & _) & _);exact(B i V)|exact BL]).
pose proof(Copy i 2 Ix eq_refl) as Lane;change(memory t(node_field_word nodes i(n2w 16))=memory s(node_field_word old i(n2w 16))) in Lane;unfold lookup_word;rewrite Lane;exact Ordinal.
Qed.
End Qzdab.

Module Qzdac.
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
Import Qz849 Qz5ac Qzdaa Qzdab Qzda0.
Theorem growing_linked_internal_ready {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_journal s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag /\ staged_journal t tab nodes ord root(n2w size)pos nl (2*cap) live tag.
Proof.
intros count M Base Layout (Stage & Links & Inverse) Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_journal_allocator entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large (conj Links Inverse) Call) as (-> & nodes & ord & Layout2 & Stage2 & Parent & Links2 & Inv2).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
destruct(initialized_split_after_alloc pre fin tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as (Ret & Done).
split;[exact Ret|exists nodes,ord;split;[exact Done|]].
change(staged_journal fin tab nodes ord root(n2w size)pos nl (2*cap) live tag).
split;[exact(proj1(proj2 Done))|].
pose proof Ready as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_frame pre fin tab nodes ord idx (2*cap) d ret Ranges BI (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Ns Tail) as(_ & _ & Header & Other & Order).
pose proof Stage2 as(_ & (Ordered & Top & B & _) & _).
assert(Field:forall i off,live i ->off<32 ->memory fin(node_field_word nodes i(n2w off))=memory pre(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[exact(B i V)|congruence|exact Small]. }
split;[exact(relocated_journal_parents pre (memory fin) nodes nodes root (n2w size*n2w 8)%w live tag Links2 Ordered Top Field)|].
intros j J;change(w2n j<w2n count) in J;destruct(Inv2 j J) as(i & E & Leaf & Slot);exists i;split;[rewrite(Order j ltac:(lia));exact E|split;[exact Leaf|]].
unfold lookup_word;destruct Leaf as[(V & _)| ->].
- rewrite(Field i 16 V eq_refl);exact Slot.
- rewrite(Other nl 16 ltac:(lia) ltac:(congruence) ltac:(lia));exact Slot.
Qed.
End Qzdac.

Module Qzdad.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Import Qzd9f Qzda3 Qz56b Qz56d.
Theorem insert_parent_links m after nodes root bits live tag n p ni nl d:
journal_parent_links m nodes root bits live tag ->live root ->live n ->lookup_word m nodes n 0=p ->
~live ni ->~live nl ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
(forall i off,live i ->tag i<>bits ->child_lane off ->live(lookup_word m nodes i off)) ->
(forall i,live i ->lookup_word after nodes i 0=reroute_parent n ni i(lookup_word m nodes i 0)) ->
lookup_word after nodes ni 0=p ->lookup_word after nodes nl 0=ni ->
(forall i off,live i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child n ni(lookup_word m nodes i off)) ->
((lookup_word after nodes ni 8=n /\lookup_word after nodes ni 16=nl) \/
(lookup_word after nodes ni 8=nl /\lookup_word after nodes ni 16=n)) ->
journal_parent_links after nodes (splice_root p ni root)bits(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Old Root N Par FI FL Diff IZ LZ Internal Kids OldP NewP NewL Edge Branch;destruct Old as[NZ RootP Back Children Parent].
set(live':=inserted_live live ni nl);set(tag':=inserted_tag tag ni nl d bits).
assert(VI:live' ni) by(unfold live',inserted_live;auto).
assert(VL:live' nl) by(unfold live',inserted_live;auto).
assert(V:forall i,live i ->live' i) by(unfold live',inserted_live;auto).
assert(OT:forall i,live i ->tag' i=tag i) by(intros i L;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(TI:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(TL:tag' nl=bits) by(unfold tag',inserted_tag;repeat destruct(decide _);congruence).
assert(R0:p=n2w 0 <->n=root).
{ split;[intros Z;destruct(classical_dec(n=root)) as[Eq|D];[assumption|exfalso;apply(NZ p);[rewrite <-Par;exact(proj1(Parent n N D))|exact Z]]|congruence]. }
assert(Now:lookup_word after nodes n 0=ni) by(rewrite(OldP n N);unfold reroute_parent;destruct(bool_decide(n=n)) eqn:E;[reflexivity|assert(bool_decide(n=n)=true) by(apply bool_decide_spec;reflexivity);congruence]).
assert(Other:forall i,live i ->i<>n ->lookup_word after nodes i 0=lookup_word m nodes i 0)
by(intros i L D;rewrite(OldP i L);unfold reroute_parent;destruct(bool_decide(i=n)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
constructor.
- intros i [L|[->| ->]];auto.
- unfold splice_root;destruct(decide(p=n2w 0)) as[Z|Z];[congruence|rewrite Other;[exact RootP|exact Root|intro Eq;apply Z;apply R0;congruence]].
- intros i off [L|[->| ->]] Int Lane.
+ rewrite(OT i L) in Int;rewrite(Edge i off L Int Lane);set(c:=lookup_word m nodes i off).
assert(LC:live c) by exact(Kids i off L Int Lane);pose proof(Back i off L Int Lane) as B;fold c in B.
destruct(classical_dec(c=n)) as[Eq|D];[rewrite Eq,bypass_same,NewP;congruence|rewrite bypass_other by exact D;rewrite Other by assumption;exact B].
+ destruct Branch as[(A & B)|(A & B)];destruct Lane as[->| ->];rewrite ?A,?B;assumption.
+ contradiction.
- intros i [L|[->| ->]] Int.
+ rewrite(OT i L) in Int;rewrite(Edge i 8 L Int(or_introl eq_refl)),(Edge i 16 L Int(or_intror eq_refl)).
pose proof(Children i L Int);pose proof(Kids i 8 L Int(or_introl eq_refl));pose proof(Kids i 16 L Int(or_intror eq_refl)).
unfold bypass_child;destruct(bool_decide(lookup_word m nodes i 8=n)) eqn:A;destruct(bool_decide(lookup_word m nodes i 16=n)) eqn:B;
try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);intro Eq;try congruence.
+ destruct Branch as[(A & B)|(A & B)];congruence.
+ contradiction.
- intros i [L|[->| ->]] Nonroot.
+ destruct(classical_dec(i=n)) as[->|D].
* rewrite Now;split;[exact VI|split;[congruence|destruct Branch as[(A & _)|(_ & B)];auto]].
* rewrite Other by assumption.
assert(IR:i<>root) by(intro X;unfold splice_root in Nonroot;destruct(decide(p=n2w 0)) as[Z|Z];[apply R0 in Z|];congruence).
destruct(Parent i L IR) as(Q & QI & E);set(q:=lookup_word m nodes i 0) in *.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge q 8 Q QI(or_introl eq_refl)),(Edge q 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply bypass_other;exact D.
+ rewrite NewP;assert(D:p<>n2w 0) by(intro Eq;unfold splice_root in Nonroot;destruct(decide(p=n2w 0));congruence).
assert(NR:n<>root) by(intro Eq;apply D;apply R0;exact Eq).
destruct(Parent n N NR) as(Q & QI & E);rewrite Par in Q,QI,E.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge p 8 Q QI(or_introl eq_refl)),(Edge p 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply bypass_same.
+ rewrite NewL;split;[exact VI|split;[congruence|destruct Branch as[(_ & B)|(A & _)];auto]].
Qed.
End Qzdad.

Module Qzdae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz159 Qz1 Qz153 Qz162 Qz157 Qz17d Qz15a Qzd80 Qz849 Qz543 Qz575 Qz573 Qz56c Qz563 Qz535 Qzd9f Qzd9a Qzdad Qzda3 Qzd98 Qz56b Qz56d Qz51c.
Open Scope N_scope.

Lemma published_child left right n ni off :
left<>right -> (left=n \/ right=n) ->child_lane off ->
(if decide(off=publish_offset left n) then ni else if decide(off=8) then left else right)
=bypass_child n ni (if decide(off=8) then left else right).
Proof.
intros Dist Side [->| ->];unfold publish_offset,bypass_child;
repeat destruct(decide _);repeat destruct(bool_decide _) eqn:H;try reflexivity;
repeat match goal with H:bool_decide _=true |- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false |- _=>assert(~P) by(intro E;apply (proj2(bool_decide_spec P)) in E;congruence);clear H end;
intuition congruence.
Qed.

Theorem installed_journal_parent_links {F}(s t:state 64 F) tab nodes order cap root bits live tag n p ni nl d ret :
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->
journal_parent_links(memory s) nodes root bits live tag ->ordered_nodes s nodes bits live tag ->
live root -> live n ->lookup_word(memory s)nodes n 0=p ->
(forall i,live i ->w2n i<=cap) -> ~live ni -> ~live nl -> ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
has_word s(strlit "t")tab -> eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
journal_parent_links(memory t) nodes (splice_root p ni root) bits (inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL Links Tree Root N Parent Bound FI FL IL IZ LZ D T Read I L Sub P Run.
pose proof Links as [NZ RootP Back Dist Up].
assert(Pvalid:p=n2w 0 \/ live p).
{ destruct(classical_dec(n=root)) as[->|Other];[left;congruence|right;rewrite <-Parent;exact(proj1(Up n N Other))]. }
assert(BP:w2n p<=cap) by(destruct Pvalid as[->|V];[apply N.le_0_l|exact(Bound _ V)]).
assert(IP:ni<>p) by(destruct Pvalid;intuition congruence).
assert(BN:=Bound n N).
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP IL ltac:(congruence) ltac:(congruence) IP T Read I L Sub P Run)
as(A & B & C & Branch & _).
assert(Convert:forall i off v,node_link t nodes i off v -> lookup_word(memory t)nodes i off=v)
by(intros i off v E;unfold node_link,lookup_word in *;rewrite E;reflexivity).
apply(insert_parent_links (memory s) (memory t) nodes root bits live tag n p ni nl d);try assumption.
- intros i off V Int [->| ->];destruct(Tree i V) as(_ & _ & Children);
destruct(Children Int) as(l & h & Left & Right & LL & HH & _);
first[rewrite(read_valid_lookup_field _ _ _ _ _ Left);exact LL|rewrite(read_valid_lookup_field _ _ _ _ _ Right);exact HH].
- intros i V;unfold reroute_parent;destruct(bool_decide(i=n)) eqn:Eq.
+ apply bool_decide_spec in Eq;subst i;exact(Convert _ _ _ C).
+ assert(Ne:i<>n) by(intro E;apply(proj2(bool_decide_spec _)) in E;congruence).
unfold lookup_word;rewrite(split_parent_preserved s t tab nodes order cap ni nl n p ret i Range BI BL BN BP (Bound i V) ltac:(congruence) ltac:(congruence) Ne T Read I L Sub P Run);reflexivity.
- exact(Convert _ _ _ A).
- exact(Convert _ _ _ B).
- intros i off V Int Lane.
destruct(classical_dec(i=p)) as[->|Other].
+ assert(Nonzero:=NZ p V).
assert(NR:n<>root) by(intro E;subst n;congruence).
destruct(Up n N NR) as(_ & _ & Edge);rewrite Parent in Edge.
destruct(Tree p V) as(_ & _ & Kids);destruct(Kids Int) as(l & h & Left & Right & _).
pose proof(read_valid_lookup_field _ _ _ _ _ Left) as Lo;pose proof(read_valid_lookup_field _ _ _ _ _ Right) as Hi.
rewrite Lo,Hi in Edge;pose proof(Dist p V Int) as Ne;rewrite Lo,Hi in Ne.
pose proof(proj2(insertion_parent_edges s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(congruence) Nonzero T Read I L Sub P Left Run) off Lane) as Write.
pose proof(published_child l h n ni off Ne Edge Lane) as Eq.
assert(At:lookup_word(memory s)nodes p off=if decide(off=8) then l else h).
{ destruct Lane as[->| ->];[exact Lo|exact Hi]. }
rewrite At. unfold lookup_word at 1;rewrite Write.
destruct(decide(off=publish_offset l n));[exact Eq|rewrite <-At in Eq|-*;exact Eq].
+ assert(Small:off<32) by(destruct Lane;subst;lia).
assert(Nonzero:off<>0) by(destruct Lane;subst;lia).
assert(Diff:lookup_word(memory s)nodes i off<>n) by(intro E;pose proof(Back i off V Int Lane);rewrite E,Parent in H;congruence).
rewrite bypass_other by exact Diff;unfold lookup_word;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i off Range BI BL BN BP (Bound i V) Small Nonzero (or_intror(conj (fun E:i=ni=>FI (eq_rect i live V ni E)) Other)) T Read I L Sub P Run);reflexivity.
- destruct Branch as[(X & Y)|(X & Y)];[right|left];split;apply Convert;assumption.
Qed.
End Qzdae.

Module Qzdaf.
Import Base Classical.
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
Import Qz56d Qz56b Qz56f Qz570 Qz575.
Import Qzdae Qz576 Qzda9 Qzd9f Qzd9b Qz849 Qzd80.
Theorem general_splice_linked {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ lookup_word(memory s)nodes i 16=j) ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits Lay Root Tree Links BL IL IZ LZ FI FL N Par Strict TI TL Ord D8 D16 Entries T I L Sub P Run.
pose proof Tree as (Ordered & Top & Bound & _);pose proof Ordered as OrderInfo.
pose proof Lay as (Range & BI & Size & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) as Read.
pose proof Links as [NZ RootP Back Different Parent].
assert(Upper:=proj1(proj2(Ordered n N))).
assert(D:d<>bits) by(intro Eq;rewrite Eq in Strict;lia).
assert(Old:lookup_word(memory s)nodes n 0=p).
{ destruct Par as[(-> & ->)|(V & Cut & [Left|Right])];[exact RootP| |].
- assert(B:=Back p 8 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_introl eq_refl)).
unfold lookup_word,node_link in *;rewrite Left in B;exact B.
- assert(B:=Back p 16 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_intror eq_refl)).
unfold lookup_word,node_link in *;rewrite Right in B;exact B. }
split.
- apply(general_splice_indexed s t tab nodes order keys size stride cap root count ni nl n p d live tag ret);
try assumption. intros j J;destruct(Entries j J) as(i & Cell & V & Pos);exists i;tauto.
- split.
+ exact(installed_journal_parent_links s t tab nodes order cap root bits live tag n p ni nl d ret Range BI BL Links Ordered Top N Old Bound FI FL IL IZ LZ D T Read I L Sub P Run).
+ assert(Cases:p=n2w 0 \/ (live p /\ tag p<>bits)).
{ destruct Par as[(Z & _)|(V & Cut & _)];[auto|right;split;[exact V|intro E;rewrite E in Cut;lia]]. }
assert(BP:w2n p<=cap) by(destruct Cases as[->|(V & _)];[apply N.le_0_l|exact(Bound _ V)]).
intros j J;destruct(Entries j J) as(i & Cell & Kind & Pos).
assert(Live:inserted_live live ni nl i) by(unfold inserted_live;tauto).
assert(Tag:inserted_tag tag ni nl d bits i=bits)
by(unfold inserted_tag;repeat destruct(decide _);intuition congruence).
assert(BoundI:w2n i<=cap) by(destruct Kind as[(V & _)| ->];auto).
assert(Other:i<>ni /\ i<>p).
{ destruct Kind as[(V & It)| ->];[pose proof(NZ i V)|];destruct Cases as[Z|(PV & PT)];split;intuition congruence. }
exists i;rewrite(relink_order_frame s t tab nodes order cap ni nl n p ret j Range BI BL (Bound n N) BP ltac:(lia) T Read I L Sub P Run).
split;[exact Cell|split;[exact Live|split;[exact Tag|]]].
unfold lookup_word in *;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 16 Range BI BL (Bound n N) BP BoundI eq_refl ltac:(discriminate) (or_intror Other) T Read I L Sub P Run);exact Pos.
Qed.
End Qzdaf.

Module Qzdb0.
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
Import Qzdaa Qzdac Qzdaf Qzda9.
Theorem growing_linked_splice {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_journal s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,linked_journal_table t tab nodes ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Run.
pose proof (proj1 Stage) as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_linked_internal_ready entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & moved & ord & (Layout & (Root & Tree & Leaf & Back & Entries) & Parent & Internal & D8 & D16) & (_ & Links & Inverse)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
exists moved,ord;change(linked_journal_table fin tab moved ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)).
apply(general_splice_linked pre fin tab moved ord heap size stride (2*cap) root count idx nl n p d live tag ret Layout Root Tree Links ltac:(lia) ltac:(intro E;rewrite E in Bound;lia) IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(node_word z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Inverse.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qzdb0.

Module Qzdb1.
Import Base Classical.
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
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.
Import Qz849 Qzda0 Qzdaa Qzdb0 Qzda9 Qz535.
Theorem last_fresh_pair_journal {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->sourceBase<=w2n heap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists moved ord,linked_journal_table t tab moved ord(splice_root p ni root)(n2w size)count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits).
Proof.
intros ni count bits Lay ((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items) Head AtCap Base Hp Lim AN AO End Fit Large Pos LZ NZ Free Sub Par Strict M T Bit V N P Run.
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
assert(Full:staged_journal pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact Stage|split;[exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) (proj1(proj2 Tree)) Field)|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
+ destruct(Items j Prior) as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold lookup_word;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold lookup_word,node_link in *;change(memory pre) with (memory z);rewrite Back;reflexivity. }
assert(Map:mapped pre) by exact(mapped_preserved _ _ _ _ Call M).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
change(exists moved ord,linked_journal_table fin tab moved ord(splice_root p ni root)(n2w size)count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits)).
exact(growing_linked_splice pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret Map Base Layout Full Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim AN AO End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict Fit Large Tail).
Qed.
End Qzdb1.

Module Qzdb2.
Import Base Classical.
Import words.
Import panSem.
Import Qzda9 Qz53e Qz183 Qzd80 Qz15a Qz599 Qz56b Qz56d Qz598 Qz849.
Open Scope N_scope.




Definition routed_linked {F} (s:state 64 F) tab keys nodes order root size stride pos cap live tag :=
routed_index s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
linked_journal_table s tab nodes order root(n2w size)pos cap live tag.
End Qzdb2.

Module Qzdb3.
Import Base Classical.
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
Import Qz671 Qz5c5 Qz5bb.
Import Qz675.
Import Qzdb1 Qzdb2 Qzda9 Qz535.
Definition linked_ready {F} (s:state 64 F) tab keys nodes order size stride cap pos next :=
fresh_layout s tab keys nodes order pos size stride cap next /\ exists root live tag,
routed_linked s tab keys nodes order root size stride pos cap live tag /\ forall i,live i ->0<w2n i<w2n next.
End Qzdb3.

Module Qzdb4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb3 Qzdb2 Qz5d1.
Definition linked_access_table {F}(s:state 64 F) tab cap keys nodes order pos next:=
linked_ready s tab keys nodes order 20 24 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
End Qzdb4.

Module Qzdb5.
Import Base Classical.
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
Import Qz53d Qz538 Qz535 Qz51f.
Import Qz189 Qz53e Qz59b Qz59a Qz188 Qz15b.
Import Qz543 Qz5a0 Qzda9 Qzd9f Qzd9b Qz849 Qzd80.
Lemma update_existing_linked {F} (s t:state 64 F) tab nodes order root bytes count cap live tag idx value ret :
linked_journal_table s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order root bytes count cap live tag.
Proof.
intros (Index & Links & Items) Li Tag T I V Run.
split;[exact(update_existing_indexed s t tab nodes order root bytes count cap live tag idx value ret Index Li Tag T I V Run)|].
pose proof Index as ((Lo & NR & OR) & Cap & Len & Count & Ns & Ord & Root & (Tree & Top & Bound & _) & _).
pose proof(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns)) as Read.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as(_ & Mem).
assert(Field:forall i off,live i ->off<32 ->(off<>8 \/tag i<>(bytes*n2w 8)%w) ->
lookup_word(memory t)nodes i off=lookup_word(memory s)nodes i off).
{ intros i off L Small Diff;unfold lookup_word;rewrite Mem;[reflexivity|].
intro Eq;destruct(node_address_unique nodes order cap i idx off 8 NR (Bound i L) (Bound idx Li) Small eq_refl Eq);intuition congruence. }
assert(Zero:0<>8) by discriminate.
assert(Sixteen:16<>8) by discriminate.
destruct Links as[NZ RP Back Dist Parent];split.
- constructor.
+ exact NZ.
+ rewrite(Field root 0 Top eq_refl (or_introl Zero));exact RP.
+ intros i off L Int Lane;assert(Small:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Small (or_intror Int)).
destruct(Tree i L) as(_ & _ & Kids);destruct(Kids Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl (or_introl Zero));exact(Back i off L Int Lane).
+ intros i L Int;rewrite(Field i 8 L eq_refl (or_intror Int)),(Field i 16 L eq_refl (or_intror Int));exact(Dist i L Int).
+ intros i L Ne;cbv zeta;rewrite(Field i 0 L eq_refl (or_introl Zero)).
destruct(Parent i L Ne) as(P & Internal & Edge);rewrite(Field _ 8 P eq_refl (or_intror Internal)),(Field _ 16 P eq_refl (or_intror Internal));auto.
- intros j Below;destruct(Items j Below) as(i & Entry & L & It & Pos).
exists i;rewrite(Field i 16 L eq_refl (or_introl Sixteen)).
split;[|auto];rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n) in Eq.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
rewrite(order_slot_unsigned order j cap OR ltac:(lia)),(bounded_node_field nodes idx(n2w 8) cap Fit (Bound idx Li) ltac:(reflexivity)) in Eq.
change(w2n order+w2n j*8=w2n nodes+w2n idx*32+8) in Eq;pose proof(Bound idx Li);lia.
Qed.
End Qzdb5.

Module Qzdb6.
Import Base Classical.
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
Import Qz599 Qz598 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.

Import Qz5d0 Qz5a1 Qz5bd Qz5bb Qz5c5.
Import Qzdb2 Qzdb3 Qzdb5 Qzda9.
Definition growing_linked_result {F}(t:state 64 F) tab heap keys nodes order size stride cap pos next:=
linked_ready t tab keys nodes order size stride cap pos next \/exists ns ord,
linked_ready t tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w /\table_array_storage t tab (2*cap).
Import Qz5c4.
End Qzdb6.

Module Qzdb7.
Import Base Classical.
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
Import Qz671 Qz5c5 Qz5bb.
Import Qz675.
Import Qzdb1 Qzdb2 Qzda9 Qz535.
Import Qz679 Qzdb3 Qzdb6 Qzdb5 Qz5a7 Qz5c4.
Theorem resident_linked_pair_ready {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,linked_ready t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal) as Index.
destruct(resident_pair_routed s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run) as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d value ret (conj Lay Head) Hp ltac:(destruct Ranges as(A & B & _);lia) Lim Min Room Pos BN BP M T Bit V N P Run) as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
destruct(last_fresh_pair_journal s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_ & NR & _);lia) Hp Lim An Ao End (proj1 Fits)(proj2 Fits) Pos LZ NZ Free Sub Par Strict M T Bit V N P Run) as(ns1 & od1 & J).
pose proof(proj1 J) as(_ & _ & _ & _ & [_ NP] & [_ OP] & _).
rewrite NPtr in NP;injection NP as <-;rewrite OPtr in OP;injection OP as <-.
exists nodes2,order2;split;[exact Layout|exists(splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(NI:w2n ni=cap+1) by(unfold ni;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0) as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba Qz5a9 Qz599 Qz58e Qz598 Qz561.
Import Qz5bb Qz5bd.
Import Qz674 Qz5d0 Qz675 Qz5c5.
Import Qzdb3 Qzda9.

Theorem searched_resident_journal {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,linked_ready t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w /\table_array_storage t tab (2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index) as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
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
assert(Post:exists ns ord,linked_ready fin tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w).
{ apply(resident_linked_pair_ready u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(heap_ptr_at(state_frame u)heap)|change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(linked_journal_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:table_array_storage fin tab (2*cap)).
{ apply(internal_growth_pair_storage u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(state_frame u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite <-Final;exact Frame];change(linked_ready(state_frame t)tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.

Import Qz5d0 Qz5a1 Qz5bd Qz5bb Qz5c5.
Import Qzdb2 Qzdb3 Qzdb5 Qzda9.

Theorem resident_linked_comparison {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->growing_linked_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];split.
2:{ change(linked_journal_table(state_frame t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
apply(update_existing_linked pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;
unfold pre,has_word;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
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
destruct(searched_resident_journal pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite Frame;exact Storage];change(linked_ready(state_frame t)tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem resident_linked_set {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap next value key ret:
linked_ready s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
growing_linked_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & [Routed Link] & Before) Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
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
change(growing_linked_result last tab heap keys nodes order size stride cap pos next).
apply(resident_linked_comparison st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(linked_journal_table(state_frame st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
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
End Qzdb7.

Module Qzdb8.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import Qz39b Qz577 Qz53e Qzda9 Qzd9f Qzd9b Qz535 Qzd80 Qzd9c Qz15a Qz3d Qzdb Qz183 Qz63 Qz7f Qz46 Qz843 Qzd98 Qzd9a Qz538 Qz157 Qz15c Qz849.
Open Scope N_scope.

Definition journal_reads tab nodes order cap (a:word 64) :=
(exists off,off<64 /\ a=(tab+n2w off)%w) \/
(exists (i:word 64) off,w2n i<=cap /\ off<32 /\ a=node_field_word nodes i (n2w off)) \/
(exists i,w2n i<=cap /\ a=order_slot order i).

Theorem linked_table_local {F} (s:state 64 F) m tab nodes order root bytes current cap live tag :
linked_journal_table s tab nodes order root bytes current cap live tag ->
(forall a,journal_reads tab nodes order cap a -> m a=memory s a) ->
linked_journal_table (set_memory m s) tab nodes order root bytes current cap live tag.
Proof.
intros (Table & Parents & Entries) Same.
destruct Table as(Ranges & Size & Bytes & Count & Nodes & Order & Root & Tree & Slots).
pose proof Tree as(Ord & RootLive & Bound & _).
assert(Header:forall off x,off<64 ->leaf_table_slot s tab off x ->
leaf_table_slot(set_memory m s)tab off x).
{ intros off x Fit (Dom & Cell);split;[exact Dom|].
change(m(tab+n2w off)%w=Word x);rewrite Same;[exact Cell|left;exists off;auto]. }
assert(Node:forall i off,live i ->off<32 ->
m(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off L Fit;apply Same;right;left;exists i,off;auto. }
assert(Field:forall i off,live i ->off<32 ->lookup_word m nodes i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Node by assumption;reflexivity. }
assert(Item:forall j,w2n j<w2n current ->m(order_slot order j)=memory s(order_slot order j)).
{ intros j J;apply Same;right;right;exists j;split;[lia|reflexivity]. }
split.
- split;[exact Ranges|split;[exact Size|]].
split;[apply Header;[lia|exact Bytes]|split;[apply Header;[lia|exact Count]|]].
split;[apply Header;[lia|exact Nodes]|split;[apply Header;[lia|exact Order]|split;[apply Header;[lia|exact Root]|]]].
split.
+ apply(rollback_tree_transfer s (set_memory m s) nodes nodes root (bytes*n2w 8)%w cap live tag Tree).
intros i off L Fit;split;[apply Node;assumption|auto].
+ intros j J;destruct(Slots j J) as(i & Read & L);exists i;split;[exact(eq_trans(Item j J)Read)|exact L].
- split.
+ change(journal_parent_links m nodes root (bytes*n2w 8)%w live tag).
destruct Parents as[NZ Top Back Dist Parent]. constructor.
* exact NZ.
* rewrite(Field root 0 RootLive eq_refl);exact Top.
* intros i off L Int Lane.
assert(Fit:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
* intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
* intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
+ change(indexed_order_entries m nodes order current live tag (bytes*n2w 8)%w).
intros j J;destruct(Entries j J) as(i & Cell & L & Tag & Position).
exists i;rewrite(Item j J),(Field i 16 L eq_refl);auto.
Qed.
End Qzdb8.

Module Qzdb9.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz82c.
Import Qz82d Qz359 Qz830 Qz735.


Import Qz831 Qz832 Qz835 Qz836 Qz537.
Import Qz83a Qz837 Qz847 Qz846 Qz843.
Import Qz84a.
Import Qzd7d Qz84b.
Fixpoint framed_rollback_run(passes depth:nat)(m:repair_memory) tab (saved:word 64) (owned:word 64->bool):bool:=
if w2n(load_table m tab 24)<=?w2n saved then true else
match passes with O=>false |S rest=>check_table_leaves depth m tab(fun leaf=>
List.forallb owned(deletion_slots m tab leaf) && framed_rollback_run rest depth(selected_delete m tab leaf)tab saved owned) end.
Lemma truncate_never_breaks {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Break,t).
Proof. intro Run;exact(falls_through_sound truncate_body eq_refl _ _ _ Run). Qed.
Lemma selected_rollback_edge {F}(s u finish:state 64 F) tab r:
mapped s ->has_word s(strlit "t")tab ->enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(truncate_loop,s)=(r,finish) ->r<>Some TimeOut ->
exists (findst z:state 64 F) leaf,locals u=locals s /\memory findst=memory s /\has_word findst(strlit "t")tab /\leaf<>n2w 0 /\
evaluate(function_body guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\
memory u=selected_delete(memory s)tab leaf.
Proof. intros M T On Body Loop Done.
destruct(actual_reached_deletion truncate_body (dec_clock s) (dec_clock s) u (reached_root _ _) (proj1 M) Body) as(Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1))) as[E|E];[exact E|exfalso];specialize(Fail E).
apply(terminating_while_changes_state truncate_guard truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args & ls & sh & entry & last & RS & C & Fr & _ & Del & End & Arg).
pose proof(f_equal (@memory 64 F) Fr) as Me;change(memory entry=memory s) in Me.
pose proof(f_equal (@code 64 F) Fr) as Ce;change(code entry=code s) in Ce.
destruct(selected_lookup_memory entry last tab (eq_trans Ce(proj1 M))(Arg tab T) Del) as(findst & z & leaf & Tf & Ff & NZ & Lookup & Result).
pose proof(f_equal (@memory 64 F) Ff:memory findst=memory entry) as Mf.
pose proof(f_equal (@memory 64 F) End) as Out;change(memory u=memory last) in Out.
exists findst,z,leaf;split;[exact Loc|split;[congruence|split;[exact Tf|split;[exact NZ|split;[exact Lookup|rewrite Out,Result,Me;reflexivity]]]]].
Qed.
Theorem framed_truncate_loop {F} passes depth(s t:state 64 F)tab saved owned:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(truncate_loop,s)=(None,t) ->
forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
revert s;induction passes as[|p IH];intros s Map T N Check Run cell Outside;pose proof Run as Loop.
all:change(evaluate(While truncate_guard truncate_body,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;
destruct(eval s truncate_guard) as[[[v]| | ]|] eqn:G;try discriminate Run;destruct(negb(bool_decide(v=n2w 0))) eqn:Take in Run;try solve[injection Run as <-;reflexivity];
assert(NZ:v<>n2w 0) by(intro D;subst;discriminate Take);cbn [framed_rollback_run] in Check;rewrite(enabled_count _ _ _ _ T N G NZ) in Check;try discriminate Check.
destruct(clock s=?0) eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s)) as[[exit|]u] eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(truncate_never_breaks _ _ Body)|exact(truncate_never_continues _ _ Body)]. }
assert(On:enters_loop truncate_guard s=true) by(unfold enters_loop;rewrite G;cbn [ValWord];rewrite Take,C;reflexivity).
destruct(selected_rollback_edge s u t tab None Map T On Body Loop ltac:(discriminate)) as(st & z & leaf & Loc & Mem & Tb & Nonzero & Lookup & Image).
rewrite <-Mem in Check;destruct(checked_table_lookup _ _ _ _ depth _ Tb Check Lookup) as(i & E & Paid);injection E as <-.
destruct Paid as[Z|Paid];[contradiction|];rewrite Mem in Paid;apply Bool.andb_true_iff in Paid as[Slots Next];rewrite <-Image in Next.
transitivity(memory u cell).
- apply(IH u (mapped_preserved _ _ _ _ Body Map));[unfold has_word;rewrite Loc;exact T|unfold has_word;rewrite Loc;exact N|exact Next|exact Run|exact Outside].
- rewrite Image;apply deletion_slots_frame;intro In;apply List.forallb_forall with(x:=cell) in Slots;congruence || exact In.
Qed.
End Qzdb9.

Module Qzdba.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz82c.
Import Qz82d Qz359 Qz830 Qz735.


Import Qz831 Qz832 Qz835 Qz836 Qz537.
Import Qz83a Qz837 Qz847 Qz846 Qz843.
Import Qz84a.
Import Qzd7d Qz84b.
Import Qz849 Qzdb9 Qz84f Qz84c Qz8c.
Lemma check_lookup_weaken depth mem nodes bits (P Q:word 64->bool):
(forall i,P i=true ->Q i=true) ->forall i,check_lookup_tree depth mem nodes bits P i=true ->
check_lookup_tree depth mem nodes bits Q i=true.
Proof.
intros Weaken;induction depth as[|d IH];intros i Good;cbn [check_lookup_tree] in *;destruct(bool_decide(i=n2w 0));try reflexivity;
destruct(bool_decide(lookup_word mem nodes i 24=bits));try exact(Weaken i Good);try discriminate Good.
apply Bool.andb_true_iff in Good as[L R];apply Bool.andb_true_iff;split;apply IH;assumption.
Qed.
Lemma framed_run_bound passes depth m tab saved owned:framed_rollback_run passes depth m tab saved owned=true ->
check_rollback_run passes depth m tab saved=true.
Proof.
revert m;induction passes as[|p IH];intros m Good;cbn [framed_rollback_run] in Good;cbn [check_rollback_run];
destruct(w2n(load_table m tab 24)<=?w2n saved);try reflexivity;try discriminate Good.
unfold check_table_leaves in *;eapply check_lookup_weaken;[|exact Good].
intros i Q;apply Bool.andb_true_iff in Q as[_ Tail];exact(IH _ Tail).
Qed.
Lemma while_no_local_return {F} g p (s t:state 64 F) value:
falls_through p=true ->evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:B.
- destruct r;try discriminate E;pose proof(falls_through_sound p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;exact(IH(clock u) ltac:(lia) u eq_refl E).
Qed.
Theorem framed_rollback_function {F} (s t:state 64 F) tab saved passes depth owned ret k:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->
evaluate(function_body guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->
k<=rollback_function_quote passes /\ forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
intros M T N Check Run Work;split.
- exact(replayed_rollback_function s t tab saved depth _ k passes M T N (framed_run_bound _ _ _ _ _ _ Check) Run ltac:(discriminate) Work).
- destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & _ & Tail & ->).
set(entry:=set_var(strlit "stride")v s) in *.
destruct(seq_return_after truncate_loop (panLang.Return(panLang.Const(n2w 0))) entry fin ret
(fun a b w=>while_no_local_return truncate_guard truncate_body a b w eq_refl) Tail) as(u & Loop & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
exact(framed_truncate_loop passes depth entry u tab saved owned M (bind_other s (strlit "stride") v (strlit "t") tab ltac:(discriminate) T)
(bind_other s (strlit "stride") v (strlit "n") saved ltac:(discriminate) N) Check Loop).
Qed.
End Qzdba.

Module Qzdbb.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzda2.
Theorem removed_journal_root {F}(s:state 64 F)tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->tag root=(bytes*n2w 8)%w ->0<w2n current ->
load_table(selected_delete(memory s)tab root)tab 56=n2w 0.
Proof.
intros T Tag Pos;pose proof T as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & (_ & Live & Idx & Leaves) & Slots).
set(m:=memory s).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(C:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
destruct(Slots _ (positive_word_predecessor current Pos)) as(i & Entry & LI).
assert(New:load_table(prepared_delete m tab root)tab 56=root).
{ transitivity(load_table m tab 56);[|exact H];apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?C.
- exact R.
- exact(proj1(Leaves root Live Tag)).
- unfold m;rewrite Entry;exact(Idx _ LI). }
change(load_table(after_delete_links(prepared_delete m tab root)tab(load_table m tab 40)root)tab 56=n2w 0).
rewrite N;unfold after_delete_links;rewrite New;destruct(bool_decide(root=root)) eqn:E.
- exact(freed_root _ tab nodes root cap (range_nodes_separated _ _ _ _ R)(Idx _ Live)).
- assert(bool_decide(root=root)=true) by(apply bool_decide_spec;reflexivity);congruence.
Qed.
End Qzdbb.

Module Qzdbc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz17 Qz153 Qz7b Qzdb9 Qz84b Qzdba Qz154 Qz843 Qz7f Qz535 Qz846 Qz39b Qzda9 Qzdbb Qzd81 Qzd7e Qzd80 Qz84a Qz849 Qz53e Qzd98 Qz49 Qz4d Qz63 Qz3 Qz5 Qz16a Qzf Qz8c Qz159 Qz985 Qzd9 Qzdb.
Open Scope N_scope.
Local Opaque evaluate.

Definition journal_region {F} tab bytes nodes order cap (m:word_heap) :=
load_table m tab 56=n2w 0 \/
exists (s:state 64 F) root current live tag, memory s=m /\
linked_journal_table s tab nodes order root bytes current cap live tag.
End Qzdbc.

Module Qzdbd.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Import Qzd9f Qzd9b.
Import Qzda1 Qzda2 Qzda3.
Import Qzda4.
Import Qzda5 Qzda6 Qzda7 Qzda8.
Import Qzda9 Qzdbb Qzd80 Qzd7f.
Definition journal_memory {F} tab bytes (m:repair_memory):Prop:=
load_table m tab 56=n2w 0 \/ exists (s:state 64 F) nodes order root current cap live tag,
memory s=m /\ linked_journal_table s tab nodes order root bytes current cap live tag.
Lemma empty_covered depth m nodes bits accept:
covered_lookup_leaves depth m nodes bits accept(n2w 0).
Proof. destruct depth;cbn [covered_lookup_leaves];exact I. Qed.
Theorem linked_journal_pass_bound {F} tab bytes saved m:
@journal_memory F tab bytes m ->
exists n,rollback_pass_bound (N.to_nat(w2n(load_table m tab 24)-w2n saved))
(N.to_nat(w2n(bytes*n2w 8)%w)) m tab saved=Some n /\
N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intro Initial;eapply(symbolic_rollback_bound _ tab saved (@journal_memory F tab bytes));[|exact Initial|lia].
intros u [Empty|(s & nodes & order & root & current & cap & live & tag & <- & Linked)] Need.
- rewrite Empty;apply empty_covered.
- pose proof Linked as(T & Parents & Entries);pose proof T as(_ & _ & [_ Bytes] & [_ Count] & [_ Nodes] & _ & [_ Root] & (Order & L & _) & _).
assert(B:load_table(memory s)tab 0=bytes) by(unfold load_table,gas_cell in *;rewrite Bytes;reflexivity).
assert(C:load_table(memory s)tab 24=current) by(unfold load_table,gas_cell in *;rewrite Count;reflexivity).
assert(N:load_table(memory s)tab 40=nodes) by(unfold load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(R:load_table(memory s)tab 56=root) by(unfold load_table,gas_cell in *;rewrite Root;reflexivity).
rewrite B,N,R,C;rewrite C in Need;assert(Pos:0<w2n current) by lia.
eapply(ordered_lookup_covered s nodes (bytes*n2w 8)%w live tag _ Order);[|exact L|lia].
intros i V Tag;split.
+ destruct(classical_dec(i=root)) as[Eq|D].
* left;subst i;exact(removed_journal_root s tab nodes order root bytes current cap live tag T Tag Pos).
* right;set(after:=selected_delete(memory s)tab i);exists(set_memory after s),nodes,order,(load_table after tab 56),(current-n2w 1)%w,cap,(bypass_live live(lookup_word(memory s)nodes i 0)i),tag.
split;[reflexivity|exact(delete_linked_nonroot s tab nodes order root bytes current cap live tag i Linked Pos V Tag D)].
+ rewrite(indexed_selected_count s tab nodes order root bytes current cap live tag i T V Tag Pos);exact(positive_word_predecessor current Pos).
Qed.
End Qzdbd.

Module Qzdbe.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842 Qz51c.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a.
Import Qzd98 Qzd9c Qzd9d Qzd9e Qzd9a.
Import Qzd9f Qzd9b.
Import Qzda1 Qzda2 Qzda3.
Import Qzda4.
Import Qzda5 Qzda6 Qzda7 Qzda8.
Import Qzda9 Qzdbb Qzd80 Qzd7f.
Import Qzdbd Qz84f Qz51f Qz1a3 Qz7e.
Lemma empty_pass_estimate depth m tab saved:
load_table m tab 56=n2w 0 ->
exists n,rollback_pass_bound 1 depth m tab saved=Some n /\(n<=1)%nat.
Proof.
intro Empty;cbn [rollback_pass_bound];destruct(w2n(load_table m tab 24)<=?w2n saved);[exists O;split;[reflexivity|lia]|].
rewrite Empty;destruct depth;exists 1%nat;split;[reflexivity|lia|reflexivity|lia].
Qed.
End Qzdbe.

Module Qzdbf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1d Qz5 Qz3 Qz1 Qz17 Qz7e Qz2ff Qz985 Qz7 Qz153 Qzdbc Qzdb8 Qzdbd Qzdbe Qzd7e Qz843 Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition journal_assertion (F:Type) (tab bytes nodes order:word 64) (cap:N):heap_assertion.
Proof.
refine {|cells:=journal_reads tab nodes order cap; holds:=@journal_region F tab bytes nodes order cap|}.
intros m other Same [Empty|(s & root & count & live & tag & <- & T)].
- left;unfold load_table in *;rewrite Same;[exact Empty|left;exists 56;split;[lia|reflexivity]].
- right;exists(set_memory other s),root,count,live,tag;split;[reflexivity|].
exact(linked_table_local s other tab nodes order root bytes count cap live tag T Same).
Defined.
End Qzdbf.

Module Qzdc0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.

Import Qz2ff Qzdb4.
Import Qz157 Qzdbf Qzdb8 Qz39b Qzdbc Qz538 Qz843 Qz3a7 Qzdb3 Qzdb2.

Definition start_storage_warming:=match after_addresses with Seq _ (DecCall _ _ _ _ b)=>b|_=>panLang.Skip end.
End Qzdc0.

Module Qzdc1.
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
Import Qz682.
Lemma marked_parent_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret value:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
memory s(node_field_word nodes idx(n2w 0))=value -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=value.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 0) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 0));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem leaf_copy_parent {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=Word(n2w 0).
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
assert(Value:memory z(node_field_word nodes idx(n2w 0))=Word(n2w 0)).
{ destruct(stored_scalar u z _ _ _ _ (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8) as(_ & _ & Keep).
rewrite Keep by (apply node_offsets_diff;[reflexivity|reflexivity|discriminate]).
exact(proj1(proj2(stored_word one u _ (panLang.Const(n2w 0)) _ _ (node_field_eval one _ _ _ (n2w 0) B I1) eq_refl S0))). }
destruct(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16) as(_ & _ & Other).
change(memory fin(node_field_word nodes idx(n2w 0))=Word(n2w 0)).
eapply(marked_parent_survives endst fin tab nodes idx bytes pos order cap ret (Word(n2w 0)) Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem constructed_leaf_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=Word(n2w 0).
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
exact (leaf_copy_parent u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.

Import Qz526 Qz52a.
Theorem in_capacity_leaf_parent {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
node_link t nodes next 0 (n2w 0).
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
pose proof(constructed_leaf_parent pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
exact Result.
Qed.
End Qzdc1.

Module Qzdc2.
Import Base Classical.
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

Import Qz51c Qz526 Qz52b Qzdc1 Qz5a4 Qzda9 Qz849 Qzd9f Qzd9b Qz535.
Lemma publish_parent {F} (s t:state 64 F) tab nodes order cap idx ret :
array_ranges tab nodes order cap -> w2n idx<=cap -> has_word s(strlit "t")tab -> has_word s(strlit "nl")idx ->
node_link s nodes idx 0 (n2w 0) -> evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->node_link t nodes idx 0 (n2w 0).
Proof.
intros (Lo & NR & OR) Ix T I Parent Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate].
change(node_link u nodes idx 0 (n2w 0));unfold node_link;rewrite Other;[exact Parent|].
intro Eq;apply(header_outside_nodes tab nodes cap idx (n2w 0) 56);[unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity|symmetry;exact Eq].
Qed.
Lemma first_insert_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> node_link t nodes idx 0 (n2w 0).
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
pose proof(in_capacity_leaf_parent entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as Parent.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
exact(publish_parent pre u tab nodes order cap idx ret (proj1 Layout) Ix (bind_other s (strlit "nl") (ValWord idx) (strlit "t") tab ltac:(discriminate) T) (bind_same _ _ _) Parent Tail).
Qed.
Theorem empty_table_set_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> node_link t nodes idx 0 (n2w 0).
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
exact(first_insert_parent st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.

Theorem singleton_linked {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap -> ready_singleton s tab keys nodes order (n2w 0) (n2w 1) size stride cap ->
node_link s nodes (n2w 1) 0 (n2w 0) ->
linked_journal_table s tab nodes order (n2w 1) (n2w size) (n2w 1) cap (fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Cap Ready Parent;split;[exact(singleton_indexed s tab keys nodes order size stride cap Cap Ready)|].
rewrite word_mul_n2w;split.
- constructor.
+ intros i ->;discriminate.
+ unfold lookup_word,node_link in *;rewrite Parent;reflexivity.
+ intros i off L D;contradiction.
+ intros i L D;contradiction.
+ intros i L D;contradiction.
- destruct Ready as(_ & _ & _ & _ & Entry & Back).
intros j Small;change(w2n j<1) in Small;assert(E:w2n j=0) by lia.
rewrite <-(n2w_w2n j),E;exists(n2w 1);split;[exact Entry|].
split;[reflexivity|split;[reflexivity|unfold lookup_word,node_link in *;rewrite Back;reflexivity]].
Qed.
End Qzdc2.

Module Qzdc3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.

Import Qz2ff Qzdb4.
Import Qz157 Qzdbf Qzdb8 Qz39b Qzdbc Qz538 Qz843 Qz3a7 Qzdb3 Qzdb2.

Import Qz5a4 Qzdc0 Qzdc2 Qz5a5 Qz5a6.
Definition storage_iteration:=match start_storage_warming with Seq _ (Seq (While _ p) _)=>p|_=>panLang.Skip end.
Definition storage_key:=match storage_iteration with Seq(Call _ _ [_;k;_]) _=>k|_=>Const(n2w 0) end.
Definition storage_set:=Call(Some(None,None))(strlit "htab_set")[loc "ak";storage_key;Const(n2w 1)].



Definition storage_rows {F}(s:state 64 F) tab cap keys nodes order pos next:=
linked_ready s tab keys nodes order 52 56 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
Definition storage_layout {F}(s:state 64 F) tab:=exists cap keys nodes order pos next,storage_rows s tab cap keys nodes order pos next.

Local Opaque storage_key.
End Qzdc3.

Module Qzdc4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a.
Import Qz73b Qz5e0 Qz5d1.

Import Qz2ff Qzdb4.
Import Qz157 Qzdbf Qzdb8 Qz39b Qzdbc Qz538 Qz843 Qz3a7 Qzdb3 Qzdb2.

Import Qz7 Qzdc0 Qzdc3 Qz3d.
Definition storage_table_state {F}(s:state 64 F) tab:=
(exists keys nodes order,fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) /\root_known_empty s tab /\backed_arrays s keys nodes order 16) \/storage_layout s tab.
End Qzdc4.

Module Qzdc5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a.
Import Qz73b Qz5e0 Qz5d1.

Import Qz2ff Qzdb4.
Import Qz157 Qzdbf Qzdb8 Qz39b Qzdbc Qz538 Qz843 Qz3a7 Qzdb3 Qzdb2.

Import Qzdc0 Qzdc3 Qz3d.
Import Qzdc4.
Definition storage_guard:=Cmp Less(Var Local warm_index)(loc "nkeys"):exp 64.
Definition storage_loop:=While storage_guard storage_iteration.
Definition after_storage_warming:=match start_storage_warming with Seq _ (Seq _ b)=>b|_=>panLang.Skip end.
End Qzdc5.

Module Qzdc6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.

Import Qz2ff Qzdb4.
Import Qz157 Qzdbf Qzdb8 Qz39b Qzdbc Qz538 Qz843 Qz3a7 Qzdb3 Qzdb2.

Import Qzdc5 Qzdc0 Qzdc4 Qzdc3 Qz6ac Qz797.
Definition prefix_snapshot (hp:word 64) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n a+8<=w2n hp;holds:=fun m=>forall a,w2n a+8<=w2n hp ->m a=old a|}.
intros m other Same Old a Low;exact(eq_trans(Same a Low)(Old a Low)).
Defined.
End Qzdc6.

Module Qzdc7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a Qz7.
Import Qz843 Qzdc6 Qz17c Qzdc4.
Definition destination_tables {F}(s:state 64 F) (aa ak hp:word 64):=
exists ks ns ord cap pos next sn so sc,
linked_access_table s aa cap ks ns ord pos next /\w2n ord+(cap+1)*8<=w2n ak /\
array_ranges ak sn so sc /\w2n so+(sc+1)*8<=w2n hp /\holds(journal_assertion F ak(n2w 52)sn so sc)(memory s).
End Qzdc7.

Module Qzdc8.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qzd8f Qz4c2.
Import Qzd91 Qz162 Qzd92 Qzd93 Qzd94 Qzd97 Qz2f5 Qz843 Qzdc7.
Definition opening_calls (name:funname):=existsb(fun f=>bool_decide(name=f))
[strlit "compute_jumpdests";strlit "frame_mem_alloc";strlit "frame_mem_mark";strlit "frame_new";strlit "frame_open";
strlit "htab_count";strlit "htab_new_scratch";strlit "lst_new_scratch";strlit "memzero";strlit "scratch_alloc";strlit "scratch_mark";strlit "trap_with"].
Example opening_heap_table:List.forallb(entry_ok(strlit "heap_ptr")opening_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_heap_check:keeps_key(strlit "heap_ptr")opening_calls(function_body guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem opening_heap_frame {F}(s t:state 64 F)parent kind msg hp fp sp ret:
mapped s ->empty_word s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
exists child,ret=ValWord child /\scratchStart<=w2n child /\handler_frame_cells child.
Proof.
intros Map Empty Ptr Order Sep Room Fit Ev Cont K Msg E.
assert(Arenas:guest_arenas s)by(exists hp,fp,sp;auto).
pose proof(run_keeps_key _ _ opening_heap_table (function_body guestFn_frame_open,s) (proj1 Map) opening_heap_check _ t E)as Heap.
destruct Ptr as(Hp & Fp & Sp);destruct Order as(_ & Limit & InitialFloor & Ord & _).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Heap;exact Hp).
assert(Post:(forall a,w2n a<scratchStart ->memory t a=memory s a) /\exists child,ret=ValWord child /\scratchStart<=w2n child /\handler_frame_cells child).
{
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
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:guest_arenas v) by exact(frame_new_keeps_arenas entry u _ Map Arenas New Logic.I).
destruct(frame_open_tail_record_floor v z child parent kind msg ret Cv Av Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))
as(ptr & Cur & Floor);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
destruct(continuation_record_writes v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))as(ptr2 & Cur2 & Gap & Written);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
rewrite Cur in Cur2;injection Cur2 as <-.
split;[|exists child;split;[exact Result|split;[lia|exact Cells]]].
intros a Below;change(memory z a=memory s a);rewrite Written by(left;lia);change(memory u a=memory entry a).
exact(frame_new_preserves_heap entry u msg fp sp (load_table(memory s)msg 120)(load_table(memory s)msg 40)(load_table(memory s)msg 48) (ValWord child) Map Arenas Empty eq_refl Fp Sp Ord Sep Room
(load_cell_word s msg 120)
Fit (load_cell_word s msg 40)
(load_cell_word s msg 48) New a Below).
}
exact(conj Ht Post).
Qed.
End Qzdc8.

Module Qzdc9.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz2ff Qz17 Qz22 Qz437 Qz2f0 Qz2c9 Qz73e Qz9d5 Qz9c1 Qz60f Qz5f2 Qz5f Qz2f7 Qz9d6 Qz9df Qz4b9 Qz2ec Qz4b7 Qz2b2 Qzdb Qz46c Qz4d0 Qz6d7 Qz1 Qz46 Qz2a3 Qz196 Qz4ba Qz2ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qze5 Qz2b4.
Import Qz9e0 Qz843 Qzdc8 Qzd91.
Definition empty_message {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart /\w2n te+200<=w2n msg /\
gas_cell s msg 8=panSem.Word te /\gas_cell s te 152=panSem.Word(n2w 0).
Theorem opened_root_heap_words input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start root_open x ->
Qz7e.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg,has_word x(strlit "msg")msg ->w2n msg+176<=scratchStart ->
gas_cell t child 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg Mx Sized.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz1d.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[other ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & m & Arg & Msg);unfold has_word in Arg,Mx;rewrite Mx in Arg;injection Arg as <-.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Fit.
destruct(frame_open_disjoint_memory en t parent(n2w 0)msg fp sp len _ _ _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Fit (load_cell_word en msg 40)(load_cell_word en msg 48) Run)as(ch & _ & Ret & _ & _ & Field & _).
injection Ret as <-.
destruct(opening_heap_frame en t parent(n2w 0)msg hp fp sp _ Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
exact(conj Field Keep).
Qed.
Theorem opened_system_environment_heap input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start root_open x ->
Qz7e.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,has_word x(strlit "msg")msg ->empty_message x msg te ->
gas_cell t child 112=panSem.Word msg /\empty_message t msg te /\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg te Named (Sized & OrderEnv & Link & Zero).
destruct(opened_root_heap_words input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg Named Sized)as(Field & Keep).
split;[exact Field|split;[|exact Keep]].
split;[exact Sized|split;[exact OrderEnv|]].
split;unfold gas_cell;rewrite Keep;[exact Link|rewrite frame_slot_offset by(pose proof(w2n_lt msg);unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia].
Qed.
Theorem opened_system_environment input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start root_open x ->
Qz7e.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,has_word x(strlit "msg")msg ->empty_message x msg te ->
gas_cell t child 112=panSem.Word msg /\empty_message t msg te.
Proof.
intros D start U P Site Enter Run Time msg te Mx Empty.
destruct(opened_system_environment_heap input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg te Mx Empty)as(Field & Env & _);auto.
Qed.
End Qzdc9.

Module Qzdca.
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
Import Qz196 Qze5.
Import Qz4d0 Qz6d7 Qz630 Qz9d3 Qz19d Qz9e0 Qz9df Qz1a3 Qz22 Qz60f Qz5f2 Qz2a3 Qz2c9 Qz2f7 Qz4b9 Qz50.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdc9 Qz9e1 Qzd87 Qz4ba Qz4be Qz4da Qzdb.


Lemma process_message_open_prefix {F}(s b:state 64 F)msg:
caller_path(child_binding(strlit "frame_open"))root_open b process_body s ->has_word s(strlit "msg")msg ->
has_word b(strlit "msg")msg /\memory b=memory s.
Proof.
intros Path Msg;pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps.
change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail]
(Seq depth_guard_command guarded_open)s root_open b)in Steps.
destruct Steps as(x & u & [= <-] & Guard & x1 & v & [= <-] & Skip & x2 & w & [= <-] & Parent & x3 & z & [= <-] & Cont & _ & <-).
inversion Guard;subst;match goal with E:evaluate(depth_guard_command,_)=(None,_) |- _=>apply depth_guard_state in E;subst end.
unfold guarded_open in Skip;inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold parent_bind in Parent;inversion Parent;subst;unfold parent_cont_bind in Cont;inversion Cont;subst.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg|reflexivity].
Qed.
End Qzdca.

Module Qzdcb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz31c Qz4dc Qz9ba Qz9be Qz9c0 Qz9bc Qz9b6 Qz4bf Qz9c1 Qz60f Qz5f2 Qz743 Qz1a3 Qz2ff Qz516.
Import Qz162 Qz9c7 Qz9ce Qz73d Qz2f0 Qz437 Qz22.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Theorem system_message_authorization input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start system_route last ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists te,sourceBase<=w2n te /\w2n te+200<=w2n msg /\w2n msg+176<=scratchStart /\
gas_cell last msg 8=panSem.Word te /\gas_cell last te 152=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(reached_system_first_read_target start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
assert(Last:has_word last(strlit "target")ptr).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ C _ _ Root) Route);exact Target. }
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & Low & Top & Al & Zero & Next & Gap).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(new_message_heap_prefix st _ _ (proj1 Map) B)as(base & Old & Ret & Keep);
change(heap_ptr_at en base)in Old;unfold heap_ptr_at in Old,Next;rewrite Next in Old;injection Old as <-;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & Eqm & Region);rewrite Ret in Eqm;injection Eqm as <-;subst end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")(heap_next te(n2w 200))) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(m:=heap_next te(n2w 200))in *.
assert(Tb:has_word entry(strlit "te")te)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te).
assert(Range:w2n m+176<=scratchStart)by(destruct Region as(hp & fp & sp & Ptr & Order' & Bound);destruct Order' as(_ & Hi & _);change(w2n hp<=scratchStart)in Hi;lia).
assert(Room:w2n m+176<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n m+176<=2952790016)in Range;lia).
set(slot:=(te+n2w 152)%w).
assert(A:w2n slot=w2n te+152)by(unfold slot;rewrite frame_slot_offset by lia;reflexivity).
assert(Z:memory entry slot=panSem.Word(n2w 0)).
{ unfold entry;cbn[set_var set_locals memory];rewrite Keep by lia;exact Zero. }
assert(Fact:environment_fact te slot (panSem.Word(n2w 0)) false entry m).
{ split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|split;[discriminate|split;[lia|exact Z]]]]]]. }
destruct(installed_environment_fields te slot (panSem.Word(n2w 0)) entry last m Fact Rest)as(_ & Ml & _ & _ & Field & _ & Clean).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists te;auto 6.
Qed.
End Qzdcb.

Module Qzdcc.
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
Import Qz6c3 Qzd8d Qzd8a.
Import Qz29e Qz384 Qz55b.
Definition delegation_site (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "set_delegation")|_=>false end.
Definition auth_guard:=Cmp NotEqual (header_load(strlit "te")152)(Const(n2w 0)).
Definition auth_work:=match depth_authorizations with If _ yes _=>yes|_=>Skip end.
Example authorization_shape:depth_authorizations=If auth_guard auth_work Skip.
Proof. reflexivity. Qed.
Example nested_delegation_excluded:forallb(excluded_entry delegation_site nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma zero_authorization_test {F}(s:state 64 F) te w:
has_word s(strlit "te")te ->gas_cell s te 152=panSem.Word(n2w 0) ->
eval s auth_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros Te V Test;unfold auth_guard in Test;cbn [eval]in Test.
destruct(eval s(header_load(strlit "te")152))as[[[val]| |]|]eqn:R;try discriminate Test.
destruct(local_field_pointer s _ _ val R)as(p & P & Read);unfold has_word in P,Te;rewrite Te in P;injection P as <-.
rewrite V in Read;injection Read as <-;now injection Test.
Qed.
Lemma zero_authorization_excludes {F}(s t:state 64 F)te site:
code s=guest_table ->has_word s(strlit "te")te ->gas_cell s te 152=panSem.Word(n2w 0) ->
reached depth_authorizations s site t ->delegation_site site=false.
Proof.
intros C Te V R;rewrite authorization_shape in R;destruct(reach_first _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[reflexivity|].
inversion Edge;subst;match goal with H:eval _ auth_guard=Some(ValWord ?w) |- _=>rewrite(zero_authorization_test _ te w Te V H)in Tail end.
exact(excluded_reach _ _ nested_delegation_excluded Skip _ site t C eq_refl Tail).
Qed.
Definition dispatch_after_authorizations:=match after_message_read with Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Example depth_environment_shape:after_message_read=Dec(strlit "te") One (header_load(strlit "msg")8)
(Seq depth_authorizations dispatch_after_authorizations).
Proof. reflexivity. Qed.
Example dispatch_suffix_excludes:excludes_site delegation_site nested_prepare dispatch_after_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma empty_depth_no_delegation {F}(en t:state 64 F) ev msg te site:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en site t ->delegation_site site=false.
Proof.
intros C Ev De Msg Te Zero R;rewrite depth_message_origin in R.
destruct(reach_first _ _ _ _ R)as[(<- & _)|(a & u & Edge & Tail)];[reflexivity|];inversion Edge;subst.
- exact(excluded_reach _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail).
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & v & E & Path)];[reflexivity|];unfold depth_message_decl in E;inversion E;subst.
match goal with H:eval en _=Some _ |- _=>rewrite(frame_slot_read en ev 112 msg Ev De Msg)in H;injection H as <- end.
rewrite depth_environment_shape in Path.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(Bind:has_word ms(strlit "msg")msg)by(unfold ms,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Read:forall v,eval ms(header_load(strlit "msg")8)=Some v ->v=ValWord te).
{ intros v H;unfold header_load in H;cbn[eval]in H;rewrite(increment_eval ms _ _ (n2w 8) Bind)in H;cbn[ValWord mem_load mem_load_f is_wf_shape]in H.
destruct(classical_dec _)in H;[change(memory ms(msg+n2w 8)%w)with(gas_cell en msg 8)in H;rewrite Te in H;now injection H|discriminate H]. }
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(q & v & Step & More)];[reflexivity|];inversion Step;subst.
match goal with H:eval ms _=Some _ |- _=>pose proof(Read _ H)as -> end.
destruct(reach_first _ _ _ _ More)as[(<- & _)|(q & v & Step' & Rest)];[reflexivity|];inversion Step';subst.
+ refine(zero_authorization_excludes (set_var(strlit "te")(ValWord te)ms) t te site C _ Zero Rest);unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ refine(excluded_reach _ _ nested_delegation_excluded _ _ _ _ _ dispatch_suffix_excludes Rest).
match goal with E:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C) end.
Qed.
End Qzdcc.

Module Qzdcd.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Theorem system_packet_before_incorporation input ctxt s0 k before out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
opened_tail_preserves_marks start lower ->
reached Qz1d.entry_call start system_incorporate_then_mark before ->has_word before(strlit "out")out ->lower<=clock before ->
returned_packet before out.
Proof.
intros D start U P Process Parent Out Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(system_incorporation_message start before out C Parent Out)as(call & en & ret & msg & Site & Msg & Enter & In & Run & Frame & Mem & T & Strict).
pose proof(evaluate_clock _ _ _ _ Run)as EndTime.
destruct(system_message_target start call msg (lower+1) M B Site U P ltac:(lia) Msg)as(ptr & Low & Region & Value).
assert(R:allocated_region en msg /\ gas_cell en msg 24=panSem.Word ptr).
{ change(allocated_region(state_frame en)msg /\gas_cell(state_frame en)msg 24=panSem.Word ptr);rewrite Frame;auto. }
destruct R as(R & V).
assert(Packet:returned_packet ret out).
{ refine(ordinary_target_packet en ret msg ptr out (path_code _ _ C _ _ Enter) In R V Low Run _).
intros x mid frame At Call Cut;pose proof(reached_trans _ _ _ _ _ _ Enter At)as Root.
destruct(wrapper_frame_record start x mid process_body frame lower M B U P (or_introl eq_refl) Root Call ltac:(lia))as(Floor & Fit & _).
destruct(opened_process_returns_marks input ctxt s0 k lower D U P Process x mid frame Root Call ltac:(lia))as(sp & fp & X & Y & Bound & Al & Ord).
split;[exact Floor|split;[change(w2n frame+280<=18446744073709551616);change(w2n frame+280<=2965299200)in Fit;lia|]].
exists sp,fp;auto. }
destruct Packet as(sp & fp & H & Ord);exists sp,fp;rewrite Mem;auto.
Qed.
End Qzdcd.

Module Qzdce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz9e0 Qzd89 Qz9e1 Qz9df Qz50 Qzdb Qz39b Qz5 Qz3 Qz7e Qz19d Qz659 Qz154 Qzd7d Qz830 Qz51 Qz38f Qz390 Qz84a Qz2a5 Qz1 Qz1a2.
Open Scope N_scope.


Definition restore_body:=function_body guestFn_state_restore.






Local Opaque evaluate guest_table restore_body.
End Qzdce.

Module Qzdcf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qz4d6 Qz4da Qze6 Qz321.
Local Opaque route_site evaluate guestAst guest_table.
Import Qzd87.
Lemma output_prefix_heap {F}(s t:state 64 F)q hp fp sp:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->follows_route out_path route_body s q t ->
let next:=heap_next hp(n2w 96) in arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp+96<=w2n next /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C P O H next;unfold next;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz7e.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[unfold arena_pointers;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[exact Room|]]].
intros cell Below;cbn[set_var set_locals memory];rewrite Clean.
+ cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+ left;lia.
Qed.
End Qzdcf.

Module Qzdd0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz31c Qz4dc Qz9ba Qz9be Qz9c0 Qz9bc Qz9b6 Qz4bf Qz9c1 Qz60f Qz5f2 Qz743 Qz1a3 Qz2ff Qz516.
Import Qz162 Qz9c7 Qz9ce Qz73d Qz2f0 Qz437 Qz22.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz9cf Qz9d0 Qz9c8 Qz9d1.
Import Qz9d2 Qz4eb.
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Context (slot:N)(slot_range:56<=slot<=80).
Definition value_fact (early:bool)(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
gas_cell s msg slot=gas_cell entry msg slot /\(early=true ->locals s=locals entry /\globals s=globals entry).
Definition value_phase early ds p:=forall s last,value_fact early s ->follows_route ds p s system_route last ->gas_cell last msg slot=gas_cell entry msg slot.
Lemma value_store early off e ds b:
(early=true /\ off+8<=slot /\List.In e system_scalar_rhs \/slot<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs entry ->
value_phase early ds b ->value_phase early (seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last (Map & M & Region & Old & Eq) (q & u & [= <-] & Edge & Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as(L & G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply mapped_preserved;eassumption|split;[unfold has_word;now rewrite L|split;[eapply region_globals;eassumption|split]]].
- destruct Region as(hp & fp & sp & Ptr & Ord & End);pose proof(w2n_lt hp)as Top;rewrite <-Old;unfold gas_cell.
destruct Bound as[(-> & Small & Member)|Large].
+ destruct(Eq eq_refl)as(Le & Ge).
destruct(bounded_store_effect _ _ s u None _ 8 (increment_eval s _ msg(n2w off) M)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia) Run)as(_ & Keep).
apply Keep;right;rewrite !frame_slot_offset by lia;lia.
+ apply(store_above s u _ _ (msg+n2w off)%w(w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) Run);rewrite frame_slot_offset by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma value_table early key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
value_phase false ds b ->value_phase early (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last (Map & M & (hp & fp & sp & Ptr & Ord & End) & Old & Eq) (q & u & [= <-] & Edge & Tail).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w slot)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold gas_cell;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma value_skip early ds b:Skip<>b ->value_phase early ds b ->value_phase early (seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end;eapply More;eassumption.
Qed.
Theorem constructed_value_footprint:scalar_inputs entry ->value_phase true system_field_steps system_fields.
Proof.
intro Width;repeat first [apply value_store;[first[right;split;lia|left;split;[reflexivity|split;[lia|cbn[system_scalar_rhs List.In];tauto]]]|discriminate|exact Width|]|
apply value_table;[discriminate|discriminate|]|apply value_skip;[discriminate|]].
intros s last (_ & _ & _ & Old & _) (_ & <-);exact Old.
Qed.
End Flag.

Theorem system_value_after_fields {F}(entry last:state 64 F) slot (slot_range:56<=slot<=80) msg te target data len be sender c n:
mapped entry ->has_word entry(strlit "m")msg ->allocated_region entry msg ->
has_word entry(strlit "te")te ->has_word entry(strlit "target")target ->
has_word entry(strlit "data")data ->has_word entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry system_route last ->
gas_cell last msg slot=gas_cell entry msg slot.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(constructed_value_footprint entry msg slot slot_range _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold has_word in *;cbn[system_scalar_rhs List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as <-;reflexivity.
Qed.
Lemma fresh_value_region {F}(s t:state 64 F) ret j:j<22 ->code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\allocated_region t m /\gas_cell t m (8*j)=panSem.Word(n2w 0).
Proof.
intros Small C Arena Run;destruct(constructed_region s t ret C Arena Run)as(m & -> & R).
destruct(new_message_heap_prefix s t _ C Run)as(p & Hp & V & _);injection V as <-.
destruct Arena as(hp & fp & sp & (H & _) & Ord);unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h & f & a & _ & _ & Bound);pose proof(w2n_lt h);lia).
destruct(fresh_message_words s t hp _ C H ltac:(unfold ordered_arenas in Ord;tauto) Fit Run)as(_ & Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero j Small)]].
Qed.
Theorem reached_system_value_word input ctxt s0 k last msg lower j:7<=j<=10 ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start system_route last ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->gas_cell last msg (8*j)=panSem.Word(n2w 0).
Proof.
intros Small D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Steps))as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(reached_constructor_inputs _ _ C At)as(ptr & d & n & c & len & T & Data & Len & Code).
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & _).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached Qz1d.entry_call start Qz4dc.system_fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,global_word s0 key ->global_word u key).
{ intros key H;apply(reached_global_word _ _ _ _ _ Ru);exact H. }
assert(Be:global_word u(strlit "be"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:global_word u(strlit "vm_system_address"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be & Be);destruct Send as(sender & Send).
inversion New;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map)as Mu;destruct(fresh_value_region st _ _ j ltac:(lia) (proj1 Map) Arena B)as(m & -> & Region & Zero) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:has_word entry(strlit "m")m)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold has_word in M;rewrite(lexical_slot _ _ _ _ (strlit "m") entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu) Rest)in M.
unfold has_word in W;rewrite W in M;injection M as <-.
rewrite(system_value_after_fields entry last (8*j) ltac:(lia) m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Qzdd0.

Module Qzdd1.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0 Qz9c2 Qz4d1.
Definition system_dispatch_inputs {F}(s:state 64 F)msg :=
(exists ptr,sourceBase<=w2n ptr /\gas_cell s msg 24=panSem.Word ptr /\gas_cell s msg 32=panSem.Word ptr) /\
forall j,7<=j<=10 ->gas_cell s msg (8*j)=panSem.Word(n2w 0).
End Qzdd1.

Module Qzdd2.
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
Import Qz6c3 Qzd8d Qzd8a.
Import Qz29e Qz384 Qz55b.
Import Qzdcc.
Lemma empty_authorization_return {F}(en s t:state 64 F) ev msg te:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en depth_authorizations s ->evaluate(depth_authorizations,s)=(None,t) ->t=s.
Proof.
intros C Ev Dom Msg Env Zero At Run;rewrite authorization_shape in At,Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s auth_guard)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run auth_guard auth_work Skip s w V)as Step.
destruct(negb(bool_decide(w=n2w 0)))eqn:Branch.
- assert(R:reached depth_prepare en auth_work s)by(eapply reached_child;[exact At|exact Step]).
set(site:=Call(Some(None,None))(strlit "set_delegation")[]:prog 64).
assert(Here:reached depth_prepare en site s)by(eapply reached_child;[exact R|apply seq_left_run]).
pose proof(empty_depth_no_delegation en s ev msg te site C Ev Dom Msg Env Zero Here)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Import Qz50.
Section Paths.
Context {F:Type}(en:state 64 F).
Definition preserves_frame_on_return p:=forall s t, reached depth_prepare en p s ->
evaluate(p,s)=(None,t) ->state_frame t=state_frame s.
Fixpoint frame_path(p:prog 64):Prop:=
if excludes_site dispatch_mark nested_prepare p then True else match p with
|Dec _ _ _ b=>frame_path b
|Seq a b=>frame_path a /\frame_path b /\
(excludes_site dispatch_mark nested_prepare b=false ->preserves_frame_on_return a)
|Call(Some(None,None)) f _=>nested_prepare f=true
|_=>False end.
Local Opaque guest_table evaluate.
Lemma frame_path_sound p:frame_path p ->forall s site t,code s=guest_table ->
reached depth_prepare en p s ->reached p s site t ->dispatch_mark site=true ->state_frame t=state_frame s.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn [frame_path] in Check;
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
Lemma frame_skip_prefix:preserves_frame_on_return Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. Qed.
Lemma installed_frame_path:preserves_frame_on_return depth_authorizations ->frame_path depth_prepare.
Proof.
intro Auth;change (True /\ (True /\ (True /\ ((nested_prepare (strlit "prepare_dispatch")=true) /\ True /\ (true=false ->preserves_frame_on_return (Call (Some (None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->preserves_frame_on_return Skip)) /\ (false=false ->preserves_frame_on_return depth_authorizations)) /\ (false=false ->preserves_frame_on_return Skip)).
repeat split;intros;try discriminate;try exact Auth;apply frame_skip_prefix.
Qed.
End Paths.
Theorem empty_dispatch_caller_frame {F}(en st:state 64 F) ev msg te site args:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en site st ->calls_here site(strlit "prepare_dispatch")args ->
state_frame st=state_frame en.
Proof.
intros C Ev Dom Msg Env Zero At Here.
assert(Mark:dispatch_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Auth:preserves_frame_on_return en depth_authorizations).
{ intros s t P E;rewrite(empty_authorization_return en s t ev msg te C Ev Dom Msg Env Zero P E);reflexivity. }
exact(frame_path_sound en depth_prepare (installed_frame_path en Auth) en site st C (reached_root _ _) At Mark).
Qed.
Import Qz320 Qz46b Qz6d2.
Definition dispatch_entry_mark(p:prog 64):=match p with
|Dec k One _ (Seq (If _ (DecCall _ _ f _ _) _) _)=>bool_decide(k=strlit "msg") &&bool_decide(f=strlit "get_pre_state_account")
|_=>false end.
Definition dispatch_named(f:funname):=bool_decide(f=strlit "prepare_dispatch").
Example dispatch_call_origin:origins_checked dispatch_entry_mark no_origin dispatch_named.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_body_marked:dispatch_entry_mark dispatch_body=true.
Proof. reflexivity. Qed.
Theorem empty_dispatch_entry_frame {F}(en st:state 64 F) ev msg te:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en dispatch_body st ->state_frame st=state_frame en.
Proof.
intros C Ev Dom Msg Env Zero At;destruct dispatch_call_origin as(D & Parents).
destruct(reached_incoming _ _ _ D Parents depth_prepare en st dispatch_body C eq_refl eq_refl At dispatch_body_marked)
as(site & s & R & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold dispatch_named in Name;apply bool_decide_spec in Name;subst f.
exact(empty_dispatch_caller_frame en s ev msg te site args C Ev Dom Msg Env Zero R Here).
Qed.
End Qzdd2.

Module Qzdd3.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Definition dispatch_value_load:exp 64:=panLang.Load (Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)).


Lemma system_dispatch_creation_guard {F}(s:state 64 F)msg w:
has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->eval s route_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros Msg ((ptr & Low & Cell & Recipient) & _) G.
change(eval s(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as <-;rewrite Cell in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Lemma system_dispatch_value_load {F}(s:state 64 F)msg v:
has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->eval s dispatch_value_load=Some v ->v=zero256.
Proof.
intros Msg (_ & Values) Read;unfold dispatch_value_load in Read;cbn[eval]in Read;rewrite(increment_eval _ _ _ _ Msg)in Read.
change(mem_load(Comb[One;One;One;One])(msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some v)in Read.
cbn[mem_load mem_load_f]in Read.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in Read.
repeat rewrite <-WORD_ADD_ASSOC in Read;repeat rewrite word_add_n2w in Read.
change(56+8)with 64 in Read;change(56+(8+8))with 72 in Read;change(56+(8+(8+8)))with 80 in Read.
repeat match type of Read with context[classical_dec ?R]=>destruct(classical_dec R);try discriminate Read end.
pose proof(Values 7 ltac:(lia))as A;pose proof(Values 8 ltac:(lia))as B;pose proof(Values 9 ltac:(lia))as C;pose proof(Values 10 ltac:(lia))as D.
unfold gas_cell in A,B,C,D;change(8*7)with 56 in A;change(8*8)with 64 in B;change(8*9)with 72 in C;change(8*10)with 80 in D.
rewrite A,B,C,D in Read;now injection Read as <-.
Qed.
Theorem system_dispatch_value_test {F}(s t:state 64 F)msg pc ls sh vs ret:
code s=guest_table ->has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->
extra.OPT_MMAP(eval s)[dispatch_value_load]=Some vs ->lookup_code guest_table(strlit "u256_is_zero")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 1).
Proof.
intros C M V A L Run;cbn[extra.OPT_MMAP]in A;destruct(eval s dispatch_value_load)as[x|]eqn:E;try discriminate A.
rewrite(system_dispatch_value_load s msg x M V E)in A;injection A as <-;exact(iszero_call pc ls sh (dec_clock s) t ret C L Run).
Qed.
End Qzdd3.

Module Qzdd4.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Definition recipient_code_site := match dispatch_tail with Seq _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ r)))=>r|_=>Skip end.
Definition recipient_load:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition create_arm:=match dispatch_tail with Seq (If _ a _) _=>a|_=>Skip end.
Definition live_arm:=match dispatch_tail with Seq _ (Dec _ _ _ (DecCall _ _ _ _ (Seq (If _ a _) _)))=>a|_=>Skip end.
Definition live_guard:exp 64:=Cmp Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Example recipient_prefix:dispatch_tail=Seq(If route_guard create_arm Skip)
(Dec(strlit "recipient")One recipient_load(DecCall(strlit "vz")One(strlit "u256_is_zero")[dispatch_value_load]
(Seq(If live_guard live_arm Skip)recipient_code_site))).
Proof. reflexivity. Qed.
Local Opaque recipient_code_site live_arm create_arm route_guard dispatch_tail.
Local Lemma past_skipped_branch {F}(s u:state 64 F)g arm rest q f args:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->calls_here q f args ->
reached (Seq(If g arm Skip)rest)s q u ->reached rest s q u /\
reached (Seq(If g arm Skip)rest)s rest s.
Proof.
intros Zero Here Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & _)|(p & st & Edge & Tail)];[contradiction|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(b & t & Branch & Sub)];[contradiction|].
inversion Branch;subst;match goal with E:eval _ _=Some(ValWord ?w) |- _=>rewrite(Zero w E)in Sub end.
lazymatch type of Sub with reached _ ?src _ _=>change(reached Skip src q u)in Sub end;destruct(reach_first _ _ _ _ Sub)as[(<- & _)|(? & ? & Bad & _)];[contradiction|inversion Bad].
- match goal with E:evaluate(If _ _ _,_)=(None,_) |- _=>pose proof E as Run end.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
specialize(Zero w eq_refl);subst w;cbn in Run.
rewrite(evaluate_eqn Skip)in Run;injection Run as <-.
split;[exact Tail|eapply reached_child;[apply reached_root|apply seq_right_run;assumption]].
Qed.
End Qzdd4.

Module Qzdd5.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Definition code_resume_tail:=local_tail recipient_code_site.
Definition delegation_guard_tail:=match code_resume_tail with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ rest))=>rest|_=>Skip end.
Definition result_field i:=RField i (Var Local(strlit "rcode")):exp 64.
Example code_resume_shape:code_resume_tail=Dec(strlit "code")One(result_field 0)(Dec(strlit "code_n")One(result_field 1)
(DecCall(strlit "da")One(strlit "get_delegated_code_address")[result_field 0;result_field 1]delegation_guard_tail)).
Proof. reflexivity. Qed.
Lemma returning_declaration_frame {F} name sh e p root(start s t:state 64 F)ret:
reached root start (Dec name sh e p)s ->evaluate(Dec name sh e p,s)=(Some(panSem.Return ret),t) ->
exists v last,reached root start p (set_var name v s) /\evaluate(p,set_var name v s)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros Site Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ Site Run)as(v & last & Read & _ & At & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final);rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
exists v,last;split;[exact At|split;[exact Tail|rewrite Final;reflexivity]].
Qed.
Lemma delegation_test_frame {F} : @Qz50.preserves_observation F _ (fun x=>x)(function_body guestFn_get_delegated_code_address).
Proof.
apply(read_only_observation (fun x:state 64 F=>x)(fun f=>bool_decide(f=strlit "is_valid_delegation")));[|vm_compute;reflexivity].
intros f H;apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP guest_table(strlit "is_valid_delegation")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_is_valid_delegation,One)))by(vm_compute;reflexivity).
refine(@obs_decl F (strlit "is_valid_delegation") [(strlit "code",One);(strlit "n",One)] (function_body guestFn_is_valid_delegation) One Fn _).
exact(@Qz50.read_only_observation F _ (fun x=>x)(fun _=>false) no_observed_calls (function_body guestFn_is_valid_delegation) eq_refl).
Qed.
Theorem returning_delegation_guard {F} root(start s t:state 64 F)msg ret:
code s=guest_table ->reached root start code_resume_tail s ->has_word s(strlit "msg")msg ->
evaluate(code_resume_tail,s)=(Some(panSem.Return ret),t) ->
exists u z,reached root start delegation_guard_tail u /\has_word u(strlit "msg")msg /\state_frame u=state_frame s /\evaluate(delegation_guard_tail,u)=(Some(panSem.Return ret),z) /\state_frame t=state_frame z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ At Run)as(v & l & A & Body & Exit).
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ A Body)as(n & l' & A' & Next & Exit').
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ A' Next)as(vs & pc & ls & rt & val & z & last & Args & Look & _ & Test & Post & Tail & Final).
assert(Fn:FLOOKUP guest_table(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(delegation_test_frame callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End Qzdd5.

Module Qzdd6.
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
Definition journal_address (off:N):exp 64:=if off=?0 then Var Local(strlit "r") else increment(strlit "r")(n2w off).
Definition journal_store_list (fields:list(N*exp 64))(tail:prog 64):=fold_right(fun '(off,e) q=>Seq(Store(journal_address off)e)q)tail fields.
Definition journal_fields:list(N*exp 64):=[
(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,RField 0(Var Local(strlit "old")));(24,RField 1(Var Local(strlit "old")))].
Definition journal_record_cells (slot:word 64):footprint:=fun a=>w2n slot<=w2n a<w2n slot+32.
Lemma journal_address_eval {F}(s:state 64 F) slot off:has_word s(strlit "r") slot ->
eval s(journal_address off)=Some(ValWord(slot+n2w off)%w).
Proof. intro W;unfold journal_address;destruct(off=?0)eqn:E;[apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact W|exact(increment_eval _ _ _ _ W)]. Qed.
Lemma returning_journal_stores {F} root(start s t:state 64 F)fields tail slot ret:
(forall off e,List.In(off,e)fields ->off+8<=32) -> w2n slot+32<=dimword 64 ->
has_word s(strlit "r")slot ->
(forall (u:state 64 F) off e,locals u=locals s ->List.In(off,e)fields ->exists w,eval u e=Some(Val w)) ->
reached root start(journal_store_list fields tail)s ->evaluate(journal_store_list fields tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e] fs IH];intros s Sizes Bound R Types At Run.
- exists s;repeat split;assumption||reflexivity.
- cbn[journal_store_list fold_right]in Run,At.
destruct(returning_sequence (Store(journal_address off)e) _ s t ret eq_refl Run)as(u & Write & Tail).
destruct(Types s off e eq_refl(or_introl eq_refl))as(w & Scalar).
pose proof(journal_address_eval s slot off R)as Addr.
pose proof(stored_scalar _ _ _ _ _ _ Addr Scalar Write)as(_ & _ & Away).
assert(Same:locals u=locals s /\ globals u=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as <-;auto|discriminate Write]. }
destruct Same as(L & G);destruct(evaluate_invariants _ _ _ _ Write)as(D & _ & B & _).
destruct(IH u (fun k x H=>Sizes k x(or_intror H)) Bound ltac:(unfold has_word;rewrite L;exact R)
(fun v k x Lv H=>Types v k x(eq_trans Lv L)(or_intror H))
(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write)) Tail)as(z & Next & Ev & Lz & Gz & Dz & Bz & Wz).
exists z;split;[exact Next|split;[exact Ev|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold journal_record_cells;specialize(Sizes off e(or_introl eq_refl));rewrite frame_slot_offset by lia;lia.
Qed.
End Qzdd6.

Module Qzdd7.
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
Import Qz45 Qzdd6.
Definition journal_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 4)]) Skip.
Definition publish_journal:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")])(panLang.Return(Const(n2w 0)))).
Definition journal_slot(log n:word 64):word 64:=(log+n*n2w 32)%w.
Definition journal_slot_exp:exp 64:=Op asm.Add[Var Global(strlit "journal");Panop panLang.Mul[Var Global(strlit "journal_n");Const(n2w 32)]].
Lemma guard_has_room {F}(s t:state 64 F)cap:code s=guest_table ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(journal_guard,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold journal_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(trap_no_success s t _ None C E).
Qed.
Lemma journal_slot_range(log n:word 64):w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
w2n(journal_slot log n)=w2n log+w2n n*32 /\ w2n(journal_slot log n)+32<=w2n log+journal_bytes.
Proof.
intros N Fit;unfold journal_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32 || idtac;
change(journal_capacity)with 524288 in *;change(journal_bytes)with 16777216 in *;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma journal_slot_eval {F}(s:state 64 F)log n:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->eval s journal_slot_exp=Some(ValWord(journal_slot log n)).
Proof. intros G N;cbn[journal_slot_exp eval extra.OPT_MMAP];rewrite G,N;change(Some(ValWord(log+(n*n2w 32+n2w 0))%w)=Some(ValWord(journal_slot log n)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma journal_fields_bindings {F}(s:state 64 F) t kc x y:
FLOOKUP(locals s)(strlit "t")=Some(Val t) ->FLOOKUP(locals s)(strlit "kc")=Some(Val kc) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
forall(u:state 64 F) off e,locals u=locals s ->List.In(off,e)journal_fields ->exists w,eval u e=Some(Val w).
Proof.
intros T K O u off e L [E|[E|[E|[E|[]]]]];injection E as <- <-;cbn[eval];rewrite L;first[exists t;exact T|exists kc;exact K|rewrite O;first[exists x;reflexivity|exists y;reflexivity]].
Qed.
End Qzdd7.

Module Qzdd8.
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
Import Qz3 Qz1 Qz159 Qz39b Qzd57 Qzdd6 Qzdd7 Qz191 Qz7e Qz50 Qz5 Qz49.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation append_record:=(Dec(strlit "r")One journal_slot_exp(journal_store_list journal_fields publish_journal)).


Theorem journal_record_before_publish {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start append_record s ->evaluate(append_record,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\
locals z=locals s |+(strlit "r",ValWord(journal_slot log n)) /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Shape & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
assert(Sizes:forall off e,List.In(off,e)journal_fields ->off+8<=32)by(intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(u:state 64 F) off e,locals u=locals en ->List.In(off,e)journal_fields ->exists v,eval u e=Some(Val v)).
{ eapply(journal_fields_bindings en table copy x y);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
destruct(returning_journal_stores root start en last journal_fields publish_journal (journal_slot log n) ret Sizes ltac:(lia)
ltac:(apply bind_same) Types In Ev)as(z & Next & Final & L & G & D & B & W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold journal_record_cells;intro Inside;apply Away;lia.
Qed.
End Qzdd8.

Module Qzdd9.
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
Definition journal_key_length:exp 64:=panLang.Load One(increment(strlit "t")(n2w 0)).
Definition journal_after_guard:=Dec(strlit "klen")One journal_key_length(copied_key_before(Dec(strlit "r")One journal_slot_exp(journal_store_list journal_fields publish_journal))).
Definition journal_older_frame {F}(s t:state 64 F)(hp log:word 64):=forall a,w2n a+8<=w2n hp ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Definition journal_write_frame {F}(s t:state 64 F)(hp next log:word 64):=
forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Lemma journal_before_increment_frame {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start journal_after_guard s ->evaluate(journal_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(journal_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
exists z,fin,(heap_next hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzdd9.

Module Qzdda.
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
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Lemma tables_across_journal_frame {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp(w_log w) ->
withdrawal_tables t bo arr idx w.
Proof.
intros State Hp Ht Al Span Gl D B W.
pose proof State as(old & a & d & e & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Gr).
unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-.
assert(H:header_words_frame s t w bo).
{ intros b n cell Header [Lo Hi];apply W.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try lia.
destruct(Sep(w_log w)journal_bytes(or_intror(conj eq_refl eq_refl)));lia. }
refine(withdrawal_tables_transfer s t bo arr idx w hp next State Hp Ht Al Span Gl D H _);exists a,d,e.
apply(group_older_frame s t hp next (withdrawal_owned w bo arr)(withdrawal_table_list w a d e) Gr (proj1 Span) D B).
intros x Old Away;apply(W x Old);apply(Away (w_log w) journal_bytes);unfold withdrawal_owned,withdrawal_regions,journal_output_regions;auto 8.
Qed.
End Qzdda.

Module Qzddb.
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
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Lemma withdrawal_set_bounds {F}(s:state 64 F)bo arr idx w hp:
withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->forall b n,withdrawal_owned w bo arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(old & a & d & e & P & _ & _ & _ & _ & _ & _ & _ & Low & Key & Past & Gap & Fit & Floor & BGap & Bt & Lr & Lw & Ls & End & _)H.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;change(w2n sponge_frontier)with 2701132496 in Floor.
intros b n [[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];change(w2n(n2w sourceBase:word 64))with 2701131776 in *;change sourceBase with 2701131776 in *;change journal_bytes with 16777216 in *;lia.
Qed.
Lemma withdrawal_key_segment w bo arr (key:word 64):sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
forall cell,query_words key 20 cell ->exists b n,withdrawal_owned w bo arr b n /\contained_word b n cell.
Proof.
intros Lo Hi cell(j & J & ->);exists(n2w sourceBase),(w2n(w_bs w)-sourceBase);split;[unfold withdrawal_owned,withdrawal_regions;auto 8|].
unfold contained_word;rewrite(query_cell_address key 20 j)by(pose proof(w2n_lt(w_bs w));lia).
change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in *;lia.
Qed.
Theorem withdrawal_set_keeps_tables {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Select Low Before T K V Run.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & _ & _ & _ & _ & _ & _ & _ & _ & Group).
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds;pose proof(withdrawal_key_segment w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=address_table dest a \/target=address_table dest d \/target=address_table dest e ->
(forall q,List.In q others ->table_address target<>table_address q) ->
(forall q,List.In q(target::others) ->List.In q(withdrawal_table_list w a d e)) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop(withdrawal_owned w bo arr)(replace_arrays target new::others) /\header_words_frame s t w bo).
{ intros target others Which Diff Included.
assert(Group':instance_group s hp(withdrawal_owned w bo arr)(target::others))by(exact(same_table_members _ _ _ _ _ Included Group)).
assert(Addr:table_address target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:table_bytes target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(insert_in_table_group s t hp (withdrawal_owned w bo arr) target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b & n & O & C);exists b,n;split;[left;exact O|exact C])
ltac:(rewrite Bytes;exact Span) Hp Al Fit M ltac:(rewrite Addr;exact T) K V Run)
as(stop & new & H & A & R & Gr & Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Head C;apply(Frame b n cell);[left;exact(header_segment_owned _ _ _ _ _ Head)|exact C]. }
assert(Final:forall stop a' d' e',heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
instance_group t stop(withdrawal_owned w bo arr)(withdrawal_table_list w a' d' e') ->header_words_frame s t w bo ->withdrawal_tables t bo arr idx w).
{ intros stop a' d' e' P A Sz G W;eapply(withdrawal_tables_transfer s t bo arr idx w hp stop State Hp P A Sz (set_frames_withdrawal_globals s t ret(proj1 M) Run)(proj1(evaluate_invariants _ _ _ _ Run))W);exists a',d',e';exact G. }
Ltac instance_diff:=intros q [<-|[<-|[]]] Eq;apply(f_equal w2n)in Eq;cbn[address_table table_address]in Eq;lia.
Ltac members:=intros q;cbn[withdrawal_table_list List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work (address_table(w_bt w)a)[address_table(w_rd w)d;address_table(w_wr w)e](or_introl eq_refl)ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
exact(Final stop new d e H A Span' G W).
- destruct(Work (address_table(w_rd w)d)[address_table(w_bt w)a;address_table(w_wr w)e](or_intror(or_introl eq_refl))ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
refine(Final stop a new e H A Span' _ W);eapply same_table_members;[|exact G];members.
- destruct(Work (address_table(w_wr w)e)[address_table(w_bt w)a;address_table(w_rd w)d](or_intror(or_intror eq_refl))ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
refine(Final stop a d new H A Span' _ W);eapply same_table_members;[|exact G];members.
Qed.
End Qzddb.

Module Qzddc.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza18 Qza19 Qza1c Qz4b Qz162 Qz3c Qz1b.
Import Qzd4c Qzb24 Qz2a0 Qzd01 Qz9f3 Qz1.
Import Qz1a2 Qzd4d Qz183 Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qz9f2 Qzcf3 Qzcf4 Qz1d Qz7e Qz19d Qz8c Qz9b4 Qz2ff Qzd53.
Import Qzd54 Qzd55 Qz9f6.
Import Qzd6d Qz46 Qzdb Qzd24 Qzcf6.
Definition deposit_heap_frame {F}(root s:state 64 F)(floor hp:word 64):=
globals s=globals root |+(strlit "heap_ptr",ValWord hp) /\
forall a,w2n a+8<=w2n floor ->memory s a=memory root a.
Definition deposit_loop_state {F}(root s:state 64 F)floor:=exists base used cap hp,
has_word s(strlit "dep")base /\has_word s(strlit "dep_n")used /\has_word s(strlit "dep_cap")cap /\
deposit_buffer_bounds floor base used cap hp /\deposit_heap_frame root s floor hp.
Lemma deposit_frame_output {F}(s t:state 64 F) bo arr idx floor hp:
heap_ptr_at s floor ->request_output_state s bo arr idx ->deposit_heap_frame s t floor hp ->
w2n floor<=w2n hp<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
request_output_state t bo arr idx.
Proof.
intros Q (old & buf & bs & tab & H & Sk & Low & Gap & (Bo & Bound & (cap & Pc & Fits & Hi) & Cells) & Rows) (G & W) Size D B.
unfold heap_ptr_at in Q,H;rewrite Q in H,Pc;injection H as <-;injection Pc as <-.
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact Bo|split;[exact Bound|split;[exists hp;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]|]]].
intros off v Member;destruct(Cells _ _ Member)as(Sz & Dom & V);split;[exact Sz|split;[rewrite D;exact Dom|unfold gas_cell;rewrite W;[exact V|rewrite frame_slot_offset by(pose proof(w2n_lt floor);lia);lia]]].
- apply(enlarge_block_cap t floor hp bs tab _);[|lia].
apply(block_middle_frame s t floor bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact D|exact B|intros;apply W;assumption].
Qed.
Lemma deposit_frame_allocate {F}(root s t:state 64 F)floor hp next:
deposit_heap_frame root s floor hp ->globals t=globals s |+(strlit "heap_ptr",ValWord next) ->
memory t=memory s ->deposit_heap_frame root t floor next.
Proof.
intros(G & W)New Mem;split;[rewrite New,G;apply fmap_ext;intro x;rewrite !FLOOKUP_UPDATE;destruct(decide _);reflexivity|intros a A;rewrite Mem;exact(W a A)].
Qed.
Lemma deposit_frame_write {F}(root s t:state 64 F)floor hp low len:
deposit_heap_frame root s floor hp ->globals t=globals s ->w2n floor<=low ->
unchanged_around_bytes s t low len ->deposit_heap_frame root t floor hp.
Proof. intros(G & W)New Order Write;split;[congruence|intros a A;rewrite Write by(left;lia);exact(W a A)]. Qed.
End Qzddc.

Module Qzddd.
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
Import Qz3 Qz1 Qz46 Qz4eb Qz5.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition after_account_lookup:=match function_body guestFn_create_ether with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition after_account_copy:=match after_account_lookup with Seq _ q=>q|_=>Skip end.
Definition account_copy_call:=match after_account_lookup with Seq p _=>p|_=>Skip end.
Definition after_account_add:=match after_account_copy with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition commit_balance:=match after_account_add with Seq _ q=>q|_=>Skip end.
Lemma return_bind_width {F} key sh f args q(s t:state 64 F)rv vs pc ls rt val z:
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return rv),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh.
Proof. intros Run A L B;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,L in Run;destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,B in Run;destruct(_ && _)%bool eqn:Check;[apply andb_true_iff in Check as(X & _);apply bool_decide_spec in X;exact X|discriminate Run]. Qed.
Lemma copied_balance_store {F}(s t:state 64 F)hp v:
has_word s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros A V Shape Room Run;set(dst:=(hp+n2w 8)%w).
assert(E:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])=Some(ValWord dst)).
{ cbn[eval extra.OPT_MMAP];unfold has_word in A;rewrite A;change(Some(ValWord(hp+(n2w 8+n2w 0))%w)=Some(ValWord dst));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Off:w2n dst=w2n hp+8)by(apply frame_slot_offset;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Ev;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Ev;rewrite V in Ev;injection Ev as <-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]). rewrite Len,Size,Shape;reflexivity. }
destruct(bounded_store_effect _ (Var Local(strlit "nb")) s t None dst 32 E ltac:(lia) Width Run)as(G & W);split;[exact G|intros a Old;apply W;left;lia].
Qed.
End Qzddd.

Module Qzdde.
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
Definition before_journal_guard:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq journal_guard journal_after_guard).
Example journal_set_shape:function_body guestFn_jset=before_journal_guard.
Proof. reflexivity. Qed.
Lemma jset_before_publication_frame {F} root(start s t:state 64 F)hp log tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->reached root start (function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin next n,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(journal_before_increment_frame root start b last hp log n tab (Word x)(Word y) ret Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & h & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,h,n;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzdde.

Module Qzddf.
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
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4b Qz4d.
Import Qz45 Qzdd6.
Import Qzdd7 Qz3c.
Import Qzc2c Qz15f Qz14f Qzddc Qz162 Qz93 Qz17e Qza4 Qzdd8.

Import Qzdd9 Qzddd Qz196.
Import Qzdde Qz9b4.
Import alignment.
Definition journal_increment:prog 64:=Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]).
Definition journal_set_call:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]:prog 64.
Theorem returning_jset_writer_frame {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.

Theorem returning_jset_writer {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(returning_jset_writer_frame root start s t hp log tab key val ret M H Fit Bound J Cap T K V At Run)
as(en & fin & rv & next & n & Visit & Tail & Frame & Clock & T' & K' & V' & Align & Span & Count & Names & Domain & Byte & Write).
exists en,fin,rv,next,n;repeat first[assumption|split].
intros a Low Away;exact(Write a(or_introl Low)Away).
Qed.
End Qzddf.

Module Qzde0.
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
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Theorem withdrawal_jset_keeps_tables {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(withdrawal_set_keeps_tables en fin bo arr idx w dest key val rv (path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call)as Out.
change(withdrawal_tables(state_frame t)bo arr idx w);rewrite Frame;exact Out.
Qed.
End Qzde0.

Module Qzde1.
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
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd59 Qzd57 Qzd6f Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzd5c Qzc2d Qzd71 Qzd70.
Lemma withdrawal_tables_empty {F}(s:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->empty_transaction_storage s.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Slot & (Root & Count) & _).
exists(w_ts w),(w_storage w);auto.
Qed.
End Qzde1.

Module Qzde2.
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
Section ReturnPost.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=Qz1d.entry_call.


Definition data_stable (P:state 64 F->Prop):=forall s t,memory t=memory s ->globals t=globals s ->
memaddrs t=memaddrs s ->be t=be s ->P s ->P t.






End ReturnPost.
End Qzde2.

Module Qzde3.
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
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde1 Qzde2 Qz8c Qz7f Qzdb.
Lemma withdrawal_tables_same {F} bo arr idx w:@data_stable F(fun s=>withdrawal_tables s bo arr idx w).
Proof.
intros s t Mem G D B St;pose proof St as(hp & a & d & e & H & Al & Hi & Rest).
apply(tables_across_journal_frame s t bo arr idx w hp hp St H);[unfold heap_ptr_at;rewrite G;exact H|exact Al|lia|intros k _;now rewrite G|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Definition withdrawal_table_field name off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit name);Const(n2w off)]).
Lemma withdrawal_field_value {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->leaf_table_slot s base off tab ->
eval s(withdrawal_table_field name off)=Some(ValWord tab).
Proof.
intros G(D & V);cbn[withdrawal_table_field eval extra.OPT_MMAP];rewrite G.
change(mem_load One (base+(n2w off+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold gas_cell in V;now rewrite V|contradiction].
Qed.
Inductive withdrawal_writer:=BlockRead|TransactionRead|TransactionWrite.
Definition writer_field f:=match f with BlockRead=>withdrawal_table_field "bs" 72|TransactionRead=>withdrawal_table_field "ts" 8|TransactionWrite=>withdrawal_table_field "ts" 16 end.
Definition writer_table w f:=match f with BlockRead=>w_bt w|TransactionRead=>w_rd w|TransactionWrite=>w_wr w end.
Definition writer_function f:=match f with TransactionWrite=>strlit "jset"|_=>strlit "htab_set" end.
Definition writer_body f:=match f with TransactionWrite=>function_body guestFn_jset|_=>function_body guestFn_htab_set end.
Definition withdrawal_write_call f key v:=Call(Some(None,None))(writer_function f)[writer_field f;key;v].
Example withdrawal_writer_lookup:forall f,FLOOKUP guest_table(writer_function f)=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(writer_body f,One)).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma withdraw_write_return {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(withdrawal_tables z bo arr idx w);destruct f;
first[exact(withdrawal_set_keeps_tables en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_keeps_tables en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qzde3.

Module Qzde4.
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
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde1 Qzde2 Qz8c Qz7f Qzdb.
Import alist.
Import Qzde3 Qz684 Qz7 Qza12.
Definition withdraw_call f args:=Call(Some(None,None))f args:prog 64.
Lemma withdraw_unary {F}(s t:state 64 F)f e name body arg:
code s=guest_table ->FLOOKUP guest_table f=Some([(name,One)],(body,One)) ->eval s e=Some(ValWord arg) ->
evaluate(withdraw_call f[e],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\has_word en name arg /\
state_frame en=state_frame s /\state_frame t=state_frame fin.
Proof.
intros C Fn V Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & A & L & E & _ & ->).
change(extra.OPT_MMAP(eval s)[e]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;split;[exact E|split;[|auto]];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;destruct(decide _);congruence.
Qed.
Lemma withdraw_binary {F}(s t:state 64 F)f e1 e2 body addr val:
code s=guest_table ->FLOOKUP guest_table f=Some([(strlit "addr",One);(strlit "a",One)],(body,One)) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(withdraw_call f[e1;e2],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\has_word en(strlit "addr")addr /\has_word en(strlit "a")val /\
state_frame en=state_frame s /\state_frame t=state_frame fin.
Proof.
intros C Fn V1 V2 Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & A & L & E & _ & ->).
change(extra.OPT_MMAP(eval s)[e1;e2]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V1,V2 in A;injection A as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;exact(conj E(conj eq_refl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma tables_at_frame {F}(s t:state 64 F)bo arr idx w:state_frame t=state_frame s ->withdrawal_tables s bo arr idx w ->withdrawal_tables t bo arr idx w.
Proof. intros E S;change(withdrawal_tables(state_frame t)bo arr idx w);rewrite E;exact S. Qed.
Lemma set_account_withdrawal {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
apply(tables_at_frame u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(withdraw_write_return s u bo arr idx w TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_tables {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exact(tables_at_frame fin t _ _ _ _ Exit(set_account_withdrawal en fin bo arr idx w addr val rv Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
End Qzde4.

Module Qzde5.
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
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz993 Qz2a0.
Import Qz995 Qz68b Qz68d.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz994 Qz1a2.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qz9b7 Qzcf9 Qza12.
Local Abbreviation opttail:=(after_account_mark(function_body guestFn_get_account_optional)).
Theorem optional_tail_reached_or_mark {F} root(start s t:state 64 F) addr val:
reached root start opttail s -> code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(opttail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists mark done_ fin rv,
state_frame mark=state_frame s /\has_word mark(strlit "addr")addr /\evaluate(mark_read_call 8 "addr",mark)=(None,done_) /\
reached root start block_lookup_tail done_ /\evaluate(block_lookup_tail,done_)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin.
Proof.
intros At C Key Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & v & mid & last & A & L & _ & Get & Post & Tail & Final).
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a")))),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Test in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;rewrite Final;exact Frame.
- change(evaluate(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),after)=(Some(panSem.Return val),last))in Tail.
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
assert(Go:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Test;reflexivity]. }
assert(Fn:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(unary_forward_return root start after last _ _ _ _ _ addr _ val Go ltac:(rewrite Ca;exact Fn) K Tail)as(m & f & v' & Pre & A' & Entry & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
right;exists m,z,f,v';split;[rewrite Entry;exact Frame|split;[exact A'|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qzde5.

Module Qzde6.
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
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qz2f5.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz22.
Local Opaque guestAst guest_table.
Theorem withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->withdrawal_tables last bo arr idx w.
Proof.
intros D start At St Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & Sto & Root & Sep & Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(withdrawal_tables_transfer en last bo arr idx w hp next St Hp H Align Span).
- intros key In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run).
- exact Dom.
- intros b n x Header [Lo Hx];apply Old;destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exists a,d,e;apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros row b n x In Seg [Lo Hx];destruct(instance_span en hp row b n (proj1(proj1 Gr row In))Seg)as(L & R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[table_address address_table]in L;lia.
Qed.
End Qzde6.

Module Qzde7.
Import Qzd62.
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
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Lemma active_table_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia.
Qed.
End Qzde7.

Module Qzde8.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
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
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd6b.
Import Qzd77.
Lemma owned_message_tables_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
pose proof(proj2(instance_span s hp r b len (proj1(proj1 Gr r I))Seg));apply Keep;lia.
Qed.

Lemma message_tables_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(owned_message_tables_frame s t bs tx msg fence first _ hp stop). Qed.
End Qzde8.

Module Qzde9.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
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
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd6b.
Import Qzde7 Qzde8.
Record table_heap_frame {F}(s t:state 64 F)(hp stop:word 64):Prop:={
table_heap_before:heap_ptr_at s hp;
table_heap_after:heap_ptr_at t stop;
table_heap_aligned:aligned 3 stop;
table_heap_span:w2n hp<=w2n stop<=w2n heap_limit;
table_block_pointer:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs");
table_transaction_pointer:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts");
table_memory_domain:memaddrs t=memaddrs s;
table_byte_order:be t=be s;
table_older_words:forall a,w2n a+8<=w2n hp ->memory t a=memory s a
}.
Lemma frame_message_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G [H E A Span B T D By W];exact(message_tables_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
Lemma frame_block_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->table_heap_frame s t hp stop ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof. intros G [H E A Span B T D By W];exact(active_table_frame s t bs pl rows n bo arr tx log builder hp stop G H E A Span B T D By (fun a _=>W a)). Qed.
Lemma table_heap_frame_exit {F}(s t u:state 64 F)hp stop:
state_frame u=state_frame t ->table_heap_frame s t hp stop ->table_heap_frame s u hp stop.
Proof.
intros Eq [Ptr Stop Al Span B T Dom Byte Words].
assert(G:globals u=globals t)by exact(f_equal (@globals _ _)Eq).
assert(M:memory u=memory t)by exact(f_equal (@memory _ _)Eq).
assert(D:memaddrs u=memaddrs t)by exact(f_equal (@memaddrs _ _)Eq).
assert(E:be u=be t)by exact(f_equal (@be _ _)Eq).
constructor;unfold heap_ptr_at in *;rewrite ?G,?D,?E;try assumption.
intros a Below;rewrite M;exact(Words a Below).
Qed.
End Qzde9.

Module Qzdea.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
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
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd6b.
Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Lemma reusable_table_contents_segments {F}(s:state 64 F) hp tab size stride a:
reusable_table_contents s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,array_segments tab stride a b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(Min & Ak & An & Ao & End & (pos & next & live & slots & Layout & _))Low Str.
destruct Layout as((F0 & N0 & O0) & K0 & K1 & _).
change(2701131776<=w2n tab)in Low;intros b n [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity in *;repeat split;nia.
Qed.
Lemma runtime_group_data_frame {F}(s t:state 64 F) hp stop owns rows:
reusable_instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
reusable_instance_group t stop owns rows.
Proof.
intros(Items & Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp stop _ _ _ (table_lanes r)_ Rep Grow Width eq_refl Dom Byte (fun b n a=>W r b n a In)).
Qed.
Lemma runtime_message_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;lia.
Qed.

Import Qzde9.
Lemma runtime_heap_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G [H E A Span B T D By W];exact(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
End Qzdea.

Module Qzdeb.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz84c.
Import Qzd79 Qz849.
Import Qz842.
Import Qz538 Qz162 Qzd7a.
Import Qzd7b Qz53e Qz15a Qz46.
Import Qzd7c Qzd7d Qz39b.
Import Qzd7e.
Import Qz847 Qz84a Qzd80 Qzd7f.
Import Qzd81 Qzdea Qzd6c Qz9fa Qz9f7 Qz9fd Qz67b Qz680 Qz649 Qz51c Qz186 Qzdb Qz154.
Definition instance_cell r a:=exists b n,instance_segments r b n /\contained_word b n a.
Lemma journal_instance_cell {F}(s:state 64 F)r hp a:
let tab:=table_address r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=array_capacity arr in
reusable_instance_ready s hp r ->journal_cell tab ns ord cap a ->instance_cell r a.
Proof.
intros tab arr ns ord cap (_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _).
change(insertion_table_layout s tab(array_keys arr)ns ord pos(table_bytes r)(table_stride r)cap)in Layout.
destruct Layout as((Floor & NR & OR) & KF & KN & _).
intros[(off & Off & ->)|[(i & off & B & Off & ->)|(i & B & ->)]].
- exists tab,88;split;[left;auto|unfold contained_word;destruct Off as[->|[->| ->]];rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia].
- exists ns,((cap+1)*32);split;[right;right;left;auto|unfold contained_word].
assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) B ltac:(lia)),Of;lia.
- exists ord,((cap+1)*8);split;[right;right;right;auto|unfold contained_word;rewrite(order_slot_unsigned ord i cap OR B);lia].
Qed.
Theorem returning_delete_footprint {F}(s t:state 64 F)r hp root pos live tag ret:
let tab:=table_address r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=array_capacity arr in
reusable_instance_ready s hp r ->indexed_rollback_table s tab ns ord root(n2w(table_bytes r))pos cap live tag ->0<w2n pos ->
code s=guest_table ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
writes_within(instance_cell r)(memory s)(memory t).
Proof.
intros tab arr ns ord cap Ready Index Pos Code T Run a Outside.
destruct(classical_dec(ret=ValWord(n2w 1)))as[->|Miss].
- change(holds(word_points_to a(memory s a))(memory t)).
apply(indexed_guest_delete_frame s t tab ns ord root(n2w(table_bytes r))pos cap live tag _ Index Pos Code T Run);[|reflexivity].
intros x Eq J;change(x=a)in Eq;subst x;apply Outside;exact(journal_instance_cell s r hp a Ready J).
- pose proof(unsuccessful_deletion_preserves_frame s t ret Code Run Miss)as E;rewrite(f_equal (@memory 64 F)E:memory t=memory s);reflexivity.
Qed.
Import Qz832 Qz161 Qz599.
Theorem runtime_delete_writes {F}(s t:state 64 F)r hp ret:
reusable_instance_ready s hp r ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
writes_within(instance_cell r)(memory s)(memory t).
Proof.
intros Ready Code T Run;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & _ & _ & _ & _ & _ & _ & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Index & _)].
- pose proof(empty_delete_returns_zero s t _ ret Code T Empty Run)as ->.
pose proof(unsuccessful_deletion_preserves_frame s t _ Code Run ltac:(discriminate))as Eq.
intros a _;rewrite(f_equal (@memory 64 F)Eq:memory t=memory s);reflexivity.
- exact(returning_delete_footprint s t r hp root pos live tag ret Ready Index Pos Code T Run).
Qed.
End Qzdeb.

Module Qzdec.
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
Import Qzdeb Qzd6c Qzdea Qzd78 Qz9fa Qz39b.
Lemma apart_cell r b n a:
apart_from(fun c k=>c=b /\k=n)r ->contained_word b n a ->~instance_cell r a.
Proof. intros Sep [Lo Hi](c & k & Seg & L & H);destruct(Sep b n c k(conj eq_refl eq_refl)Seg);lia. Qed.
Theorem runtime_mutated_member {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
memaddrs t=memaddrs s ->be t=be s ->writes_within(instance_cell r)(memory s)(memory t) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r) ->
reusable_instance_group t hp owns members /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members(Items & Pairs) Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:table_address r<>table_address q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique);rewrite <-map_app,Eq;apply in_map;exact InRest. }
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes q)_ Rep (N.le_refl _) Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Writes;apply(apart_cell r b n a);[|exact Cell].
intros c k d l [-> ->] S;exact(Pairs r q R Q Diff b n d l Seg S).
- intros b n a O Cell;apply Writes;apply(apart_cell r b n a);[|exact Cell].
intros c k d l [-> ->] S;exact(proj2(Items r R)b n d l O S).
Qed.
End Qzdec.

Module Qzded.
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
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[account_index_table]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qzd77.
Theorem owned_message_record_set {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsR TxR MsgR (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists (old++fresh)warm _ Same)as(both & warm' & NewList & BothSame & WarmSame).
destruct(split_bound_lists old fresh _ BothSame)as(old' & fresh' & MidList & OldSame & TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(same_field_bindings t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r [<-|[<-|[]]];vm_compute;discriminate.
* rewrite <-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qzded.

Module Qzdee.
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
Theorem runtime_message_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s(owner_record o bs tx msg)row r ->reusable_instance_ready s hp r ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot M T Run Post.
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
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:has_word s(strlit "t")(table_address r))by(congruence).
pose proof(runtime_delete_writes s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M) Run Miss)as Eq.
destruct Ready as(Base & Width & Wide & Rep);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _) Width eq_refl Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal (@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(runtime_mutated_member s t hp owns pre r post Group Unique Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Writes Contents)as(Kept & W).
split;[|split;[exact W|intros a High;apply Writes;intros(b & len & Seg & Lo & Hi);destruct Ready as(Base & Width & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End);lia]];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto)(proj1 M) Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t (strlit "bs") ret ltac:(cbn;auto)(proj1 M) Run);exact Bs|split;[rewrite(delete_global_read s t (strlit "ts") ret ltac:(cbn;auto)(proj1 M) Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* exact(conj Kept(conj Unique Bounds)).
Qed.
End Qzdee.

Module Qzdef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Definition mark_safe_slots:list N:=[0;64;104;184].
Definition mark_slot_helpers:=List.map strlit ["charge_gas";"pc_add";"op_stop";"op_jumpdest"].
Example mark_slot_programs:
forallb(slot_routine(member_name mark_slot_helpers)mark_safe_slots)mark_slot_helpers=true /\
forallb(preserves_key(strlit "ev")5)mark_slot_helpers=true.
Proof. vm_compute;auto. Qed.
Definition slot_dispatch_check op:=
match dispatch_route op dispatcher with
|Some(_,Some p)=>frame_writes(member_name mark_slot_helpers)mark_safe_slots p && checked_writes p
|_=>false end.


Local Opaque dispatcher evaluate guest_table.



Import Qz9e1 Qz1c2.
End Qzdef.

Module Qzdf0.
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
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz180.
Lemma message_stores_within_record {F}(s t:state 64 F) m parent gas bank ret:
has_word s (strlit "m") m -> has_word s (strlit "pm") parent -> message_arguments s gas bank ->
evaluate(message_program,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall off,off<176 ->addr<>(m+n2w off)%w) ->memory t addr=memory s addr.
Proof.
intros M P (Sc & G & B & (a & b & c & d & Quad) & tr & st & dis & Tr & St & Dis).
rewrite checked_message_program;intro E.
destruct (written_fields_return first_fields _ _ _ _ _ M Sc first_types E) as (v & Lv & Fv & T).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Lv;exact M).
assert (Gv:has_word v (strlit "gas") gas) by (unfold has_word;rewrite Lv;exact G).
destruct (return_after_store _ _ _ _ _ _ T) as (w & Put & T1).
destruct (local_store_frame _ _ _ _ _ 40 Mv Gv Put) as (Lw & Gas & Fw).
assert (Mw:has_word w (strlit "m") m) by (unfold has_word;rewrite Lw;exact Mv).
assert (Bw:has_word w (strlit "reservoir") bank) by (unfold has_word;rewrite Lw,Lv;exact B).
destruct (return_after_store _ _ _ _ _ _ T1) as (x & Put1 & T2).
destruct (local_store_frame _ _ _ _ _ 48 Mw Bw Put1) as (Lx & Bank & Fx).
assert (Mx:has_word x (strlit "m") m) by (unfold has_word;rewrite Lx;exact Mw).
assert (Qx:FLOOKUP (locals x)(strlit "value")=Some(quad a b c d)) by (rewrite Lx,Lw,Lv;exact Quad).
destruct (return_after_store _ _ _ _ _ _ T2) as (y & Put2 & T3).
pose proof (message_quad_frame x y m a b c d Mx Qx Put2) as Fy.
destruct (store_keeps_bindings _ _ _ _ Put2) as (Ly & _).
assert (My:has_word y (strlit "m") m) by (unfold has_word;rewrite Ly;exact Mx).
assert (LS:locals y=locals s) by congruence.
assert (Sy:scalar_inputs y) by (unfold scalar_inputs,has_word;rewrite LS;exact Sc).
destruct (written_fields_return payload_fields _ _ _ _ _ My Sy payload_types T3) as (z & Lz & Fz & T4).
assert (L:locals z=locals s) by congruence.
destruct (depth_program_return z t m parent tr st dis ret) as (actual & Read & -> & Depth & Ft);
try solve [unfold has_word;rewrite L;assumption];try exact T4.
intros addr Safe;rewrite Ft,Fz,Fy,Fx,Fw,Fv;try reflexivity;try(apply Safe;lia).
all:intros off In;apply Safe;cbn [first_fields payload_fields List.map fst List.In] in In;intuition lia.
Qed.
Theorem constructed_child_message_footprint {F}(s t:state 64 F) fp sp gas bank ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,w2n fp<=w2n m /\w2n m+176<=w2n sp /\
forall a,outside_allocation m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
change(eval s(gas_load(strlit "ev")112)=Some pv) in Read.
destruct(read_one_scalar _ _ _ Read) as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).
exists m;split;[exact Low|split;[exact Room|intros addr Out]].
assert(Apart:forall off,off<176 ->addr<>(m+n2w off)%w).
{ intros off Hi Eq;unfold outside_allocation in Out;subst addr;rewrite frame_slot_offset in Out by(pose proof(w2n_lt sp);lia);lia. }
change(memory z addr=memory s addr);rewrite(message_stores_within_record entry z m parent gas bank ret M P
(constructor_arguments s u parent m gas bank Args) Fields addr Apart).
exact(Clean addr Out).
Qed.
Import Qz2b0 Qz2e4.
End Qzdf0.

Module Qzdf1.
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
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz180.
Import Qz106 Qzdf0 Qz2e4 Qz2b0.
Definition child_formals:list(varname*shape):=[(strlit "caller",One);(strlit "target",One);(strlit "current_target",One);(strlit "gas",One);(strlit "reservoir",One);(strlit "value",Comb[One;One;One;One]);(strlit "data",One);(strlit "data_n",One);(strlit "code_address",One);(strlit "code",One);(strlit "code_n",One);(strlit "transfer",One);(strlit "is_static",One);(strlit "disable_pre",One)].
Example child_message_lookup:FLOOKUP guest_table(strlit "child_message")=Some(child_formals,(function_body guestFn_child_message,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma child_entry_arguments {F}(s:state 64 F) vs p ls rt:
lookup_code guest_table(strlit "child_message") vs=Some(p,(ls,rt)) ->
p=function_body guestFn_child_message /\exists gas bank,message_arguments (set_locals ls s) gas bank.
Proof.
unfold lookup_code;rewrite child_message_lookup;destruct(_ && _)%bool eqn:T;[|discriminate].
apply Bool.andb_true_iff in T as(_ & Types);apply bool_decide_spec in Types;unfold child_formals in Types.
inversion Types as[|? scaller ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? starget ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? scurrent ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? sgas ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? sbank ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? svalue ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? sdata ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? slen ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? saddress ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? scode ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? scodelen ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? stransfer ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? sstatic ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? sdisable ? ? ty13 tail13];subst;clear tail12.
inversion tail13;subst.
intros [= <- <- <-];split;[reflexivity|].
destruct scaller as[[w0]| |];try discriminate ty0.
destruct starget as[[w1]| |];try discriminate ty1.
destruct scurrent as[[w2]| |];try discriminate ty2.
destruct sgas as[[w3]| |];try discriminate ty3.
destruct sbank as[[w4]| |];try discriminate ty4.
destruct(shape_is_quad svalue (eq_sym ty5)) as(a & b & c & d & ->).
destruct sdata as[[w6]| |];try discriminate ty6.
destruct slen as[[w7]| |];try discriminate ty7.
destruct saddress as[[w8]| |];try discriminate ty8.
destruct scode as[[w9]| |];try discriminate ty9.
destruct scodelen as[[w10]| |];try discriminate ty10.
destruct stransfer as[[w11]| |];try discriminate ty11.
destruct sstatic as[[w12]| |];try discriminate ty12.
destruct sdisable as[[w13]| |];try discriminate ty13.
exists w3,w4;split.
- intros k In;cbn [scalar_args List.map List.In] in In;repeat destruct In as[<-|In];try contradiction;eexists;reflexivity.
- split;[reflexivity|split;[reflexivity|split;[exists a,b,c,d|exists w11,w12,w13;repeat split];reflexivity]].
Qed.
End Qzdf1.

Module Qzdf2.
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
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz93 Qz4b9.
Lemma allocated_message_globals {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(function_body guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & sh & value & u & v & A & L & Alloc & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 176) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S & F0 & Above & Room & -> & Mem & Globals).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in S;rewrite Sp in S;injection S as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set (m:=scratch_base (n2w 176) sp) in *;specialize (Room Ordered);change (w2n m+176<=w2n sp) in Room.
assert (Al:aligned 3 m=true) by (unfold m,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (M:has_word entry (strlit "m") m) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Body) as (vs & p & lc & rt & rv & z & Args & Look & Clear & End).
cbn [extra.OPT_MMAP eval] in Args;rewrite M in Args;injection Args as <-.
destruct (clear_branch_call entry z m _ _ _ _ (eq_trans Cu C) Look Al ltac:(pose proof (w2n_lt sp);lia) Clear) as (Restored & Clean).
pose proof (returned_expression _ _ _ _ End) as V;change (FLOOKUP (locals entry) (strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst v;exists m;split;[reflexivity|split;[exact Above|split;[exact Room|]]].
change(globals z=globals s |+ (strlit "scratch_ptr",ValWord m));rewrite Restored;exact Globals.
Qed.
Example child_field_effects:
globals_check(fun _=>false)message_program=true /\checked_return 48 (strlit "m") message_program=true.
Proof. vm_compute;auto. Qed.
Theorem child_message_globals {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert(Fn:FLOOKUP guest_table(strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st) in New end.
destruct(allocated_message_globals alloc u fp sp val C Sp Fp Ordered New) as(m & -> & Low & Room & G).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st) in Fields end.
assert(M:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 48 _ _ (proj2 child_field_effects) entry z _ m M Fields) as Ret.
assert(Code:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ New) C)).
pose proof(globals_check_sound (fun _=>false) ltac:(intros f H;discriminate H) message_program (proj1 child_field_effects) entry z _ Code Fields) as Stable.
exists m;split;[exact Ret|split;[exact Low|split;[exact Room|]]].
change(globals z=globals s |+ (strlit "scratch_ptr",ValWord m));rewrite Stable;exact G.
Qed.
End Qzdf2.

Module Qzdf3.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qz259.child_binding begin_generic.
Example child_binding_cut:prefix_target child_msg_mark [] (snd depth_parts)=Some child_msg_site.
Proof. reflexivity. Qed.
Definition mark_readers:=grant(strlit "scratch_mark")(grant(strlit "frame_mem_mark")no_reads).
Lemma mark_readers_sound {F}:@read_env F mark_readers.
Proof.
apply grant_sound;[apply grant_sound;[apply no_reads_sound|]|].
- apply(read_only_entry no_reads _ [] (function_body guestFn_frame_mem_mark) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity].
- apply(read_only_entry no_reads _ [] (function_body guestFn_scratch_mark) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity].
Qed.
Example child_prefix_is_read_only:read_only mark_readers (before_mark child_msg_mark(snd depth_parts))=true.
Proof. vm_compute;reflexivity. Qed.
End Qzdf3.

Module Qzdf4.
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
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz180.

Import Qzdf0 Qz191 Qz7e Qzd95 Qz19d Qz973 Qz843 Qz19f Qz2a5 Qz2f6 Qz50 ProtectedGlobal.
Definition handle_copy_tail:=match static_fields with Seq _ tail=>tail|_=>Skip end.
Definition handle_copy_mark(p:prog 64):=match p with Seq(Store a _) _=>
match fixed_offset(strlit "m")a with Some n=>n=?152|None=>false end|_=>false end.
Example handle_copy_path:prefix_target handle_copy_mark [strlit "m";strlit "disable_pre"] message_program=Some handle_copy_tail.
Proof. vm_compute;reflexivity. Qed.
Example child_ev_check:call_global_check (strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_child_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_parent_handle {F}(s t:state 64 F)m ev dst src:
has_word s(strlit "m")m ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(Store(message_slot dst)(gas_load(strlit "ev")src),s)=(None,t) ->
gas_cell t m dst=gas_cell s ev src /\(forall a,a<>(m+n2w dst)%w ->memory t a=memory s a).
Proof.
intros M Ev Run;destruct(stored_value _ _ _ _ Run)as(v & R).
destruct(table_field_loaded s _ _ _ R)as(h & tab & G & _ & C & ->);rewrite Ev in G;injection G as <-.
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ M) R Run)as(_ & Value & Other);rewrite C;auto.
Qed.
Lemma copied_parent_handles {F}(s t:state 64 F)m ev disable ret:
has_word s(strlit "m")m ->has_word s(strlit "disable_pre")disable ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall off,off=168 \/off=176 ->protected_field m (ev+n2w off)%w [152;160;168]) ->
evaluate(handle_copy_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\gas_cell t m 152=gas_cell t ev 168 /\gas_cell t m 160=gas_cell t ev 176.
Proof.
intros M D Ev Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & P & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Q & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(z & W & End).
destruct(store_keeps_bindings _ _ _ _ P)as(L & G);destruct(store_keeps_bindings _ _ _ _ Q)as(L' & G').
destruct(copy_parent_handle s u m ev 152 168 M Ev P)as(A & K1).
destruct(copy_parent_handle u v m ev 160 176 ltac:(unfold has_word;rewrite L;exact M) ltac:(rewrite G;exact Ev) Q)as(B & K2).
destruct(local_store_frame v z m _ disable 168 ltac:(unfold has_word;rewrite L',L;exact M) ltac:(unfold has_word;rewrite L',L;exact D) W)as(Lz & _ & K3).
pose proof(returned_expression _ _ _ _ End)as R;change(FLOOKUP(locals z)(strlit "m")=Some ret)in R;rewrite Lz,L',L,M in R;injection R as <-.
apply return_local_state in End;subst t;split;[reflexivity|].
change(gas_cell z m 152=gas_cell z ev 168 /\ gas_cell z m 160=gas_cell z ev 176).
unfold gas_cell in *;split.
- rewrite K3,K2 by frame_offsets;rewrite A;rewrite K3,K2,K1 by(apply Sep;cbn;auto).
reflexivity.
- rewrite K3 by frame_offsets;rewrite B;rewrite K3,K2 by(apply Sep;cbn;auto);reflexivity.
Qed.

Theorem child_message_inherits_access {F}(s t:state 64 F) ev fp sp gas bank ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\memaddrs s m /\ w2n fp<=w2n m /\w2n m+176<=w2n sp /\
gas_cell t m 152=gas_cell s ev 168 /\gas_cell t m 160=gas_cell s ev 176.
Proof.
intros C Ev Sp Fp Ordered ParentHi ParentRoom Args E;pose proof E as Whole.
pose proof(full_globals_sound (strlit "ev") _ (preserves_key_sound (strlit "ev") 8) _ child_ev_check s t _ C Whole)as EndEv.
destruct(constructed_child_message_footprint s t fp sp gas bank ret C Sp Fp Ordered Args Whole)as(other & _ & Bound & Outside).
assert(Parent:forall off,off<280 ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply Outside;right;rewrite frame_slot_offset by lia;lia. }
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
change(eval s(gas_load(strlit "ev")112)=Some pv) in Read.
destruct(read_one_scalar _ _ _ Read) as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).

change(evaluate(message_program,entry)=(Some(panSem.Return ret),z))in Fields.
destruct(checked_prefix_path _ _ _ _ handle_copy_path _ _ _ _ _ (reached_root message_program entry) Fields)
as(copy & lastCopy & Path & At & Slots & BodyCopy).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ BodyCopy)as(end_ & End & Data);rewrite Fields in End;injection End as <-.
assert(Mc:has_word copy(strlit "m")m)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact M).
destruct(constructor_arguments s u parent m gas bank Args)as(_ & _ & _ & _ & tr & st & dis & _ & _ & Dis).
assert(Dc:has_word copy(strlit "disable_pre")dis)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact Dis).
assert(CopyG:globals z=globals lastCopy)by exact(f_equal (@globals 64 _) Data).
assert(CopyM:memory z=memory lastCopy)by exact(f_equal (@memory 64 _) Data).
assert(Ce:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) C).
assert(Gc:FLOOKUP(globals copy)(strlit "ev")=Some(ValWord ev)).
{ rewrite <-Ev,<-EndEv;change(FLOOKUP(globals copy)(strlit "ev")=FLOOKUP(globals z)(strlit "ev"));rewrite CopyG.
symmetry;exact(full_key_kept (strlit "ev") handle_copy_tail eq_refl copy lastCopy _ (path_code _ _ Ce _ _ At) BodyCopy). }
destruct(copied_parent_handles copy lastCopy m ev dis ret Mc Dc Gc ltac:(
intros off O j J Eq;apply(f_equal w2n)in Eq;assert(j<=168)by(cbn in J;intuition lia);
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt sp);lia);lia) BodyCopy)as(Ret & First & Second).
assert(Dom:memaddrs s m).
{ destruct(return_after_store _ _ _ _ _ _ Fields)as(a & Put & _).
destruct(stored_value _ _ _ _ Put)as(x & X).
destruct(read_one_scalar _ _ _ X)as([n] & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval entry _ _ (n2w 0) M) X Put)as(Valid & _).
rewrite(proj1 WORD_ADD_0)in Valid;change(memaddrs u m)in Valid;rewrite(proj1(evaluate_invariants _ _ _ _ New))in Valid;exact Valid. }
exists m;split;[exact Ret|split;[exact Dom|split;[exact Low|split;[exact Room|]]]].
split.
- rewrite <-(Parent 168 ltac:(lia));change(gas_cell z m 152=gas_cell z ev 168);unfold gas_cell;rewrite CopyM;exact First.
- rewrite <-(Parent 176 ltac:(lia));change(gas_cell z m 160=gas_cell z ev 176);unfold gas_cell;rewrite CopyM;exact Second.
Qed.
End Qzdf4.

Module Qzdf5.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qz259.child_binding begin_generic.
Example child_binding_cut:prefix_target child_msg_mark [] (snd depth_parts)=Some child_msg_site.
Proof. reflexivity. Qed.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.



Import Qz4aa.
End Qzdf5.

Module Qzdf6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2a7 Qzd90 Qzd91 Qz153 Qz17 Qz191 Qz7e Qz50 Qzd95 Qze5 Qz7f Qz2f0 Qz1d Qz2ff Qz39b Qz843 Qz22 Qz19f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2a7 Qzd90 Qzd91 Qz153 Qz17 Qz191 Qz7e Qz50 Qzd95 Qze5 Qz7f Qz2f0 Qz1d Qz2ff Qz39b Qz843 Qz22 Qz19f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qzd96 Qz2b4 Qz2b0 Qza8 Qz63 Qz49 Qz4a Qz2a6 Qz29a Qz46 Qze5 Qze4 Qz5f Qz4d Qzd8 Qz4c Qz196 Qz64 Qz2b3 Qz3c.
Import Qz4c2 Qz2b2 Qz19d Qz4ac Qzd7 Qz630 Qzdb Qz72 Qz2f0 Qz150.
Local Transparent guest_table.
Import Qzd94 Qzd91 Qzd96 Qzd97.
Theorem heap_message_snapshots input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child /\copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start At Msg Pointers Arenas Older Room Run FitCode Tables.
pose proof Pointers as(_ & Fp & Sp);pose proof Arenas as(_ & _ & Floor & Order & Upper & _).
destruct(installed_frame_new_snapshots input ctxt s0 k s t msg ret D At Msg Run)
as(u & e & Site & R & _ & _ & Suffix & Publish).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=guest_table)by exact(path_code _ _ C _ _ At).
destruct(frame_new_record s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child & R' & (Low & Fit & _) & Gap);rewrite R in R';injection R' as <-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ s (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
assert(Old:w2n msg+176<=w2n fp)by lia.
pose proof(frame_new_preserves_heap s t msg fp sp _ _ _ ret (path_mapped _ _ _ _ Map At) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Arenas)))) Empty Msg Fp Sp Order (or_introl Old) Room
(load_cell_word s msg 120) FitCode (load_cell_word s msg 40)(load_cell_word s msg 48) Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate || reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n(msg+n2w i)%w<w2n e)by(intros i I;rewrite frame_slot_offset by lia;lia).
assert(Stable:forall i,i<=160 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite <-(Suffix _ (outside_child_record e (msg+n2w i)%w ltac:(lia) (or_introl (MsgAbove i I)))).
rewrite Preserved by(rewrite frame_slot_offset by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->outside_snapshot e(msg+n2w i)%w /\outside_snapshot e(load_table(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply outside_child_record;try lia.
- left;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite frame_slot_offset by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_ & Handles & Pair);split;[unfold copied_access_handles in *;destruct Handles as(A & B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
Theorem heap_opened_snapshots input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D Site ltac:(cbn;auto))as(parent & Ev).
assert(Prev:continuation_word s)by exact(installed_frame_words input ctxt s0 k _ _ _ (strlit "cur_cont") D Site ltac:(cbn;auto)).
destruct(frame_open_link s t parent kind msg ret Ev Prev Kind Msg Run)as(active & record & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
assert(Tick:=returning_binding_consumes_clock _ _ _ _ _ _ _ _ Body).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Look & New & Tail & ->).
assert(Arg:vs=[ValWord msg])by(cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity).
subst vs.
assert(NewSite:reached Qz1d.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists [ValWord msg];split;[exact Args|split;[exact Look|cbn [set_var set_locals clock]in *;lia]]. }
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(heap_message_snapshots input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e & -> & Handles & A & B).
destruct(frame_new_cells_and_order entry u _ Ms New)as(e' & [= <-] & Arena & Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:has_word v(strlit "child")e)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=returns_binding_sound _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as <-.
assert(Cv:code v=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:guest_arenas v)by exact(frame_new_keeps_arenas entry u _ Ms (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered)))) New Logic.I).
assert(Pv:continuation_word v)by exact(continuation_word_preserved _ entry u _ Prev New).
assert(P:has_word v(strlit "parent")parent /\has_word v(strlit "kind")kind /\has_word v(strlit "msg")msg)
by(unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P & K & M).
destruct(continuation_record_writes v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec & Cur & Gap & Keep).
destruct(frame_open_tail_record_floor v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' & Cur' & Floor);rewrite Cur in Cur';injection Cur' as <-.
destruct Handles as(Addr & Stor).
change(load_table(memory v)e 168=load_table(memory s)msg 152)in Addr.
change(load_table(memory v)e 176=load_table(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(record_frames_snapshot v z e rec _ 168 264 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_introl eq_refl)) Addr A Dom Keep)as(Addr' & A').
destruct(record_frames_snapshot v z e rec _ 176 272 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_intror eq_refl)) Stor B Dom Keep)as(Stor' & B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.
End Qzdf6.

Module Qzdf7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2a7 Qzd90 Qzd91 Qz153 Qz17 Qz191 Qz7e Qz50 Qzd95 Qze5 Qz7f Qz2f0 Qz1d Qz2ff Qz39b Qz843 Qz22 Qz19f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2a7 Qzd90 Qzd91 Qz153 Qz17 Qz191 Qz7e Qz50 Qzd95 Qze5 Qz7f Qz2f0 Qz1d Qz2ff Qz39b Qz843 Qz22 Qz19f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qzd96 Qz2b4 Qz2b0 Qza8 Qz63 Qz49 Qz4a Qz2a6 Qz29a Qz46 Qze5 Qze4 Qz5f Qz4d Qzd8 Qz4c Qz196 Qz64 Qz2b3 Qz3c.
Import Qz4c2 Qz2b2 Qz19d Qz4ac Qzd7 Qz630 Qzdb Qz72 Qz2f0 Qz150.
Local Transparent guest_table.
Import Qzd94 Qzd91 Qzd96 Qzd97.
Import Qz162 Qzdc8 Qzdf6 Qzdbf Qzdc7 Qzdb4 Qzdbc Qzd7e Qz5d1 Qz4b7 Qz4ab.
End Qzdf7.

Module Qzdf8.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Lemma reached_byte_order {F} root (s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intro R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) end.
Qed.
End Qzdf8.

Module Qzdf9.
Import Qzd62.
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
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz9f2 Qza4.
Lemma active_key_region bs pl rows n bo arr tx log builder:
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx (block_key_address bs) 64.
Proof. left;right;right;right;left;left;left;split;reflexivity. Qed.
Lemma active_storage_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
let buf:=block_key_address bs in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf) 52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros buf (hp & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Lo End Gl Dom Byte W.
exists hp,old,fresh;split;[unfold heap_ptr_at;rewrite Gl;exact Ptr|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L E];apply W;left;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L E];apply W;right;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|exact Bounds]].
apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len (active_key_region bs pl rows n bo arr tx log builder) Sg).
unfold segment_apart in Away;apply W;lia.
Qed.
End Qzdf9.

Module Qzdfa.
Import Qzd62.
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
Import Qzd82.
Import Qz994.
Lemma mark_active_block_read {F}(s t:state 64 F) bs pl rows n bo arr tx log builder addr ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(active_record_set en fin bs pl rows n bo arr tx log builder true row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (preblock_query_covered bs pl rows n log bo arr builder tx addr 20 Low High Fit) Body)as(Done & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qzdfa.

Module Qzdfb.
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
Import Qz98e Qz5c9 Qz98d Qz67a Qz161 Qz9fd Qz9f7 Qzd77 Qzded.
Lemma ready_instance_bounded {F}(s:state 64 F)hp r:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->instance_ready s hp r ->bounded_setter_table s(table_address r).
Proof.
intros H Hi R;destruct R as(Base & Width & Str & Shape).
pose proof(proj2(table_contents_segments _ _ _ _ _ _ Shape Base Str (table_address r)88 ltac:(left;auto)))as Fit.
destruct Shape as(Min & Ak & An & Ao & End & [(Lay & Head & Nil)|(pos & next & Ready & Range & Count)]).
- exists hp,hp,(table_bytes r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|left]]]]].
eexists _,_,_,_;split;[exact Lay|split;[exact Head|split;[exact Nil|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n False;contradiction.
- exists hp,hp,(table_bytes r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|right]]]]].
eexists _,_,_,_,pos,next;exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End))))))).
Qed.
Lemma bounded_setter_word {F}(s t:state 64 F)tab key value rv:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
bounded_setter_table s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M T K V (hp & limit & size & stride & H & Fit & Floor & Hi & W & Shape) E a High.
destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _)|(ks & ns & ord & half & pos & next & R & Range & Count & Min & _)].
- apply(empty_setter_outside s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay E);right;lia.
- exact(public_set_high_cell s t tab hp ks ns ord pos size stride (2*half) next _ key rv R (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) H ltac:(lia) Hi M T V K W E a High).
Qed.
Lemma owned_message_row_bound {F}(s:state 64 F)bs tx msg fence first owns o row tab:
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->bounded_setter_table s tab.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) In Slot.
assert(Sel:exists item,List.In item((old++fresh)++warm) /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in In;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;left;apply in_or_app;left;apply in_elt|exact B].
- destruct(row_binding_member _ _ _ _ _ Tx In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;left;apply in_or_app;right;apply in_elt|exact B].
- destruct(row_binding_member _ _ _ _ _ Warm In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;right;apply in_elt|exact B]. }
destruct Sel as(item & I & ((_ & Field) & _));rewrite Slot in Field;injection Field as ->.
exact(ready_instance_bounded s hp item H Limit (proj1(proj1 Group item I))).
Qed.
End Qzdfb.

Module Qzdfc.
Import Qz994.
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
Import Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzd6b Qzded Qzd66.
Import Qzdfa.
Import Qzd77.
Import Qzdfb.
Definition framed_table_word(owns:word 64->N->Prop)(a:word 64):=(exists b len,owns b len /\contained_word b len a) \/w2n heap_limit<=w2n a.
Lemma owned_mark_message_transaction_words {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) row key name:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(mark_read_call (record_offset row) name,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Query Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(owned_message_record_set en fin bs tx msg fence first owns transaction_fields row (table_address item)key(n2w 1) rv ltac:(apply Cover;left;left;left;auto) ltac:(apply Cover;left;right;auto) ltac:(apply Cover;right;auto) Ge Member Se Me T K V Fit Query Body)as(Done & Words).
pose proof(owned_message_row_bound en bs tx msg fence first owns transaction_fields row (table_address item) Ge Member Se)as Live.
pose proof(bounded_setter_word en fin (table_address item) key (n2w 1) rv Me T K V Live Body)as High.
split;[change(message_tables_owning(state_frame t) bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;destruct Obs as[(b & len & O & C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma owned_mark_message_transaction {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) row key name:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(mark_read_call (record_offset row) name,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Q R;destruct(owned_mark_message_transaction_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G Member Key Fit Q R)as(Keep & Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.


Lemma owned_mark_message_block_read_words {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) addr ret:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a) ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G Fit Query Addr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(owned_message_record_set en fin bs tx msg fence first owns block_fields row (table_address item)addr(n2w 1) rv ltac:(apply Cover;left;left;left;auto) ltac:(apply Cover;left;right;auto) ltac:(apply Cover;right;auto) Ge Member Se Me T K V Fit Query Body)as(Done & Words).
pose proof(owned_message_row_bound en bs tx msg fence first owns block_fields row (table_address item) Ge Member Se)as Live.
pose proof(bounded_setter_word en fin (table_address item) addr (n2w 1) rv Me T K V Live Body)as High.
split;[change(message_tables_owning(state_frame t) bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;destruct Obs as[(b & len & O & C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma owned_mark_message_block_read {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) addr ret:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a) ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Fit Q Key R;destruct(owned_mark_message_block_read_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover addr ret M G Fit Q Key R)as(Keep & Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
End Qzdfc.

Module Qzdfd.
Import Qz67b.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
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
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd6b.
Import Qzd77.
Lemma owned_message_region_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) hp stop buf size protected len:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->owns protected len ->w2n protected<=w2n buf ->w2n buf+size<=w2n protected+len ->
segment_apart buf size bs 80 ->segment_apart buf size tx 72 ->segment_apart buf size msg 176 ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+size<=w2n a) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Owned Begin End Ab At Am Keep.
assert(BsLo:88<=w2n bs)by(exact(proj1(Bounds bs 80 (Cover _ _ (or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
unfold segment_apart in Ab,At,Am.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b l O;specialize(Bounds b l O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len0 a I Seg [Low E].
destruct(proj1 Gr r I)as(Ready & Apart);pose proof(instance_span s hp r b len0 Ready Seg)as(Slo & Shi).
specialize(Apart protected len b len0 Owned Seg);unfold segment_apart in Apart.
destruct Ready as(Rlo & _);unfold sourceBase in Rlo;apply Keep;lia.
Qed.
End Qzdfd.

Module Qzdfe.
Import Qza4 Qzd66.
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
Import Qzd82.
Import Qzdf9 Qz9ec.
Import alignment.
Import Qzd6b Qzdfc Qzdfd Qzde8.
Definition storage_key_order(bs tx:word 64):=w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n tx.
Import Qzd77.
Lemma owned_message_storage_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
let buf:=block_key_address bs in message_tables_owning s bs tx msg fence first owns ->storage_key_order bs tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros buf G (Lo & High) Gl Dom Byte W;pose proof G as(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & _).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
change(w2n bs+80<=w2n buf)in Lo;change(w2n buf+64<=w2n tx)in High.
refine(owned_message_region_frame s t bs pl rows n bo arr tx log builder msg fence first owns Cover hp hp buf 52 buf 64 G H Ht Al (conj (N.le_refl _) Hi) (f_equal (fun g=>FLOOKUP g(strlit "bs")) Gl) (f_equal (fun g=>FLOOKUP g(strlit "ts")) Gl) Dom Byte _ (N.le_refl _) _ _ _ _ _).
- apply Cover;left;apply active_key_region.
- lia.
- right;exact Lo.
- left;lia.
- left;lia.
- intros a _ _;exact(W a).
Qed.


Lemma owned_message_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
message_tables_owning s bs tx msg fence first owns ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(owned_message_tables_frame s t bs tx msg fence first owns hp hp);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.


Lemma owned_mark_message_code_key_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
mapped s ->message_tables_owning s bs tx msg fence first owns ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G addr Fit Key Run;set(row:=Build_record_table 40 52 56 8).
refine(owned_mark_message_transaction_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover row addr "k" M G ltac:(unfold row,tx_rows;cbn[List.In];tauto) Key ltac:(change(w2n addr+52<=dimword 64);lia) _ Run).
intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
End Qzdfe.

Module Qzdff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qz464 Qz51 Qz52 Qz466 Qz461 Qz460 Qz45f Qz45b Qzdf8 Qzdfe Qz31f Qz2ff Qz19d.
Definition writes_or_reads allow f:=arithmetic_reader 5 f || allow f.
Definition checked_effects allow:=invariant_check (arithmetic_read_only(arithmetic_reader 5))(writes_or_reads allow).
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma checked_effects_sound p:checked_effects allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(invariant_check_sound root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(Same x t);[exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Pass x t r (path_code _ _ (proj1 mapped_start) _ _ At) E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look (set_locals ls(dec_clock x)) t r (proj1 Mx) E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qzdff.
