From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0023 ProofBatch0012 ProofBatch0042 ProofBatch0006 ProofBatch0013 ProofBatch0014 ProofBatch0016 ProofBatch0058 ProofBatch0009 ProofBatch0045 ProofBatch0043 ProofBatch0025 ProofBatch0018 ProofBatch0049 ProofBatch0037 ProofBatch0036 ProofBatch0024 ProofBatch0015 ProofBatch0038 ProofBatch0033 ProofBatch0022 ProofBatch0001 ProofBatch0026 ProofBatch0046 ProofBatch0057 ProofBatch0007 ProofBatch0011 ProofBatch0031 ProofBatch0027 ProofBatch0056 ProofBatch0035 ProofBatch0054 ProofBatch0034 ProofBatch0055 ProofBatch0041 ProofBatch0008 ProofBatch0028 ProofBatch0010 ProofBatch0029 ProofBatch0003 ProofBatch0032 ProofBatch0039 ProofBatch0021 ProofBatch0053 ProofBatch0048 ProofBatch0019 ProofBatch0052 ProofBatch0050 ProofBatch0020 ProofBatch0040 ProofBatch0017 ProofBatch0047 ProofBatch0044 ProofBatch0051.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From InitE.Baseline Require Submission.

Module Qz1000.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7da Qz7d3.
Definition list_init_tail:=DecCall(strlit "p")One(strlit "alloc")[fresh_list_size] fresh_list_fields.
Lemma checked_list_init_all {F}:@record_prefix_all (strlit "l") 24 F list_init_tail.
Proof.
unfold list_init_tail,fresh_list_fields,function_body;cbn [guestFn_lst_new body].
apply record_all_allocate;[discriminate|].
repeat first [apply record_all_return|
lazymatch goal with |- record_prefix_all _ _ (Seq (Store (Op asm.Add [_;Const (n2w ?off)]) ?e) ?q) =>
apply(record_all_store (strlit "l") 24 e off q);[vm_compute;reflexivity|] end].
Qed.
Theorem fresh_list_keeps_cell {F} (s t : state 64 F) hp r a :
mapped s -> heap_ptr_at s hp -> w2n hp <= w2n heap_limit ->
w2n a + 8 <= w2n hp ->
evaluate (function_body guestFn_lst_new,s) = (r,t) ->
memory t a = memory s a.
Proof.
intros Map Heap Limit Below Run.
change (evaluate (DecCall (strlit "l") One (strlit "alloc")
[Const (n2w 24)] list_init_tail,s) = (r,t)) in Run.
destruct (heap_alloc_binding_cases _ _ _ _ s t r (proj1 Map) Run)
as [Keep|(size & ls & val & mid & last & Args & Param & Alloc & Tail & Memory & Keep)].
- exact (Keep a).
- change (Some [ValWord (n2w 24 : word 64)] = Some [ValWord size]) in Args.
injection Args as <-.
destruct (heap_alloc_return (set_locals ls (dec_clock s)) mid (n2w 24) val
(proj1 Map) Param Alloc) as (base & Base & Size & _ & -> & _ & _).
change (heap_ptr_at s base) in Base. unfold heap_ptr_at in Heap, Base.
rewrite Heap in Base. injection Base as <-.
specialize (Size Limit).
change (w2n (n2w 24 : word 64)) with 24 in Size.
assert (Fit : w2n hp + 24 <= dimword 64) by
(pose proof (w2n_lt (heap_next hp (n2w 24))); lia).
rewrite Memory.
set (entry := set_var (strlit "l") (ValWord hp) (set_locals (locals s) mid)) in *.
rewrite (checked_list_init_all entry last hp r
(mapped_preserved _ (set_locals ls (dec_clock s)) _ _ Alloc Map)
(bind_same _ _ _) Fit Tail a Below).
exact (Keep a).
Qed.
End Qz1000.

Module Qz1001.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Example receipt_heap_track:output_tail_floor_check receipt_prefix=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1001.

Module Qz1002.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qzb0 Qz8a Qz2e9 Qz9b Qz3c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7d3 Qz1000 Qz978 Qz2cc Qz2c6 Qzb4 Qz9d Qz12c Qz1a0.
Theorem heap_list_vector_storage {F}(s t:state 64 F) hp rv:
code s=guest_table -> heap_ptr_at s hp -> w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
let data:=heap_next hp(n2w 24) in
exists esz cap,has_word s(strlit "esz")esz /\ has_word s(strlit "cap")cap /\
heap_ptr_at t(heap_next data(esz*cap)%w) /\ w2n data+w2n(esz*cap)%w<=w2n(heap_next data(esz*cap)%w)<=w2n heap_limit /\ rv=ValWord hp /\ w2n hp+24<=w2n data<=w2n heap_limit /\
gas_cell t hp 0=panSem.Word data /\gas_cell t hp 8=panSem.Word(n2w 0) /\gas_cell t hp 16=panSem.Word cap.
Proof.
intros C Heap Limit Run;cbn zeta.
rewrite fresh_list_syntax in Run.
destruct(allocated_returning_binding _ _ _ _ _ _ _ C Run)
as(header & bytes & mid & last & Base & Room & High & Mem & Code & G & Arg & Tail & ->).
unfold heap_ptr_at in Heap;rewrite Heap in Base;injection Base as <-.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as <-.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(one:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)mid))in *.
destruct(allocated_returning_binding _ _ _ _ one last rv Code Tail)
as(data & size & filled & done_ & Pointer & Space & Top & _ & _ & G2 & Sizes & Stores & ->).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord data))in Pointer.
rewrite G,FLOOKUP_UPDATE in Pointer;injection Pointer as <-.
set(data:=heap_next hp(n2w 24))in *.
set(two:=set_var(strlit "p")(ValWord data)(set_locals(locals one)filled))in *.
assert(Capacity:exists esz cap,has_word s(strlit "esz")esz /\has_word s(strlit "cap")cap /\size=(esz*cap)%w).
{ cbn [fresh_list_size extra.OPT_MMAP eval] in Sizes.
unfold one in Sizes;cbn [set_var set_locals locals] in Sizes;rewrite !FLOOKUP_UPDATE in Sizes.
destruct(FLOOKUP(locals s)(strlit "esz"))as[[[w]| |]|]eqn:E;
destruct(FLOOKUP(locals s)(strlit "cap"))as[[[v]| |]|]eqn:K;
try discriminate Sizes;exists w,v;split;[exact E|split;[exact K|injection Sizes as <-;reflexivity]]. }
destruct Capacity as(esz & cap & Esz & Cap & ->).
assert(V:has_word two(strlit "l")hp /\has_word two(strlit "p")data /\has_word two(strlit "cap")cap).
{ unfold two,one,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(L & P & K).
change(evaluate(log_stores,two)=(Some(panSem.Return rv),done_))in Stores.
destruct(store_trace_sound two two done_ _ _ _ _ rv eq_refl (log_header_trace two hp data cap L P K) Stores)
as(-> & Globals & W).
exists esz,cap;split;[exact Esz|split;[exact Cap|split]].
- change(FLOOKUP(globals done_)(strlit "heap_ptr")=Some(ValWord(heap_next data(esz*cap)%w))).
rewrite Globals;change(FLOOKUP(globals filled)(strlit "heap_ptr")=Some(ValWord(heap_next data(esz*cap)%w))).
rewrite G2,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Space High)Top)|split;[reflexivity|split;[auto|]]].
change(gas_cell done_ hp 0=panSem.Word data /\gas_cell done_ hp 8=panSem.Word(n2w 0) /\gas_cell done_ hp 16=panSem.Word cap).
unfold gas_cell;repeat split;rewrite W,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor|
reflexivity|vm_compute;reflexivity|repeat constructor|reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.

Theorem heap_list_vector_header {F}(s t:state 64 F) hp rv:
code s=guest_table -> heap_ptr_at s hp -> w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
let data:=heap_next hp(n2w 24) in
exists cap,has_word s(strlit "cap")cap /\ rv=ValWord hp /\ w2n hp+24<=w2n data<=w2n heap_limit /\
gas_cell t hp 0=panSem.Word data /\gas_cell t hp 8=panSem.Word(n2w 0) /\gas_cell t hp 16=panSem.Word cap.
Proof.
intros C Hp Limit Run.
destruct(heap_list_vector_storage s t hp rv C Hp Limit Run)as(esz & cap & _ & Cap & _ & _ & R & Size & Fields).
exists cap;exact(conj Cap(conj R(conj Size Fields))).
Qed.
End Qz1002.

Module Qz1003.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Definition stable_length_write : prog 64 :=
Store (increment (strlit "stable_logs") (n2w 8)) (Var Local (strlit "nl")).
Definition stable_write_mark (p:prog 64) :=
match p with Store (Op Add [Var Local k;Const off]) (Var Local n) =>
bool_decide (k=strlit "stable_logs") && bool_decide (n=strlit "nl") && bool_decide (off=n2w 8)
| _ => false end.
Definition stable_write_seq (p:prog 64) :=
match p with Seq a b => stable_write_mark a && negb(stable_write_mark b) | _ => false end.
Definition stable_alloc_site (p:prog 64) :=
match p with DecCall k _ f _ q => bool_decide (k=strlit "stable_logs") &&
bool_decide (f=strlit "lst_new") && stable_write_seq q | _ => false end.
Definition receipt_origins mark parent :=
origins_checked mark parent no_origin /\
excludes_site (disallowed_parent mark parent) (fun _=>true) receipt_prefix=true /\
mark receipt_prefix=false.
Example stable_store_origins :
receipt_origins stable_write_mark stable_write_seq /\ receipt_origins stable_write_seq stable_alloc_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma receipt_parent {F} mark parent (s u:state 64 F) q :
receipt_origins mark parent -> code s=guest_table ->
reached receipt_prefix s q u -> mark q=true ->
exists p v,reached receipt_prefix s p v /\ child_run p v q u /\ parent p=true.
Proof.
intros ((D & P) & Root & Off) C At Mark.
destruct(reached_incoming mark parent no_origin D P receipt_prefix s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.

Import Qz1002.
Lemma stable_binding_layout {F} (s u:state 64 F) (out:word 64) :
mapped s -> pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s stable_length_write u ->
exists hp data,has_word u(strlit "stable_logs")hp /\ w2n out+96<=w2n hp /\ w2n hp+24<=w2n data<=w2n heap_limit /\ gas_cell u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct stable_store_origins as(First & Second).
destruct(receipt_parent _ _ _ _ _ First (proj1 M) At eq_refl)as(q & v & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [stable_write_seq] in Q;apply andb_true_iff in Q as(L & R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(receipt_parent _ _ _ _ _ Second (proj1 M) Seen ltac:(cbn [stable_write_seq];rewrite R;reflexivity))
as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [stable_alloc_site] in B.
apply andb_true_iff in B as(Names & _);apply andb_true_iff in Names as(K & N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ Prev)as C.
inversion Link;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup) as Bad;discriminate Bad end.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _ =>
pose proof H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup) as BodyEq; subst;
assert(Inside:reached receipt_prefix s (function_body guestFn_lst_new)(set_locals ls(dec_clock x)))by
(eapply reached_child;[exact Prev|eapply bound_run;exact H]) end.
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Inside eq_refl)
as(hp & Heap & Old & Limit).
destruct(heap_list_vector_header (set_locals ls(dec_clock x)) u hp val C Heap Limit ltac:(assumption))
as(cap & _ & -> & Room & Ptr & _).
exists hp,(heap_next hp(n2w 24));split;[apply bind_same|auto].
Qed.

Lemma stable_binding_pointer {F} (s u:state 64 F) (out:word 64) :
mapped s -> pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s stable_length_write u ->
exists hp,has_word u(strlit "stable_logs")hp /\ w2n out+96<=w2n hp /\ w2n hp<=w2n heap_limit.
Proof.
intros M Floor At;destruct(stable_binding_layout s u out M Floor At)as(hp & data & Ptr & Old & Room & _).
exists hp;split;[exact Ptr|lia].
Qed.
End Qz1003.

Module Qz1004.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz1c6.
Definition stable_read_mark(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition stable_length_before_read(p:prog 64):=match p with
|Seq a b=>stable_write_mark a && stable_read_mark b|_=>false end.
Example stable_data_origins:receipt_origins stable_read_mark stable_length_before_read.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma stable_store_syntax p:stable_write_mark p=true -> p=stable_length_write.
Proof.
destruct p;try discriminate;unfold stable_write_mark;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as((K & N) & O).
apply bool_decide_spec in K,N,O;subst;reflexivity.
Qed.

Definition stable_ptr_read:=panLang.Load One(increment(strlit "stable_logs")(n2w 0)).
Theorem stable_buffer_read {F}(s u:state 64 F)(out:word 64) q v:
mapped s -> pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s (Dec(strlit "stable_lp")One stable_ptr_read q)u ->
eval u stable_ptr_read=Some v ->
exists data,v=ValWord data /\w2n out+96<=w2n data<=w2n heap_limit.
Proof.
intros M Floor At V.
destruct(receipt_parent _ _ _ _ _ stable_data_origins (proj1 M) At eq_refl)as(p & x & Seen & Edge & Q).
destruct p;try discriminate Q;cbn [stable_length_before_read] in Q;apply andb_true_iff in Q as(A & B).
apply stable_store_syntax in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached receipt_prefix s stable_length_write x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(stable_binding_layout s x out M Floor Site)as(hp & data & H & Old & Room & Ptr).
assert(Pos:has_word u(strlit "stable_logs")hp).
{ unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Write));exact H. }
pose proof(increment_eval _ _ _ (n2w 8) H)as Addr.
assert(Cell:gas_cell u hp 0=panSem.Word data).
{ unfold gas_cell in *;rewrite(store_above x u _ (Var Local(strlit "nl")) _ (w2n hp+8)
(path_mapped _ _ _ _ M Site) Addr ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia) Write).
- exact Ptr.
- rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(list_field_value u _ _ _ _ _ Pos Cell V)|lia].
Qed.
End Qz1004.

Module Qz1005.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz1c6.
Import Qz1004 Qzc4 Qz2c0 Qz22 Qzb1 Qz343 Qzcb Qz1c.
Definition log_index_address name:exp 64:=Op asm.Add[Var Local name;Panop Mul[Var Local(strlit "i");Const(n2w 8)]].
Definition stable_element_store := Store(log_index_address(strlit "stable_lp"))(panLang.Load One(log_index_address(strlit "lp"))).
Definition log_index_step :prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition stable_copy_body := Seq stable_element_store log_index_step.
Definition stable_copy_loop := While (Cmp Less (Var Local(strlit "i"))(Var Local(strlit "nl"))) stable_copy_body.
Definition stable_cursor {F}(s:state 64 F) data :=exists i,has_word s(strlit "stable_lp")data /\
has_word s(strlit "i")(n2w i) /\ w2n data+i*8<dimword 64.

Lemma log_index_value {F} (s:state 64 F) name data i:
has_word s name data ->has_word s(strlit "i")(n2w i) ->
eval s(log_index_address name)=Some(ValWord(data+n2w(i*8))%w).
Proof.
intros D I;unfold log_index_address;cbn [eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 8)+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.

Lemma stable_cursor_store {F}(s t:state 64 F)data:
stable_cursor s data ->evaluate(stable_element_store,s)=(None,t) ->stable_cursor t data.
Proof.
intros(i & D & I & Fit) W;exists i;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ W));auto.
Qed.

Lemma stable_copy_progress {F}(s t:state 64 F)data:
mapped s ->stable_cursor s data ->evaluate(stable_copy_body,s)=(None,t) ->stable_cursor t data.
Proof.
intros M (i & D & I & Fit) Run.
destruct(seq_done _ _ _ _ Run)as(u & Put & Step).
destruct(stored_value _ _ _ _ Put)as(v & V);destruct(scalar_load_word _ _ _ V)as[w ->].
destruct(stored_word _ _ _ _ _ _ (log_index_value s _ data i D I) V Put)as(Domain & _).
rewrite(proj2 M)in Domain;apply ordinary_cell in Domain as(_ & Limit);rewrite frame_slot_offset in Limit by lia.
destruct(assignment_state _ _ _ _ Step)as(v & A & ->).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Iu:has_word u(strlit "i")(n2w i))by(unfold has_word;rewrite Loc;exact I).
rewrite(increment_eval _ _ _ _ Iu)in A;injection A as <-.
exists(i+1);split;[apply bind_other;[discriminate|unfold has_word;rewrite Loc;exact D]|].
rewrite <-word_add_n2w;split;[apply bind_same|].
change(heapEnd)with 33806089704 in Limit;change(dimword 64)with 18446744073709551616;lia.
Qed.

Definition stable_copy_node(p:prog 64):=p=stable_copy_loop \/p=stable_copy_body \/p=stable_element_store \/p=log_index_step.
Theorem reachable_stable_cursor {F}(s u:state 64 F)data p:
mapped s ->stable_cursor s data ->reached stable_copy_loop s p u ->stable_cursor u data.
Proof.
intros M Init At.
assert(All:stable_copy_node p /\ stable_cursor u data).
{ induction At as[|q v p u Prev IH Edge];[split;[left;reflexivity|exact Init]|].
destruct IH as([->|[->|[->| ->]]] & Cursor).
- unfold stable_copy_loop in Edge;inversion Edge;subst.
+ split;[right;left;reflexivity|exact Cursor].
+ split;[left;reflexivity|].
match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
* eapply(stable_copy_progress (dec_clock v));[exact(path_mapped _ _ _ _ M Prev)|exact Cursor|eassumption].
* exfalso;match goal with H:evaluate(stable_copy_body,_)=(Some panSem.Continue,_) |- _ =>
exact(ordinary_or_raise_sound stable_copy_body eq_refl _ _ _ H) end.
- unfold stable_copy_body in Edge;inversion Edge;subst.
+ split;[right;right;left;reflexivity|exact Cursor].
+ split;[right;right;right;reflexivity|eapply stable_cursor_store;eassumption].
- inversion Edge.
- inversion Edge. }
exact(proj2 All).
Qed.
End Qz1005.

Module Qz1006.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz9e8 Qz348 Qz1e2.
Import Qzff3 Qzc4 Qzd6 Qz257 Qz34b Qz7ce.
Import Qz1d4.
Definition receipt_counters := [(0,strlit "tx_regular_gas");(8,strlit "tx_state_gas_nat");
(48,strlit "tx_blob_gas_used");(16,strlit "tx_gas_used")].
Definition receipt_block_store(p:prog 64):=match p with
|Store(Op asm.Add [Var Global k;Const _])_=>bool_decide(k=strlit "bo") | _=>false end.
Example receipt_counter_sites_checked :
filter receipt_block_store (invariant_sites receipt_leaf receipt_prefix) =
map (fun entry=>accumulate(fst entry)(snd entry))receipt_counters.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_message_after_block_record {F}(start en ret:state 64 F) lower out :
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start message_wrapper en ->lower<=clock ret ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
exists bo,FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n out /\w2n out+96<=dimword 64.
Proof.
intros M B Prior Saved Visit Time Run.
pose proof(message_wrapper_consumes_clock _ _ _ Run)as Earlier.
destruct(block_record_before_message start en (lower+1) M B Prior Saved Visit ltac:(lia))as(bo & hp & Name & Heap & Old & Lim).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
destruct(message_buffer_allocated en ret _ C Run)as(buf & Ret & Ptr & Bound).
unfold ValWord in Ret;injection Ret as <-;rewrite Heap in Ptr;injection Ptr as <-.
exists bo;split.
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (message_wrapper,en) C eq_refl _ _ Run);exact Name.
- split;[exact Old|specialize(Bound Lim);change(w2n hp+96<=2952790016)in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.




Import Qz1005.
Definition noncounter_receipt_sites {F}(s:state 64 F) frame :=
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) -> receipt_store p=true ->
p<>stable_length_write -> p<>stable_element_store -> receipt_block_store p=false ->
preserves_phrase receipt_prefix s (fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) -> receipt_mutator f=true -> f<>strlit "lst_new" ->
calls_here p f args -> preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p f args).
End Qz1006.

Module Qz1007.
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
Import Qza0 Qz1d0 Qzd Qzf Qz1dd Qz7f7 Qz7f8 Qzc0 Qzb Qz1e Qz2ef Qz96 Qz8e Qz30f Qzffa Qz34b Qz7ce Qz9b Qzb0 Qz8a Qzf08 Qz255 Qz954 Qz256 Qzffb Qz3c6 Qz1e3 Qz1e2 Qzd9 Qz348 Qzff3 Qz1006 Qz15 Qz7ca Qz33b Qz25e.
Open Scope N_scope.
Local Opaque guest_table evaluate message_wrapper.
(* The calls of process_message_call: memzero(out,96) and the four message helpers. *)
Definition wrapper_call(f:funname)(args:list(exp 64)):bool:=
(bool_decide(f=strlit "memzero") &&match args with [Var Local k;Const n]=>bool_decide(k=strlit "out") &&(w2n n=?96)|_=>false end) ||
existsb(fun g=>bool_decide(f=strlit g))["account_deployable";"process_create_message";"process_message";"frame_state_gas_used"].
Example wrapper_body_checked:out_checked wrapper_call allocated_result_body=true /\
checked_writes(function_body guestFn_memzero)=true /\
checked_frame_control writes_global(frame_call(fun _=>false)0)(function_body guestFn_frame_state_gas_used)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition driver_call(f:funname):=List.In f(map strlit["account_deployable";"process_create_message";"process_message"]).


(* Endpoint preservation across a returning process_message_call for any word below its fresh
   output buffer. Only the three message helpers remain, as frames on their actual reached call
   entries inside this wrapper run. *)


(* The receipt array word bo+32 across the matched returning wrapper. *)
End Qz1007.

Module Qz1008.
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
Import Qza0 Qz1d0 Qzd Qzf Qz1dd Qz7f7 Qz7f8 Qzc0 Qzb Qz1e Qz2ef Qz96 Qz8e Qz30f.
Open Scope N_scope.
Import Qzffa.
(* Reachability along the body's own control flow, without entering callees. *)
Inductive top_reached {F}(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|top_root:top_reached root start root start
|top_seq_left p q s:top_reached root start(Seq p q)s ->top_reached root start p s
|top_seq_right p q s u:top_reached root start(Seq p q)s ->evaluate(p,s)=(None,u) ->top_reached root start q u
|top_branch g p q s w:top_reached root start(If g p q)s ->eval s g=Some(ValWord w) ->
top_reached root start(if negb(bool_decide(w=n2w 0))then p else q)s
|top_dec x sh e p s val:top_reached root start(Dec x sh e p)s ->eval s e=Some val ->sh=shape_of val ->
top_reached root start p(set_var x val s)
|top_cont key sh f args q s body ls rt val u:top_reached root start(DecCall key sh f args q)s ->
Qz1d0.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
shape_of val=sh ->shape_of val=rt ->top_reached root start q(set_var key val(set_locals(locals s)u)).
Arguments top_root {F root start}.
Arguments top_seq_left {F root start}.
Arguments top_seq_right {F root start}.
Arguments top_branch {F root start}.
Arguments top_dec {F root start}.
Arguments top_cont {F root start}.
Lemma top_reached_reached {F}{root}{start:state 64 F}{p s}:top_reached root start p s ->reached root start p s.
Proof.
induction 1;[apply reached_root|..];(eapply reached_child;[exact IHtop_reached|]);
first[apply seq_left_run|apply seq_right_run;eassumption|apply branch_run;eassumption|apply dec_run;eassumption|eapply continuation_run;eassumption].
Qed.
Lemma top_trans {F} root(start:state 64 F)p s q u:top_reached root start p s ->top_reached p s q u ->top_reached root start q u.
Proof.
intros Head Tail;induction Tail;[exact Head|eapply top_seq_left;exact IHTail|eapply top_seq_right;[exact IHTail|eassumption]
|eapply top_branch;[exact IHTail|eassumption]|eapply top_dec;[exact IHTail|eassumption|eassumption]|eapply top_cont;[exact IHTail|eassumption..]].
Qed.
Section TopFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,top_reached root start p st ->calls_here p f args ->allow f args=true ->
has_word st(strlit "out")o ->Qz1d0.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as <- <- end;split;[cbn [memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].
Lemma top_checked_sound p:out_checked allow p=true ->forall s t r,top_reached root start p s ->evaluate(p,s)=(r,t) ->normal_control r ->
out_live a o w s ->memory t a=w /\(r=None ->has_word t out_name o).
Proof.
induction p;cbn [out_checked];intros Q st t r R E Good (Out & Live);try discriminate Q;pose proof E as E0;
pose proof(path_code _ _ (proj1 M) _ _ (top_reached_reached R))as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- triv.
- apply andb_true_iff in Q as[K B];apply name_apart in K.
destruct(eval st e)as[val|]eqn:V;[|triv];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|triv].
destruct(evaluate(p,_))as[o' u]eqn:Body;injection E as <- <-.
assert(In:out_live a o w (set_var m val st)).
{ split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Out]|exact Live]. }
destruct(IHp B _ _ _ (top_dec _ _ _ _ _ _ R V S) Body Good In)as(L & H).
split;[exact L|intros ->;specialize(H eq_refl);unfold has_word in *;cbn [set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct v;[|discriminate Q];apply name_apart in Q.
destruct(eval st e)as[val|];[|triv];destruct(is_valid_value _ _ _ _);[|triv];injection E as <- <-.
split;[exact Live|intros _;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- repeat match type of Q with context[match ?x with _=>_ end]=>destruct x;try discriminate Q end.
apply andb_true_iff in Q as[K Cb];apply bool_decide_spec in K;match type of K with ?k=_=>subst k end;apply N.leb_le in Cb.
destruct(eval st(Op asm.Add [Var Local out_name;Const w0]))as[[[dst]| |]|]eqn:A;try solve[triv].
destruct(eval st e0)as[val|];[|triv].
destruct(mem_stores _ _ _ _)as[mem|];injection E as <- <-;[|split;[exact Live|intros _;exact Out]].
pose proof A as A1;cbn [eval extra.OPT_MMAP] in A1;unfold has_word in Out;rewrite Out in A1;cbn in A1.
injection A1 as Dst;rewrite(proj1 WORD_ADD_0)in Dst.
assert(Low:w2n o<=w2n dst).
{ rewrite <-Dst,<-(n2w_w2n w0),frame_slot_offset by lia;lia. }
split;[|intros _;exact Out].
rewrite(store_above st _ _ e0 dst (w2n o) (path_mapped _ _ _ _ M (top_reached_reached R)) A Low E0 a ltac:(lia));exact Live.
- apply andb_true_iff in Q as [A B];destruct(evaluate(p1,st))as[o1 u]eqn:L.
destruct o1 as[x|].
+ injection E as <- <-;exact(IHp1 A _ _ _ (top_seq_left _ _ _ R) L Good (conj Out Live)).
+ destruct(IHp1 A _ _ _ (top_seq_left _ _ _ R) L Logic.I (conj Out Live))as[L1 H1].
exact(IHp2 B _ _ _ (top_seq_right _ _ _ _ R L) E Good (conj (H1 eq_refl) L1)).
- apply andb_true_iff in Q as [A B];destruct(eval st e)as[[[ww]| | ]|]eqn:G;try solve[triv].
pose proof(top_branch _ p1 p2 _ _ R G)as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good (conj Out Live))|exact(IHp2 B _ _ _ BR E Good (conj Out Live))].
- lazymatch type of R with top_reached _ _(Call ?x _ _)_=>destruct x as [[[[kind key]|] [handler|]]|] end;try destruct kind;try discriminate Q.
all:try(apply andb_true_iff in Q as[K Q];apply name_apart in K).
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|triv].
all:destruct(lookup_code _ _ _)as[[pc [ls sh]]|]eqn:L;[|triv].
all:destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:B.
all:destruct res as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof(Calls _ _ _ _ _ _ _ _ _ R (conj eq_refl eq_refl) Q Out Entry B Live)as D.
all:repeat match type of E with context[if ?b then _ else _]=>destruct b end;injection E as <- <-.
all:split;[exact D|intros Hn;try discriminate Hn;unfold has_word in *;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;try destruct(decide _);congruence].
- apply andb_true_iff in Q as [Q B];apply andb_true_iff in Q as [K Af];apply name_apart in K.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|triv].
destruct(lookup_code _ _ _)as[[pc [ls sh]]|]eqn:L;[|triv].
destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:Run.
destruct res as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof(Calls _ _ _ _ _ _ _ _ _ R (conj eq_refl eq_refl) Af Out Entry Run Live)as D.
destruct(_ && _)%bool eqn:Sh;[|triv];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[res z]eqn:Body;injection E as <- <-.
lazymatch type of Body with evaluate(_,?x)=_=>assert(In:out_live a o w x) end.
{ split;[unfold has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact D]. }
destruct(IHp B _ _ _ (top_cont _ _ _ _ _ _ _ _ _ _ _ R Entry Run S T) Body Good In)as(L1 & H1).
split;[exact L1|intros ->;specialize(H1 eq_refl);unfold has_word in *;cbn [set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct(eval st e);[destruct(_<=?_)|];triv.
Qed.
Theorem top_checked_frame p s t v:out_checked allow p=true ->top_reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->
has_word s out_name o ->memory s a=w ->memory t a=w.
Proof. intros Q R E Out Live;exact(proj1(top_checked_sound p Q s t _ R E Logic.I (conj Out Live))). Qed.
End TopFrame.
End Qz1008.

Module Qz1009.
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
Import Qza0 Qz1d0 Qzd Qzf Qz1dd Qz7f7 Qz7f8 Qzc0 Qzb Qz1e Qz2ef Qz96 Qz8e Qz30f Qzffa Qz34b Qz7ce Qz9b Qzb0 Qz8a Qzf08 Qz255 Qz954 Qz256 Qzffb Qz3c6 Qz1e3 Qz1e2 Qzd9 Qz348 Qzff3 Qz1006 Qz15 Qz7ca Qz33b Qz25e.
Open Scope N_scope.
Local Opaque guest_table evaluate message_wrapper.
Import Qz1007 Qz1008.
(* wrapper_word_endpoint with the helper frames required only at top-level call nodes. *)
Lemma top_wrapper_calls_keep {F}(en x:state 64 F)(a o:word 64):
w2n a+8<=w2n o ->w2n o+96<=dimword 64 ->code x=guest_table ->top_reached message_wrapper en allocated_result_body x ->
(forall p st f args pc ls sh v u,driver_call f ->top_reached message_wrapper en p st ->calls_here p f args ->
Qz1d0.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
forall p st f args pc ls sh v u,top_reached allocated_result_body x p st ->calls_here p f args ->wrapper_call f args=true ->
has_word st(strlit "out")o ->Qz1d0.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=memory x a ->memory u a=memory x a.
Proof.
intros Below Fit Cx Body Driver p st f args pc ls sh v u R Here Allow Out Entry Run Live.
pose proof(path_code _ _ Cx _ _ (top_reached_reached R))as Cs.
unfold wrapper_call in Allow;apply orb_true_iff in Allow as[Zero|Helper].
- apply andb_true_iff in Zero as[Z Shape];apply bool_decide_spec in Z;subst f.
repeat match type of Shape with context[match ?x with _=>_ end]=>destruct x;try discriminate Shape end.
apply andb_true_iff in Shape as[K N];apply bool_decide_spec in K;apply N.eqb_eq in N;match type of K with ?k=_=>subst k end.
destruct Entry as(vs & A & L & Tick).
cbn [extra.OPT_MMAP eval] in A;unfold has_word in Out;rewrite Out in A;cbn in A;injection A as <-.
unfold lookup_code in L;rewrite Cs,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of N with w2n ?c=_=>rewrite <-(n2w_w2n c),N in Run end.
lazymatch type of Run with evaluate(_,?st0)=_=>set(entry:=st0)in Run end.
assert(D:has_word entry(strlit "dst")o)by reflexivity.
assert(Nw:has_word entry(strlit "n")(n2w 96))by reflexivity.
destruct(memzero_separate_range entry o 96 a D Nw ltac:(change(128<18446744073709551616);lia) ltac:(lia) (or_introl Below))as[W B].
assert(Ce:code entry=guest_table)by exact Cs.
assert(Layout:clocked_writes_separate(function_body guestFn_memzero)entry a 0).
{ split;[intros e value s0 dst val Rch _;exact(W e value s0 dst val Rch)|intros e value s0 dst Rch _;exact(B e value s0 dst Rch)]. }
rewrite(clocked_run_cell _ _ _ _ Ce Layout (function_body guestFn_memzero,entry)(reached_root _ _) (proj1(proj2 wrapper_body_checked)) _ _ Run (N.le_0_l _)).
exact Live.
- apply existsb_exists in Helper as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
1-3:lazymatch type of Here with calls_here _ ?f _=>
rewrite(Driver p st f args pc ls sh v u ltac:(cbn [driver_call map List.In];tauto) (top_trans _ _ _ _ _ _ Body R) Here Entry Run);exact Live end.
pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
exact(checked_returning_heap_frame(function_body guestFn_frame_state_gas_used)(set_locals ls(dec_clock st))
(word_points_to a(memory x a))(fun _=>false)0 _ Cs ltac:(intros f0 vs0 p0 ls0 rt0 Bad;discriminate Bad)
(proj2(proj2 wrapper_body_checked)) _ _ v (reached_root _ _) Run Live).
Qed.
(* Endpoint preservation across a returning process_message_call for any word below its fresh
   output buffer. Only the three message helpers remain, as frames on their actual reached call
   entries inside this wrapper run. *)
Theorem top_wrapper_word_endpoint {F}(en ret:state 64 F)(out a:word 64):
mapped en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
w2n a+8<=w2n out ->w2n out+96<=dimword 64 ->
(forall p st f args pc ls sh v u,driver_call f ->top_reached message_wrapper en p st ->calls_here p f args ->
Qz1d0.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
memory ret a=memory en a.
Proof.
intros M Run Below Fit Driver.
pose proof(message_wrapper_consumes_clock _ _ _ Run)as Spent.
destruct(message_buffer_allocated en ret _ (proj1 M) Run)as(o & V & Hp & _);unfold ValWord in V;injection V as <-.
pose proof Run as Run0.
rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & value & mid & u & Args & Look & Call & Tail & Ret).
change(Some [ValWord(n2w 96:word 64)]=Some vs) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by (vm_compute;reflexivity).
pose proof Look as Look0.
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(heap_alloc_return entry mid (n2w 96) value (proj1 M) eq_refl Call) as (p & Heap & _ & _ & -> & Mem & _).
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;rewrite Hp in Heap;injection Heap as <-.
set(x:=set_var(strlit "out")(ValWord out)(set_locals(locals en)mid))in Tail.
assert(Body:top_reached message_wrapper en allocated_result_body x).
{ assert(Root:top_reached message_wrapper en(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]allocated_result_body)en).
{ pose proof(@top_root F message_wrapper en)as R0;rewrite(proj1 wrapper_allocation)in R0 at 2.
refine(top_seq_right _ _ _ _ R0 _);rewrite evaluate_eqn;reflexivity. }
eapply top_cont;[exact Root|exists [ValWord(n2w 96)];split;[reflexivity|split;[exact Look0|lia]]|exact Call|reflexivity|reflexivity]. }
assert(Outx:has_word x(strlit "out")out)by(unfold has_word,x;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M (top_reached_reached Body)).
pose proof(top_wrapper_calls_keep en x a out Below Fit (proj1 Mx) Body Driver)as Calls.
pose proof(top_checked_frame allocated_result_body x a out (memory x a) Mx Below Fit wrapper_call Calls allocated_result_body x u _
(proj1 wrapper_body_checked) top_root Tail Outx eq_refl)as Kept.
subst ret;unfold leave_local;cbn [memory set_locals];rewrite Kept;unfold x;cbn [memory set_var set_locals];rewrite Mem;reflexivity.
Qed.
End Qz1009.

Module Qz100a.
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
Import Qza0 Qz1d0 Qzd Qzf Qz1dd Qz7f7 Qz7f8 Qzc0 Qzb Qz1e Qz2ef Qz96 Qz8e Qz30f Qzffa Qz34b Qz7ce Qz9b Qzb0 Qz8a Qzf08 Qz255 Qz954 Qz256 Qzffb Qz3c6 Qz1e3 Qz1e2 Qzd9 Qz348 Qzff3 Qz1006 Qz15 Qz7ca Qz33b Qz25e.
Open Scope N_scope.
Local Opaque guest_table evaluate message_wrapper.
Import Qz1008 Qz1007 Qzffa Qzfe Qz355 Qz1a0.
Import alignment.
Local Opaque allocated_result_body.
(* The wrapper's own control flow up to the account_deployable call. *)


Definition zero_call:=match allocated_result_body with Seq z _=>z|_=>Skip end.
Definition frame_scope:=match allocated_result_body with Seq _ d=>d|_=>Skip end.
Definition branch_seq:=match frame_scope with Dec _ _ _ b=>b|_=>Skip end.
Definition branch_if:=match branch_seq with Seq i _=>i|_=>Skip end.
Definition branch_rest:=match branch_seq with Seq _ r=>r|_=>Skip end.
Definition branch_guard:=match branch_if with If g _ _=>g|_=>Const(n2w 0) end.
Definition deploy_node:=match branch_if with If _ d _=>d|_=>Skip end.
Definition branch_else:=match branch_if with If _ _ e=>e|_=>Skip end.
Definition deploy_args:=match deploy_node with DecCall _ _ _ a _=>a|_=>[] end.
Definition deploy_tail:=match deploy_node with DecCall _ _ _ _ t=>t|_=>Skip end.
Definition zero_kind:=match zero_call with Call k _ _=>k|_=>None end.
Fixpoint dep_ahead(p:prog 64):bool:=match p with
|DecCall _ _ f _ b=>bool_decide(f=strlit "account_deployable")||dep_ahead b
|Call _ f _=>bool_decide(f=strlit "account_deployable")
|Seq a b|If _ a b=>dep_ahead a||dep_ahead b
|Dec _ _ _ b=>dep_ahead b
|_=>false end.
Local Transparent allocated_result_body.
Example wrapper_spine:
allocated_result_body=Seq zero_call frame_scope /\frame_scope=Dec(strlit "frame")One(Const(n2w 0))branch_seq /\
branch_seq=Seq branch_if branch_rest /\branch_if=If branch_guard deploy_node branch_else /\
deploy_node=DecCall(strlit "dep")One(strlit "account_deployable")deploy_args deploy_tail /\
zero_call=Call zero_kind(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)] /\zero_kind=Some(None,None) /\
dep_ahead zero_call=false /\dep_ahead branch_rest=false /\dep_ahead branch_else=false /\dep_ahead deploy_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque allocated_result_body zero_call frame_scope branch_seq branch_if branch_rest branch_guard deploy_node branch_else deploy_args deploy_tail zero_kind.


Definition prefix_state {F}(en s:state 64 F)(out:word 64):=
has_word s(strlit "out")out /\(exists hs,heap_ptr_at s hs /\aligned 3 hs /\w2n out<=w2n hs<=w2n heap_limit) /\
FLOOKUP(globals s)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals s)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs s=memaddrs en /\be s=be en /\(forall a,w2n a+8<=w2n out ->memory s a=memory en a).
Lemma alloc_prefix {F}(en u:state 64 F) out body ls rt val:code en=guest_table ->heap_ptr_at en out ->w2n out<=w2n heap_limit ->
Qz1d0.entry_call en(strlit "alloc")[Const(n2w 96)]body ls rt ->
evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return val),u) ->
prefix_state en(set_var(strlit "out")val(set_locals(locals en)u))out.
Proof.
intros C Hp Lim(vs & A & L & Tick) Run.
change(Some [ValWord(n2w 96:word 64)]=Some vs) in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Be.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 96) val C eq_refl Run)as(p & Heap & Room & Hi & -> & Mem & G) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
unfold prefix_state,has_word,heap_ptr_at;cbn [set_var set_locals locals globals memory memaddrs be].
rewrite G;cbn [set_locals dec_clock set_clock globals] in *.
split;[rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]|].
split;[exists(heap_next out(n2w 96));rewrite FLOOKUP_UPDATE;destruct(decide _);[|congruence];split;[reflexivity|split;[apply aligned_align|]]|].
{ pose proof(Room ltac:(lia))as R;rewrite w2n_n2w,N.mod_small in R by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !FLOOKUP_UPDATE;destruct(decide _);[discriminate|];destruct(decide _);[discriminate|].
split;[reflexivity|split;[reflexivity|split;[exact Dom|split;[exact Be|intros a _;rewrite Mem;reflexivity]]]].
Qed.
Ltac spine_rw H:=destruct wrapper_spine as(S1 & S2 & S3 & S4 & S5 & S6 & _);
first[rewrite S1 in H|rewrite S2 in H|rewrite S3 in H|rewrite S4 in H|rewrite S5 in H|idtac].
End Qz100a.

Module Qz100b.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9.
Import Parameters.
Import alignment.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.
Lemma decl_exn {F} name sh e p(s t:state 64 F) x:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag x),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag x),u) /\
t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Example finish_tail_quiet:evm_free evm_quiet_fn(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scratch_order_up cap cap' g:cap<=cap' ->scratch_order cap g ->scratch_order cap' g.
Proof. intros L(fp & sp & F1 & S1 & O);exists fp,sp;repeat split;try assumption;lia. Qed.
(* finish_child ending in EvmErr: raised before the pop the stack is unchanged; raised after
   the pop the parent is current and the scratch pointer is still below the popped record. *)
Import Qzf02 Qzefe Qz468 Qz46c.


Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(decl_exn _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok) root(start s t:state 64 F) base oev ocont rec ev x:
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_finish_child)s ->mapped s ->
marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->rec<>base ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->
exists rec' ev',marked_placement t base oev ocont rec' ev' /\scratch_order(w2n rec')(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(y & Gy & Sy);pose proof(reached_global_shape root start p w _ _ P Gy)as Hg;destruct Hg as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(record_load st rec0 0 v3 parent ltac:(hw) V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(record_load st rec0 16 v4 kind ltac:(hw) V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,marked_placement u11 base oev ocont pr pa /\scratch_order(w2n pr)(globals u11)).
{ destruct Final as(pr & pa & Pl & Rest);exists pr,pa;rewrite Gend.
split;[exact(placement_same_marked _ _ _ _ _ _ _ Mend Gend Pl)|].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=guest_table)by exact C.
assert(Pw:marked_placement w base oev ocont rec0 ev0)by exact(placement_same_marked s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:scratch_order(w2n rec0)(globals w))by exact Order.
assert(Wrec:has_word w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:has_word w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->marked_cells rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold marked_cells,stack_cells;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start fin_pre w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr fin_pre w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',marked_placement u11 base oev ocont rec' ev' /\scratch_order(w2n rec')(globals u11)).
{ pose proof(seq_cases _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' & Er & A1)|(y1 & A1 & E12)].
- injection Er as <-.
pose proof(marked_prog_placement fin_pre w w u11 fin_pre _ base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & _).
exists rec0,ev0;split;[exact P1|exact(cap_run fin_pre w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)].
- pose proof(marked_prog_placement fin_pre w w y1 fin_pre None base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & Keep1).
pose proof(cap_run fin_pre w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:has_word y1(strlit "rec")rec0)by(unfold has_word;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:has_word y1(strlit "parent")parent)by(unfold has_word;rewrite(Lk _ Kp);exact Wpar).
assert(G0:gas_cell y1 rec0 0=panSem.Word parent)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:gas_cell y1 rec0 16=panSem.Word kind)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(seq_cases _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' & Er & A2)|(y2 & A2 & E13)].
{ exfalso;injection Er as <-.
assert(Cy1:code y1=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(evm_free_sound(finish_pop_ev,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(seq_cases _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' & Er & A3)|(y3 & A3 & E14)].
{ exfalso;injection Er as <-.
assert(Cy2:code y2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(evm_free_sound(finish_pop_cont,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(marked_finish_pop y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' & m48' & m56' & P3 & Gap' & _ & _ & _ & _ & _ & _).
pose proof(global_assign_effect _ _ _ _ A2)as Hy2;destruct Hy2 as(e2 & _ & Y2).
pose proof(global_assign_effect _ _ _ _ A3)as Hy3;destruct Hy3 as(e3 & _ & Y3).
assert(O3:scratch_order(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(frame_record_room ev0 Rd);lia|].
destruct O1 as(fp & sp & Fo1 & So1 & Oo);exists fp,sp;rewrite Y3,Y2;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start fin_post y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr fin_post y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=guest_table)by exact(path_code _ _ C0 _ _ Ry3).
pose proof(seq_cases _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' & Er & A4)|(y4 & A4 & E15)].
+ injection Er as <-.
pose proof(marked_prog_placement fin_post y3 y3 u11 fin_post _ base oev ocont prev' parent Cy3(reached_checked root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF fin_post y3 prev' RrPost Fq SXq SLq fin_post_direct(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4 & _).
exists prev',parent;split;[exact P4|exact(cap_run fin_post y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)].
+ exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(evm_free_sound(_,y4)(path_code _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' & ev' & Pf & Of).
exists rec',ev';split;[refine(placement_same_marked u11 _ _ _ _ _ _ _ _ Pf);reflexivity|exact Of].
Qed.
End Qz100b.

Module Qz100c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Import list.
Import finite_map alist.
Import Qz2d4 Qz1d6 Qzb Qz1d0.
Open Scope N_scope.
(* The start_child entry: eight scalar parameters, so every argument is a word and each
   parameter is bound to its argument. *)
Definition start_child_params:=List.map strlit ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Lemma start_child_table:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun k=>(k,One))start_child_params,(function_body guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rel_cons {A B}(R:A->B->Prop) x xs vs:LIST_REL R(x::xs)vs ->exists y ys,vs=y::ys /\R x y /\LIST_REL R xs ys.
Proof. inversion 1;subst;eauto. Qed.
Lemma rel_nil {A B}(R:A->B->Prop) vs:LIST_REL R [] vs ->vs=[].
Proof. inversion 1;reflexivity. Qed.
Theorem start_child_entry_words {F}(s:state 64 F)(vs:list(v 64)) pc ls rt:code s=guest_table ->
lookup_code(code s)(strlit "start_child")vs=Some(pc,(ls,rt)) ->
pc=function_body guestFn_start_child /\exists a b c d e f g h,vs=[ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\
ls=FEMPTY |++ ZIP(start_child_params,vs).
Proof.
intros C L;unfold lookup_code in L;rewrite C,start_child_table in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _;split;[reflexivity|].
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn [List.map start_child_params] in B.
do 8(let y:=fresh "y" in let S:=fresh "S" in let W:=fresh "W" in
let B2:=fresh "Bn" in destruct(rel_cons _ _ _ _ B)as(y & ? & -> & S & B2);clear B;rename B2 into B;cbn [snd] in S;destruct(shaped_one y(eq_sym S))as(W & ->)).
rewrite(rel_nil _ _ B).
do 8 eexists;split;reflexivity.
Qed.
Theorem start_child_entry {F}(s:state 64 F) args pc ls rt:code s=guest_table ->entry_call s(strlit "start_child")args pc ls rt ->
let e:=set_locals ls(dec_clock s) in
pc=function_body guestFn_start_child /\exists a b c d x f g h,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord b;ValWord c;ValWord d;ValWord x;ValWord f;ValWord g;ValWord h] /\
has_word e(strlit "cm")a /\has_word e(strlit "kind")b /\has_word e(strlit "child_mark")c /\has_word e(strlit "child_mem_mark")d /\
scalar_locals e resume_args.
Proof.
intros C(vs & A & L & _) e.
destruct(start_child_entry_words s vs pc ls rt C L)as(Pc & a & b & c & d & x & f & g & h & -> & ->).
split;[exact Pc|exists a,b,c,d,x,f,g,h;split;[exact A|]].
unfold e,has_word,scalar_locals;cbn [set_locals locals start_child_params List.map ZIP].
split;[|split;[|split;[|split]]];
[rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity..|].
intros k In;cbn [resume_args List.map List.In] in In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;
unfold has_word;cbn [set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity.
Qed.
End Qz100c.

Module Qz100d.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 Qz30f.
Import Parameters.
Import alignment.
Import LowCells Qz255 Qzf08 Qz79f Qz248.
Import list.
Import alist.
Import Qzf09 Qz248.
Open Scope N_scope.
(* The family {child_message}: the scratch message of a launch, handled inside the dispatch run. *)
Definition cm_w(f:funname):bool:=bool_decide(f=strlit "child_message").
Definition cm_reach:list funname:=map strlit
["op_dispatch"; "run_frames"; "process_message"; "process_create_message"; "child_message"; "generic_create";
"op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall"; "op_staticcall";
"process_message_call"; "process_unchecked_system_transaction"; "process_checked_system_transaction";
"process_transaction"; "process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1";
"attempt_l2"; "attempt_l3"; "attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7";
"verify_stateless_new_payload"; "main"].

Definition cm_allowed(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))cm_reach).
Example cm_table:forallb(excluded_entry(w_call cm_w)cm_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Section Callee.
Context {F:Type}.
(* A call to a function that never reaches child_message, from a state reached outside
   child_message calls: the callee run is entirely outside child_message calls. *)


End Callee.


Ltac cmstep:=let g:=fresh in let a:=fresh in let H:=fresh in let E:=fresh in intros g a H;cbn [calls_here] in H;
first[(destruct H as[E _];subst;vm_compute;reflexivity)|destruct H].
End Qz100d.

Module Qz100e.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 Qz30f.
Import Parameters.
Import alignment.
Import LowCells Qz255 Qzf08 Qz79f.
Import list.
Import alist.
Import Qzf09 Qz100c.
Open Scope N_scope.
(* The memzero family. A memzero call whose [dst,dst+n) avoids an address leaves it unwritten. *)
Definition memzero_w(f:funname):bool:=bool_decide(f=strlit "memzero").




Lemma memzero_table:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition memzero_avoids {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d n,
extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma memzero_summary {F}(s:state 64 F) f args q ls rt a:code s=guest_table ->memzero_w f=true ->entry_call s f args q ls rt ->
memzero_avoids s args a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Proof.
intros C Wf(vs & A & L & _)Ok;unfold memzero_w in Wf;apply bool_decide_spec in Wf;subst f.
unfold lookup_code in L;rewrite C,memzero_table in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn [List.map] in B.
destruct(rel_cons _ _ _ _ B)as(y0 & r0 & -> & S0 & B0);destruct(rel_cons _ _ _ _ B0)as(y1 & r1 & -> & S1 & B1);rewrite(rel_nil _ _ B1)in A.
cbn [snd] in S0,S1;destruct(shaped_one y0(eq_sym S0))as(d & ->);destruct(shaped_one y1(eq_sym S1))as(n & ->).
destruct(Ok d n A)as(Fit & Room & Sep).
apply(memzero_separate_range _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];
unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
End Qz100e.

Module Qz100f.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 Qz30f.
Import Parameters.
Import alignment.
Import LowCells Qz255 Qzf08 Qz79f.
Import list.
Import alist.
Import Qzf09 Qz100c Qz100e Qz248 Qz459 Qz9a.
Open Scope N_scope.
(* msg_new_scratch: m := scratch_alloc(176); memzero(m,176); return m. Its only stores are the
   memzero of the fresh [m,m+176), which lies in [fp,sp) of the call. *)
Definition is_store(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true|_=>false end.
Definition alloc_only f:=bool_decide(f=strlit "scratch_alloc")||bool_decide(f=strlit "trap_with").
Example alloc_no_stores:forallb(excluded_entry is_store alloc_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition msg_scratch_body:prog 64:=DecCall(strlit "m")One(strlit "scratch_alloc")[panLang.Const(n2w 176)]
(Seq(panLang.Call(Some(None,None))(strlit "memzero")[Var Local(strlit "m");panLang.Const(n2w 176)])(panLang.Return(Var Local(strlit "m")))).
Lemma msg_scratch_table:FLOOKUP guest_table(strlit "msg_new_scratch")=Some([],(msg_scratch_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma scratch_alloc_table:FLOOKUP guest_table(strlit "scratch_alloc")=Some([(strlit "n",One)],(function_body guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem msg_scratch_writes {F}(e:state 64 F) fp sp a:code e=guest_table ->
FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->(w2n a+8<=w2n fp \/w2n sp<=w2n a) ->table_writes_separate msg_scratch_body e a.
Proof.
intros C Sp Fp Ord Out.
assert(Gen:forall q u,reached msg_scratch_body e q u ->is_store q=true ->table_writes_separate q u a ->True)by auto.
clear Gen.
assert(Main:forall q u,reached msg_scratch_body e q u ->is_store q=true ->
exists body en,reached body en q u /\table_writes_separate body en a).
{ intros q u R Sq.
destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q1 & u1 & E1 & R1)];[discriminate Sq|].
unfold msg_scratch_body in E1;inversion E1;subst.
- (* inside scratch_alloc: no stores *)
match goal with En:Qz1d0.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
assert(Al:alloc_only(strlit "scratch_alloc")=true)by(vm_compute;reflexivity).
pose proof(excluded_body is_store alloc_only alloc_no_stores _ _ _ _ _ _ C Ent Al)as X.
pose proof(excluded_reach is_store alloc_only alloc_no_stores q1(set_locals ls(dec_clock e))q u C X R1)as Off.
rewrite Sq in Off;discriminate Off.
- (* after scratch_alloc returned *)
match goal with En:Qz1d0.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs & A & L & _);cbn [extra.OPT_MMAP eval] in A;injection A as <-.
unfold lookup_code in L;rewrite C,scratch_alloc_table in L.
destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- _.
assert(Cn:code(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "n",One)],[ValWord(n2w 176)]))(dec_clock e))=guest_table)by exact C.
destruct(scratch_sized_return(n2w 176)_ _ _ Cn ltac:(unfold has_word;cbn [set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Bv0)
as(p & low & Pp & Lp & Lq & Room & -> & _ & _).
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord p))in Pp;change(FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord low))in Lp.
rewrite Sp in Pp;injection Pp as <-;rewrite Fp in Lp;injection Lp as <-.
specialize(Room Ord).
destruct(reach_first _ _ _ _ R1)as[(<- & <-)|(q2 & u2 & E2 & R2)];[discriminate Sq|].
inversion E2;subst.
+ destruct(reach_first _ _ _ _ R2)as[(<- & <-)|(q3 & u3 & E3 & R3)];[discriminate Sq|].
inversion E3;subst.
match goal with En:Qz1d0.entry_call _ _ _ _ _ _ |- _=>rename En into Em end.
assert(Mw:memzero_w(strlit "memzero")=true)by(vm_compute;reflexivity).
eexists _,_;split;[exact R3|refine(memzero_summary _(strlit "memzero")_ _ _ _ a _ Mw Em _)].
* cbn [set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Bv0);exact C.
* intros d n Ae;cbn [extra.OPT_MMAP eval] in Ae;unfold set_var in Ae;cbn [set_locals locals] in Ae;rewrite FLOOKUP_UPDATE in Ae.
destruct(decide _)as[_|Ne];[|contradiction].
injection Ae as <- <-.
change(w2n(n2w 176:word 64))with 176 in *;pose proof(w2n_lt sp).
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|lia]].
+ destruct(reach_first _ _ _ _ R2)as[(<- & <-)|(q3 & u3 & E3 & R3)];[discriminate Sq|inversion E3]. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
Import Qzaf Qzeff Qz956.
Import Parameters.
Definition msg_scratch_w(f:funname):bool:=bool_decide(f=strlit "msg_new_scratch").
Definition msg_scratch_avoids {F}(s:state 64 F)(a:word 64):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
w2n fp<=w2n sp /\(w2n a+8<=w2n fp \/w2n sp<=w2n a).


(* At a call with ordered arenas and sp <= cur_cont, the fresh message misses a low word below
   scratchStart and every marked cell of the caller's frame. *)
End Qz100f.

Module Qz1010.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 Qz30f.
Import Parameters.
Import alignment.
Import LowCells Qz255 Qzf08 Qz79f.
Import list.
Import alist.
Import Qzf09 Qz100e Qz100f Qz459 Qz1df Qz8e Qz3eb Qzef6 Qze07 Qz96.
Open Scope N_scope.
(* Stores relative to an unchanged local slot: every store is key+off with a scalar value
   (off+8<=N) or the value of a local listed in tab with a flat shape of n words
   (off+8*n<=N, off+8<=N). key is never assigned or rebound, tab locals are only rebound with
   their listed one-word shape; no calls. *)
Definition is_one_sh(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition flat_words(sh:shape):option N:=match sh with One=>Some 1
|Comb l=>if forallb is_one_sh l then Some(N.of_nat(length l)) else None|_=>None end.
Fixpoint tab_find(tab:list(varname*shape))(x:varname):option shape:=match tab with
|[]=>None|(y,sh)::r=>if bool_decide(y=x) then Some sh else tab_find r x end.
Definition value_ok(tab:list(varname*shape))(N off:N)(v:exp 64):bool:=
(scalar_exp v &&(off+8<=?N)) ||match v with Var Local x=>match tab_find tab x with
|Some sh=>match flat_words sh with Some n=>(off+8*n<=?N) &&(off+8<=?N)|None=>false end|None=>false end|_=>false end.
Fixpoint slot_only(key:varname)(tab:list(varname*shape))(N:N)(p:prog 64):bool:=match p with
| panLang.Store a v=>match fixed_offset key a with Some off=>value_ok tab N off v | None=>false end
| Seq a b|If _ a b=>slot_only key tab N a && slot_only key tab N b
| Dec k sh _ b=>negb(bool_decide(k=key)) &&match tab_find tab k with None=>true|Some sh'=>is_one_sh sh' &&is_one_sh sh end && slot_only key tab N b
| Assign Local k _=>negb(bool_decide(key=k))
| panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma slot_framed key tab N p:slot_only key tab N p=true ->framed key p=true /\shape_checked p=true.
Proof.
induction p;cbn [slot_only framed shape_checked];intro H;try discriminate H;try(split;reflexivity).
- apply Bool.andb_true_iff in H as(_ & B);exact(IHp B).
- destruct v;[|discriminate H];split;[exact H|reflexivity].
- apply Bool.andb_true_iff in H as(A & B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
- apply Bool.andb_true_iff in H as(A & B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
Qed.
Lemma one_val(v:panSem.v 64):shape_of v=One ->N.of_nat(length(flatten v))=1.
Proof. destruct v;cbn;intro H;try discriminate H;reflexivity. Qed.
Lemma flat_length(v:panSem.v 64) sh n:shape_of v=sh ->flat_words sh=Some n ->N.of_nat(length(flatten v))=n.
Proof.
intros <-;destruct v as[w|vs|nm fl];cbn [shape_of flat_words];intro H;[injection H as <-;reflexivity| |discriminate H].
destruct(forallb _ _)eqn:All;[injection H as <-|discriminate H].
rewrite map_length in *;clear -All;induction vs as[|x vs IH];[reflexivity|].
cbn [map forallb] in All;apply Bool.andb_true_iff in All as(X & R).
change(flatten(panSem.RStruct(x::vs)))with(flatten x++flatten(panSem.RStruct vs)).
rewrite app_length,Nat2N.inj_add,(one_val x)by(destruct(shape_of x);try discriminate X;reflexivity).
cbn [length];rewrite Nat2N.inj_succ,<-IH by exact R;lia.
Qed.
Lemma words_miss(a dst:word 64) ws:w2n dst+8*N.of_nat(length ws)<=dimword 64 ->
(w2n a+8<=w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact Logic.I|].
cbn [misses_words length] in *;rewrite Nat2N.inj_succ in Fit,Out;split.
- intro Eq;subst a;lia.
- destruct ws as[|w' ws'];[exact Logic.I|].
cbn [length] in Fit,Out,IH;rewrite Nat2N.inj_succ in Fit,Out.
assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia. }
apply IH;cbn [length];rewrite ?Nat2N.inj_succ;rewrite Step;lia.
Qed.
Definition tab_shaped {F}(tab:list(varname*shape))(s:state 64 F):=forall x sh v,tab_find tab x=Some sh ->FLOOKUP(locals s)x=Some v ->shape_of v=sh.
Theorem slot_only_writes {F} key tab N p:slot_only key tab N p=true ->forall(s:state 64 F) base a,has_word s key base ->tab_shaped tab s ->
w2n base+N<=dimword 64 ->(w2n a+8<=w2n base \/w2n base+N<=w2n a) ->table_writes_separate p s a.
Proof.
intros Sl s base a K Ts Fit Out.
assert(Inv:forall q u,reached p s q u ->slot_only key tab N q=true /\has_word u key base /\tab_shaped tab u).
{ induction 1 as[|p' s' q u R IH Edge];[auto|].
destruct IH as(Sq & Ku & Tu);destruct Edge;cbn [slot_only] in Sq;try discriminate Sq.
- apply Bool.andb_true_iff in Sq as(Nk & Sb);apply Bool.andb_true_iff in Nk as(Nk & Tk);apply Bool.negb_true_iff in Nk.
split;[exact Sb|split].
+ unfold has_word,set_var;cbn [set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Nk;discriminate Nk|exact Ku].
+ intros y sh' v' Ty Fy;unfold set_var in Fy;cbn [set_locals locals] in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[injection Fy as <-|exact(Tu y sh' v' Ty Fy)].
rewrite Ty in Tk;apply Bool.andb_true_iff in Tk as(A & B);destruct sh';try discriminate A;destruct sh;try discriminate B;congruence.
- apply Bool.andb_true_iff in Sq as(A & _);auto.
- apply Bool.andb_true_iff in Sq as(A & B);split;[exact B|].
destruct(slot_framed _ _ _ _ A)as(Fk & Sc).
split;[unfold has_word;rewrite(framed_sound key _ Fk _ _ None H Logic.I);exact Ku|].
intros y sh' v' Ty Fy.
pose proof(shape_checked_sound y _ Sc _ _ None H Logic.I)as Ss;unfold slot_shape in Ss;rewrite Fy in Ss.
destruct(FLOOKUP(locals s0)y)as[v0|]eqn:F0;[|discriminate Ss];injection Ss as Ss;rewrite Ss;exact(Tu y sh' v0 Ty F0).
- apply Bool.andb_true_iff in Sq as(A & B);destruct(negb _);auto. }
split.
- intros e v u dst val R D V.
destruct(Inv _ _ R)as(Sq & Ku & Tu);cbn [slot_only] in Sq.
destruct(fixed_offset key e)as[off|]eqn:Fo;[|discriminate Sq].
rewrite(fixed_address key e off u base Fo Ku)in D;injection D as <-.
unfold value_ok in Sq;apply Bool.orb_true_iff in Sq as[S|S].
+ apply Bool.andb_true_iff in S as(Sv & Le);apply N.leb_le in Le.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia).
destruct(scalar_eval u v val Sv V)as(w & ->);apply words_miss;rewrite Fo';unfold ValWord;cbn [flatten length];change(N.of_nat 1)with 1;lia.
+ destruct v;try discriminate S;destruct v;try discriminate S.
destruct(tab_find tab m)as[sh|]eqn:Tm;[|discriminate S].
destruct(flat_words sh)as[n|]eqn:Fw;[|discriminate S].
apply Bool.andb_true_iff in S as(L1 & L2);apply N.leb_le in L1,L2.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia).
cbn [eval] in V;pose proof(flat_length val sh n(Tu m sh val Tm V)Fw)as Ln.
apply words_miss;rewrite Fo',Ln;lia.
- intros e v u dst R D;destruct(Inv _ _ R)as(Sq & _);discriminate Sq.
Qed.
(* Parameter locals at a callee entry have their declared shapes. *)
Lemma zip_in_shape(ps:list(varname*shape))(vs:list(panSem.v 64)) x v:LIST_REL(fun p a=>snd p=shape_of a)ps vs ->
List.In(x,v)(ZIP(List.map fst ps,vs)) ->exists sh,List.In(x,sh)ps /\shape_of v=sh.
Proof.
induction 1 as[|p a ps vs Hp R IH];cbn [ZIP List.map List.In];[intros[]|].
intros[E|In];[injection E as <- <-;exists(snd p);destruct p;cbn in *;split;[left;reflexivity|congruence]|].
destruct(IH In)as(sh & I & S);exists sh;split;[right;exact I|exact S].
Qed.
Lemma entry_local_shape {F}(s:state 64 F) f(vs:list(panSem.v 64)) b(ls:fmap varname(panSem.v 64)) rt ps b0 rt0:code s=guest_table ->FLOOKUP guest_table f=Some(ps,(b0,rt0)) ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->forall x(v:panSem.v 64),FLOOKUP ls x=Some v ->exists sh,List.In(x,sh)ps /\shape_of v=sh.
Proof.
intros C T L x v Fx;unfold lookup_code in L;rewrite C,T in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as _ <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B.
rewrite FLOOKUP_FUPDATE_LIST in Fx;destruct(ALOOKUP _ x)as[w|]eqn:Al in Fx;[injection Fx as <-|discriminate Fx].
apply ALOOKUP_In in Al;apply in_rev in Al;exact(zip_in_shape _ _ _ _ B Al).
Qed.
(* child_message: pm := lds(ev+112); m := msg_new_scratch(); stores at m+k; return m. *)
Definition cm_entry:=match FLOOKUP guest_table(strlit "child_message")with Some e=>e|None=>([],(panLang.Skip,One))end.
Definition cm_params:=Eval vm_compute in fst cm_entry.
Definition cm_tab:=cm_params++[(strlit "stat",One)].
Definition cm_pm:exp 64:=match function_body guestFn_child_message with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition cm_rest:prog 64:=match function_body guestFn_child_message with Dec _ _ _(DecCall _ _ _ _ r)=>r|_=>panLang.Skip end.
Example cm_shape:FLOOKUP guest_table(strlit "child_message")=Some(cm_params,(function_body guestFn_child_message,One)) /\
function_body guestFn_child_message=Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]cm_rest) /\
slot_only(strlit "m")cm_tab 176 cm_rest=true /\tab_find cm_tab(strlit "m")=None /\tab_find cm_tab(strlit "pm")=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma cm_tab_params x sh sh':tab_find cm_tab x=Some sh ->List.In(x,sh')cm_params ->sh'=sh.
Proof.
intros T I;unfold cm_params in I;cbn [List.In] in I.
repeat(destruct I as[E|I];[injection E as <- <-;vm_compute in T;injection T as <-;reflexivity|]);destruct I.
Qed.
Theorem child_message_summary {F}(s:state 64 F) args q ls rt a:code s=guest_table ->entry_call s(strlit "child_message")args q ls rt ->
msg_scratch_avoids s a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Proof.
intros C Entry(fp & sp & Fp & Sp & Ord & Out).
destruct cm_shape as(T & Sh & Sl & Nm & Np).
pose proof Entry as(vs & _ & L & _).
pose proof(entry_local_shape s _ vs q ls rt _ _ _ C T L)as Shp.
unfold lookup_code in L;rewrite C,T in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as Hq _ _;subst q.
set(e:=set_locals ls(dec_clock s)).
assert(Ce:code e=guest_table)by exact C.
change(table_writes_separate(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]cm_rest))e a).
assert(Main:forall q u,reached(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]cm_rest))e q u ->is_store q=true ->
exists body en,reached body en q u /\table_writes_separate body en a).
{ intros q u R Sq.
destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q1 & u1 & E1 & R1)];[discriminate Sq|].
inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(<- & <-)|(q2 & u2 & E2 & R2)];[discriminate Sq|].
inversion E2;subst.
- match goal with En:Qz1d0.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
pose proof Ent as(vs' & _ & L' & _);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=guest_table),msg_scratch_table in L'.
destruct(_ && _)%bool in L';[|discriminate L'];injection L' as <- _ _.
eexists _,_;split;[exact R2|].
apply(msg_scratch_writes _ fp sp a);[exact C|exact Sp|exact Fp|exact Ord|exact Out].
- match goal with En:Qz1d0.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs' & _ & L' & _);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=guest_table),msg_scratch_table in L'.
destruct(_ && _)%bool in L';[|discriminate L'];injection L' as <- <- _.
match type of Bv0 with evaluate(_,?st)=_=>destruct(allocated_message_globals st _ fp sp _ C Sp Fp Ord Bv0)as(m & -> & Lm & Hm & _) end.
eexists _,_;split;[exact R2|].
apply(slot_only_writes(strlit "m")cm_tab 176 cm_rest Sl _ m a).
+ unfold has_word,set_var;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction].
+ intros x sh v Tx Fx;unfold set_var in Fx;cbn [set_locals locals] in Fx;rewrite !FLOOKUP_UPDATE in Fx.
destruct(decide _)as[<-|_];[rewrite Nm in Tx;discriminate Tx|].
destruct(decide _)as[<-|_];[rewrite Np in Tx;discriminate Tx|].
destruct(Shp x v Fx)as(sh' & I & S);rewrite S;exact(cm_tab_params x sh sh' Tx I).
+ pose proof(w2n_lt sp);change(dimword 64)with 18446744073709551616 in *;lia.
+ lia. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
End Qz1010.

Module Qz1011.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 Qz30f.
Import Parameters.
Import alignment.
Import list.
Import alist.
Import Qz37f Qz100c Qz953 Qze07 Qzf09 Qz100d Qz100f Qz1010.
Import Qzfea Qzf02 Qzf03 Qz469.
(* Option (b): a reach that is plain inside a callee body and family-avoiding from the root. *)
Lemma av_closed {F} W(r0:prog 64)(s0:state 64 F) root start ok:(forall f,ok f=true ->W f=false) ->
reach_closed(fun p w=>reached r0 s0 p w /\reached_av W root start p w)ok.
Proof.
intros Ok p s q u(R & A)E Dc Cc;split;[exact(reached_child _ _ _ _ _ _ R E)|].
destruct p;try(apply(av_step_nc W root start _ _ _ _ A E);intros f a H;cbn [calls_here] in H;destruct H;fail).
- eapply(av_step_call W);[exact A|exact E|split;reflexivity|apply Ok;eapply Cc;reflexivity].
- destruct(Dc _ _ _ _ _ eq_refl)as[->|Okf];[exact(av_step_cont W root start _ _ _ _ _ _ _ A E)|].
eapply(av_step_call W);[exact A|exact E|split;reflexivity|exact(Ok _ Okf)].
Qed.
(* callee_marked with the transport taken at a separate call node tr of the same call. *)
Theorem callee_marked_tr {F} W root(start:state 64 F) p tr st f args pc ls rt rec:code start=guest_table ->
(forall g,W g=true ->neutral g=true) ->forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true ->
residual_marked_av W root start ->marked_sum W root start ->
reached_av W root start p st ->W f=false ->neutral f=true ->calls_here p f args ->calls_here tr f args ->entry_call st f args pc ls rt ->
excludes_site sp_unsafe neutral tr=true ->check_live false tr=true ->directly_safe tr ->
FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals st) ->
residual_marked pc(set_locals ls(dec_clock st)).
Proof.
intros C0 Wn Tab ResA Sum Ap Wf N Here Htr Entry Xs Lv Sf Cc O.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ Ap))as Cs.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
pose proof(av_step_call W root start _ _ _ _ _ _ Ap Edge Here Wf)as Ae.
apply(callee_family_marked W tr st f args pc ls rt rec Cs Wn Tab N Htr Entry Xs Lv Sf Cc O(residual_marked_av_at W root start _ _ ResA Ae)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' ev c Ev Cc' Fr B O' Mc.
exact(Sum p' s' g args' q ls' rt'(av_trans W root start _ _ p' s' Ae Ap')Wg Here' Entry' rec ev c Ev Cc' Fr B O' Mc).
Qed.
(* The family is a subset of these names; wstep discharges the non-entry side condition of a
   reached_av step at a concrete node: no call, a continuation/handler target, or a callee
   outside the names. *)
Definition w_names:list funname:=List.map strlit ["child_message";"memzero";"msg_new_scratch";"memcpy";"htab_new";"node_new_hashed";
"node_new_leaf";"node_new_ext";"mpt_new";"acct_new";"lst_new";"node_new_branch";"msg_new";"acct_copy";"htab_new_scratch";"lst_new_scratch"].
Definition in_wn(g:funname):bool:=existsb(fun h=>bool_decide(h=g))w_names.
Ltac wstep Wl:=let g:=fresh "g" in let a:=fresh "a" in let Wg:=fresh "Wg" in let H:=fresh "H" in let Ne:=fresh "Ne" in
intros(g & a & ? & ? & Wg & H & _ & _ & Ne);cbn [calls_here] in H;
first[contradiction|exact(Ne eq_refl)|(destruct H as[?E _];subst;let Hl:=fresh in pose proof(Wl _ Wg)as Hl;vm_compute in Hl;discriminate Hl)].
(* The opcode dispatch class: op_dispatch, the call/create opcodes and generic_call/create.
   Their bodies only store (never the saved-mark cells), assign locals, raise, return, and call
   neutral functions, other dispatch functions, or start_child (only at the end of a launch suffix, see disp_ok). *)
Definition disp_names:list funname:=map strlit["op_dispatch";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";
"op_create";"op_create2";"generic_call";"generic_create"].
Definition disp_fn(f:funname):bool:=existsb(fun g=>bool_decide(g=f))disp_names.
Definition plain_call f args:prog 64:=panLang.Call(Some(None,None))f args.
Definition neutral_call_ok f args:bool:=excludes_site sp_unsafe neutral(plain_call f args) && check_live false(plain_call f args).
Definition dst_local(d:option(varkind*varname)):bool:=match d with None=>true | Some(Local,_)=>true | _=>false end.
(* The launch suffix of generic_call/generic_create, in phases:
   P1 after child_mark := scratch_mark(), P2 after child_mem_mark := frame_mem_mark(),
   P3 after cm := child_message(..), ending in start_child(cm,k,child_mark,child_mem_mark,..); return. *)
Inductive phase:=Off|P1|P2|P3.
Definition cmk:=strlit "child_mark".
Definition cmmk:=strlit "child_mem_mark".
Definition cmv:=strlit "cm".
Definition no_args(args:list(exp 64)):bool:=match args with []=>true|_=>false end.
Definition launch_args(args:list(exp 64)):bool:=match args with
|[Var Local a;panLang.Const k;Var Local x;Var Local y;_;_;_;_]=>bool_decide(a=cmv) &&negb(bool_decide(k=n2w 0)) &&bool_decide(x=cmk) &&bool_decide(y=cmmk)|_=>false end.
Fixpoint disp_ok(ph:phase)(p:prog 64):bool:=match ph with
| P1=>match p with DecCall k One f args q=>bool_decide(k=cmmk) &&bool_decide(f=strlit "frame_mem_mark") &&no_args args &&neutral_call_ok f args &&disp_ok P2 q|_=>false end
| P2=>match p with DecCall k One f args q=>bool_decide(k=cmv) &&bool_decide(f=strlit "child_message") &&neutral_call_ok f args &&disp_ok P3 q|_=>false end
| P3=>match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)=>bool_decide(f=strlit "start_child") &&launch_args args|_=>false end
| Off=>match p with
| panLang.Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true
| panLang.Store _ _=>negb(mark_store p)
| Dec _ _ _ b=>disp_ok Off b
| Seq a b|If _ a b=>disp_ok Off a && disp_ok Off b
| panLang.Call(Some(d,h))f args=>dst_local d &&negb(bool_decide(f=strlit "start_child")) &&negb(cm_w f) &&(disp_fn f || neutral_call_ok f args) &&
match h with None=>true | Some(tag,(_,hb))=>bool_decide(tag=evm_tag) && disp_ok Off hb end
| DecCall k sh f args b=>if bool_decide(k=cmk) then (match sh with One=>true|_=>false end) &&bool_decide(f=strlit "scratch_mark") &&no_args args &&neutral_call_ok f args &&disp_ok P1 b
else (disp_fn f || neutral_call_ok f args) &&negb(cm_w f) && disp_ok Off b
| _=>false end end.
Example disp_table:forallb(fun d=>negb(disp_fn(fst d)) || disp_ok Off(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_keys:cmmk<>cmk /\cmv<>cmk /\cmv<>cmmk.
Proof. repeat split;intro H;inversion H. Qed.
Lemma child_message_callee {F}(s:state 64 F) args b ls rt:code s=guest_table ->entry_call s(strlit "child_message")args b ls rt ->
b=function_body guestFn_child_message.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
assert(T:exists ps,FLOOKUP guest_table(strlit "child_message")=Some(ps,(function_body guestFn_child_message,One)))by(eexists;vm_compute;reflexivity).
destruct T as(ps & T);rewrite T in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
Qed.




Lemma disp_callee {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->disp_fn f=true ->disp_ok Off b=true.
Proof.
intros C(vs & _ & L & _)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof disp_table as All;rewrite forallb_forall in All.
pose proof(All _(Qz958.guest_table_in f _ T))as Ok;cbn [fst snd] in Ok;rewrite A in Ok;exact Ok.
Qed.


Lemma plain_direct f args:directly_safe(plain_call f args).
Proof. intros k In;reflexivity. Qed.
Section Disp.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Definition frame_inv(s:state 64 F):=exists rec ev,marked_placement s base oev ocont rec ev /\scratch_order(w2n rec)(globals s).
(* The launch facts at the tail start_child call, and what remains to be supplied there. *)
Definition launch_at(s:state 64 F)(rec c v m:word 64):=has_word s cmk c /\has_word s cmmk v /\has_word s cmv m /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n v<=w2n m /\w2n m+176<=w2n c /\w2n c<=w2n rec.
Definition start_site_ready(e:state 64 F)(m v:word 64):=mapped e /\empty_word e /\scratchStart<=w2n v.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Lemma frame_inv_same(s t:state 64 F):memory t=memory s ->globals t=globals s ->frame_inv s ->frame_inv t.
Proof.
intros M G(rec & ev & P & O);exists rec,ev;split;[exact(placement_same_marked s t _ _ _ _ _ M G P)|unfold scratch_order in *;rewrite G;exact O].
Qed.
Lemma GlR p w:reached root start p w ->good_locals size_good w.
Proof. intros P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P)). Qed.
Lemma EsR p w:reached root start p w ->empty_shaped w.
Proof. intros P;destruct Es as(y & Gy & Sy);destruct(reached_global_shape root start p w _ _ P Gy)as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. Qed.
Lemma neutral_callee_inv p(s:state 64 F) f args pc ls rt o u:reached root start p s ->calls_here p f args ->
neutral_call_ok f args=true ->entry_call s f args pc ls rt ->frame_inv s ->
residual_marked pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->frame_inv u.
Proof.
intros At Here Ok Entry(rec & ev & P & O)ResC Run Out.
pose proof(path_code _ _ C0 _ _ At)as Cs.
unfold neutral_call_ok in Ok;apply Bool.andb_true_iff in Ok as(Xc & Lc).
assert(N:neutral f=true)by(cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
destruct neutral_frame_globals as(Gev & Gcc).
pose proof(call_lift root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:frame_neutral pc=true).
{ unfold frame_neutral;rewrite(allowed_callee(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);
exact(allowed_callee(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs & _ & L & _).
pose proof(proj2(entry_good_locals size_good guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(excluded_body mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
destruct(marked_prog_placement pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR _ _ Rb)(EsR _ _ Rb)
(placement_same_marked s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResC Run)as(Pu & _).
exists rec,ev;split;[exact Pu|].
assert(Synth:exists r' u',evaluate(plain_call f args,s)=(r',u') /\heap_resumes r' /\globals u'=globals u).
{ destruct Entry as(vs' & A & L' & T);unfold plain_call;rewrite evaluate_eqn;cbn [evaluate_body];rewrite A,L'.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,Run.
destruct Out as[(v & -> & Sh)|(v & ->)].
- rewrite Sh,(proj2(bool_decide_spec(rt=rt))eq_refl);cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]].
- cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]]. }
destruct Synth as(r' & u' & Run' & Hr & Gu).
pose proof(cap_run(plain_call f args)s u'(w2n rec)r' Cs Xc Lc(plain_direct f args)O Run' Hr)as Ou.
unfold scratch_order in *;rewrite <-Gu;exact Ou.
Qed.
Example neutral_cm:forallb(fun g=>cm_w g || cm_allowed g)neutral_names=true /\cm_allowed(strlit "start_child")=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma neutral_cm_allowed f:neutral f=true ->cm_w f=false ->cm_allowed f=true.
Proof.
intros N Wc;unfold neutral in N;apply existsb_exists in N as(g & In & E);apply bool_decide_spec in E;subst g.
pose proof(proj1 neutral_cm)as T;rewrite forallb_forall in T;pose proof(T f In)as H;rewrite Wc in H;exact H.
Qed.

(* child_message's run at a launch: its stores stay in [fp,sp) with sp<=cur_cont. *)
Lemma cm_residual(st:state 64 F) args q ls rt c fv rec:code st=guest_table ->entry_call st(strlit "child_message")args q ls rt ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->
w2n fv<=w2n c ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->w2n c<=w2n rec ->
residual_marked q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Cc Le.
assert(N:neutral(strlit "child_message")=true)by(vm_compute;reflexivity).
assert(Sum:forall a rec' ev',FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->w2n rec'+104<=w2n ev' ->marked_cells rec' ev' a ->
table_writes_separate q(set_locals ls(dec_clock st))a).
{ intros a rec' ev' Cc' B Ma;rewrite Cc in Cc';injection Cc' as <-.
apply(child_message_summary st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|right]]].
unfold marked_cells,stack_cells in Ma;lia. }
split.
- intros dst_e val_e u dst v rec' ev' R _ _ Ev Cc' Fr B D V a Ma.
destruct(neutral_reached_globals st _ args q ls rt _ u C N Entry R)as(_ & Gc);rewrite Gc in Cc'.
exact(proj1(Sum a rec' ev' Cc' B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev' R Ev Cc' Fr B D a Ma.
destruct(neutral_reached_globals st _ args q ls rt _ u C N Entry R)as(_ & Gc);rewrite Gc in Cc'.
exact(proj2(Sum a rec' ev' Cc' B Ma)_ _ _ _ R D).
Qed.
Definition continues {a}(r:option(result a)):=r=None \/(exists v,r=Some(panSem.Return v)) \/(exists v,r=Some(Exception evm_tag v)).
Ltac fis H:=refine(frame_inv_same _ _ _ _ H);reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v & D)|(v & D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Definition phase_ok(ph:phase)(s:state 64 F):Prop:=match ph with
| Off=>True
| P1=>exists rec c,has_word s cmk c /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\w2n c<=w2n rec
| P2=>exists rec c v,has_word s cmk c /\has_word s cmmk v /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n c<=w2n rec
| P3=>exists rec c v m,launch_at s rec c v m end.
Lemma upd_ne(l:fmap varname(v 64)) x y val:x<>y ->FLOOKUP(l |+ (x,val))y=FLOOKUP l y.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma upd_eq(l:fmap varname(v 64)) x val:FLOOKUP(l |+ (x,val))x=Some val.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma launch_args_shape args:launch_args args=true ->exists k a4 a5 a6 a7,k<>n2w 0 /\
args=[Var Local cmv;panLang.Const k;Var Local cmk;Var Local cmmk;a4;a5;a6;a7].
Proof.
intro T;destruct args as[|a0[|a1[|a2[|a3[|a4[|a5[|a6[|a7[|a8 r]]]]]]]]];
repeat(cbn [launch_args] in T;match type of T with context[match ?x with _=>_ end]=>is_var x;destruct x end);try discriminate T.
apply Bool.andb_true_iff in T as(T & Y);apply Bool.andb_true_iff in T as(T & X);apply Bool.andb_true_iff in T as(A & K).
apply bool_decide_spec in A,X,Y;apply Bool.negb_true_iff in K.
subst;exists w,a4,a5,a6,a7;split;[intro E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K|reflexivity].
Qed.
Lemma mmap_four {A B}(f:A->option B) x0 x1 x2 x3 xs y0 y1 y2 y3 ys:extra.OPT_MMAP f(x0::x1::x2::x3::xs)=Some(y0::y1::y2::y3::ys) ->
f x0=Some y0 /\f x1=Some y1 /\f x2=Some y2 /\f x3=Some y3.
Proof. cbn [extra.OPT_MMAP];destruct(f x0),(f x1),(f x2),(f x3),(extra.OPT_MMAP f xs);intro H;try discriminate H;injection H as -> -> -> -> ->;auto. Qed.
(* The tail start_child call of a launch suffix keeps the frame invariant. *)
Lemma start_tail_inv(st:state 64 F) args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->
reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->
frame_inv st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) ->
(o=None \/continues o) ->frame_inv u.
Proof.
intros At Aa La I(rec0 & c & v & m & Lf) E Out.
pose proof(path_code _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as <- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(start_child_entry st args b ls rt Cs Entry)as(-> & a & k' & c' & d & x & f & g & h & A' & Cm & Kd & M48 & M56 & Sc).
destruct(launch_args_shape args La)as(k & a4 & a5 & a6 & a7 & Nz & ->).
destruct(mmap_four _ _ _ _ _ _ _ _ _ _ _ A')as(E0 & E1 & E2 & E3);cbn [eval] in E0,E1,E2,E3.
destruct Lf as(Hc & Hv & Hm & Cc0 & Sp & Fp & L1 & L1' & L2).
unfold has_word in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as <-;injection E1 as <-;injection E2 as <-;injection E3 as <-.
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & _);rewrite Cc0 in Cc;injection Cc as <-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))
as(Me & Ew & L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(call_lift root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(entry_good_locals size_good guest_sizes_good st _ vs _ ls rt Cs L)as(Gse & Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))q w /\reached_av W root start q w).
assert(ClS:reach_closed RrS fs_ok)by(apply av_closed;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(function_body guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(av_step_call W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->frame_neutral q=true ->excludes_site sp_unsafe neutral q=true ->check_live false q=true ->directly_safe q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->scratch_order(w2n rc)(globals w) ->residual_marked q w)
by(intros zq zw zr ZH;exact(fragment_marked W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
destruct(evaluate(function_body guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;noc2 Out|];injection E as <- <-.
destruct(marked_start_child_R RrS ClS(function_body guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3
(placement_same_marked st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child & recn & _ & Pn & On).
fis(ex_intro(fun r=>exists e,marked_placement v1 base oev ocont r e /\scratch_order(w2n r)(globals v1))recn(ex_intro _ child(conj Pn On))).
- injection E as <- <-;destruct Out as[D|[D|[(w & D)|(w & D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_R RrS ClS(function_body guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev Cs Qs Ds Gse Ese SubS R0S Me
(placement_same_marked st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(Pn & On).
fis(ex_intro(fun r=>exists e,marked_placement v1 base oev ocont r e /\scratch_order(w2n r)(globals v1))rec0(ex_intro _ ev(conj Pn On))).
Qed.
Lemma no_enter_nc p(s:state 64 F) q u:(forall g a,~calls_here p g a) ->~enters_family W p s q u.
Proof. intros N(g & a & ls & rt & _ & H & _);exact(N g a H). Qed.
Lemma no_enter_at p(s:state 64 F) q u f l:calls_here p f l ->W f=false ->~enters_family W p s q u.
Proof.
intros Here Ncm(g & a & ls & rt & Wg & H & _);destruct p;cbn [calls_here] in Here,H;try contradiction;
destruct Here as[-> _];destruct H as[<- _];rewrite Ncm in Wg;discriminate Wg.
Qed.
Lemma no_enter_cont k sh f a tl(s:state 64 F) u:~enters_family W(DecCall k sh f a tl)s tl u.
Proof. intros(g & b & ls & rt & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Lemma no_enter_handler d tag key h f a(s:state 64 F) u:~enters_family W(panLang.Call(Some(d,Some(tag,(key,h))))f a)s h u.
Proof. intros(g & b & ls & rt & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Ltac dcall_pre E Cn A L Ck Entry:=
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as <- _;noc Cn];
destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as <- _;noc Cn];
destruct(clock _=?0)eqn:Ck;[injection E as <- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
Theorem disp_run(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->frame_inv(snd x) ->phase_ok ph(snd x) ->
forall r t,evaluate x=(r,t) ->continues r ->frame_inv t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(path_code _ _ C0 _ _ At)as Cs.
assert(Desc:forall ph' q u,child_run p st q u ->~enters_family W p st q u ->disp_ok ph' q=true ->frame_inv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->frame_inv v).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(child_decreases _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
(* summary of a dispatch or neutral callee run ending in Return or EvmErr *)
assert(Callee:forall f l pc ls rt o u,calls_here p f l ->entry_call st f l pc ls rt ->
(disp_fn f=true \/neutral_call_ok f l=true) ->cm_w f=false ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->frame_inv u).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:frame_inv(set_locals ls(dec_clock st)))by fis I.
destruct Which as[Dp|Nc].
- pose proof(disp_callee st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(no_enter_at _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:residual_marked pc(set_locals ls(dec_clock st))).
{ destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(w_call_marked W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & Lc).
exact(callee_marked_tr W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(plain_direct f l)Cc O). }
exact(neutral_callee_inv p st f l pc ls rt o u At Here Nc Entry I ResC Run Out). }
destruct ph.
- (* outside launch suffixes *)
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn [disp_ok] in K;try discriminate K.
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as _ <-;exact I.
+ (* Dec *) rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
pose proof(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply no_enter_nc;intros ? ? H;exact H)K ltac:(fis I)Logic.I _ _ B Cn)as Iu.
fis Iu.
+ (* Assign Local *) destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as <- <-;[|noc Cn].
fis I.
+ (* Store *) rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as <- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as <- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _ <-|injection E as <- _;noc Cn].
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(framed_top st base rec ev(marked_framed st base rec ev Chain))as(B & R).
exists rec,ev;split;[|exact O].
apply(marked_placement_keep st _ base oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn [memory set_memory];refine(misses_words_sound a _ _ _ _ _ _ Sm).
destruct(full_site ea eb)eqn:G.
* exact(marked_full_site_misses st ea eb rec ev dst val a(GlR _ _ At)(EsR _ _ At)G Ev R B D Vv(marked_cells_outside rec ev a B Cell)).
* apply Bool.negb_true_iff in K.
exact(proj1 ResA ea eb st dst val rec ev Aa G K Ev Cc R B D Vv a Cell).
+ (* Seq *) apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
* injection E as <- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ L Cn).
* exact(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply no_enter_nc;intros ? ? H;exact H) K2(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ L(or_introl eq_refl))Logic.I _ _ E Cn).
+ (* If *) apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply no_enter_nc;intros ? ? H;exact H) K2 I Logic.I _ _ E Cn)].
+ (* Call *) destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K & Kh);apply Bool.andb_true_iff in K as(K & Which);apply Bool.andb_true_iff in K as(K & Ncm);apply Bool.andb_true_iff in K as(Dl & _);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:disp_fn f=true \/neutral_call_ok f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
* destruct(negb _)eqn:Sh in E;[injection E as <- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Iu.
destruct d as[[[] xx]|];cbn [dst_local] in Dl;try discriminate Dl.
-- destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[fis Iu|noc Cn].
-- injection E as <- <-;fis Iu.
* destruct h as[[label[binding hb]]|].
-- destruct(bool_decide(tag=label))eqn:Tag.
++ apply bool_decide_spec in Tag;subst label.
cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & Khb);apply bool_decide_spec in Te;subst tag.
destruct(FLOOKUP(eshapes st)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;noc Cn].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;noc Cn].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply no_enter_handler)Khb ltac:(fis Iu)Logic.I _ _ E Cn).
++ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & _);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+ (* DecCall *) dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
* (* child_mark := scratch_mark() opens a launch suffix *)
apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Sh1 & Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(nullary_mark_read st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu & Sp).
destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct O as(fp & sp & Fg & Sg & _ & Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold has_word;cbn [set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(fis Iu)Ph1 _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
* apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(Which & Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:disp_fn f=true \/neutral_call_ok f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(fis Iu)Logic.I _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+ (* Raise *) rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as <- _;noc Cn);destruct(_ && _)%bool;injection E as _ <-;fis I.
+ (* Return *) rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as _ <-;fis I.
- (* P1: child_mem_mark := frame_mem_mark() *)
destruct p;cbn [disp_ok] in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(nullary_mark_read st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu & Fp).
destruct Ph as(rec & c & Hc & Cc & Sp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & _);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1 & _).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold has_word in *;cbn [set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(fis Iu)Ph2 _ _ Tail Cn)as Iz.
fis Iz.
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
- (* P2: cm := child_message(..) *)
destruct p;cbn [disp_ok] in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(child_message_callee st l b ls rt Cs Entry)as Hb.
assert(ResCM:residual_marked b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
pose proof I as(rec'' & ev'' & P'' & fp'' & sp'' & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
exact(cm_residual st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le). }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(neutral_callee_inv _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
subst b.
destruct(child_message_globals(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m & -> & Lv & Lm & Gu).
destruct launch_keys as(K1 & K2 & K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold launch_at,has_word in *;cbn [set_var set_locals locals globals];rewrite Gu;cbn [set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|
split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(fis Iu)Ph3 _ _ Tail Cn)as Iz.
fis Iz.
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(neutral_callee_inv _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
- (* P3: start_child(..); return *)
destruct p;cbn [disp_ok] in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;
destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs & La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply no_enter_nc;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+ injection E as <- <-;exact(start_tail_inv st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+ pose proof(start_tail_inv st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Iu.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval u1 e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as <- <-;[fis Iu|noc Cn].
Qed.
End Disp.
End Qz1011.

Module Qz1012.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz869 Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef.
Import Parameters.
Import alignment.
(* The run_frames loop: Dec go 1 (Seq (While (go<>0) (Dec done 0 (Seq rf_disp rf_fin))) (Return 0)).
   rf_disp dispatches one opcode under try/catch; rf_fin runs frame_epilogue and either exits
   at the kind-0 base record (restoring the outer ev and cur_cont, go := 0) or pops via
   finish_child under try/catch. *)
Definition rf_loop:=match function_body guestFn_run_frames with Dec _ _ _(Seq(While _ b)_)=>b | _=>panLang.Skip end.
Definition rf_guard:exp 64:=panLang.Cmp NotEqual(Var Local(strlit "go"))(panLang.Const(n2w 0)).
Definition rf_disp:=match rf_loop with Dec _ _ _(Seq a _)=>a | _=>panLang.Skip end.
Definition rf_fin:=match rf_loop with Dec _ _ _(Seq _ b)=>b | _=>panLang.Skip end.
Definition rf_exit_guard:exp 64:=panLang.Cmp Equal(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 16)]))(panLang.Const(n2w 0)).
Definition rf_epilogue:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].
Definition rf_handler(v:string):prog 64:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit v)].
Definition rf_pop:prog 64:=Dec(strlit "err2")One(panLang.Const(n2w 0))
(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",rf_handler "err2"))))(strlit "finish_child")[]).
Definition rf_exit:prog 64:=Seq exit_ev(Seq exit_cont(Assign Local(strlit "go")(panLang.Const(n2w 0)))).
Example run_frames_shape:
function_body guestFn_run_frames=Dec(strlit "go")One(panLang.Const(n2w 1))(Seq(While rf_guard rf_loop)(panLang.Return(panLang.Const(n2w 0)))) /\
rf_loop=Dec(strlit "done")One(panLang.Const(n2w 0))(Seq rf_disp rf_fin) /\
rf_fin=If(panLang.Cmp NotEqual(Var Local(strlit "done"))(panLang.Const(n2w 0)))(Seq panLang.Skip(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop)))panLang.Skip.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rf_checks:disp_ok Off rf_disp=true /\neutral_call_ok(strlit "frame_epilogue")[]=true /\
neutral_call_ok(strlit "frame_exception")[Var Local(strlit "err2")]=true /\keeps_local(strlit "go")rf_disp=true /\
frame_neutral(rf_handler "err2")=true /\decls_good size_good(rf_handler "err2")=true /\excludes_site mark_store neutral(rf_handler "err2")=true /\
frame_neutral rf_epilogue=true /\decls_good size_good rf_epilogue=true /\excludes_site mark_store neutral rf_epilogue=true /\
excludes_site sp_unsafe neutral rf_epilogue=true /\check_live false rf_epilogue=true /\
excludes_site sp_unsafe neutral(rf_handler "err2")=true /\check_live false(rf_handler "err2")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint no_bc(p:prog 64):bool:=match p with
| panLang.Break|panLang.Continue=>false
| Dec _ _ _ b|DecCall _ _ _ _ b=>no_bc b
| Seq a b|If _ a b=>no_bc a && no_bc b
| panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_bc b
| _=>true end.
Theorem no_bc_sound {F}(x:prog 64*state 64 F):no_bc(fst x)=true ->
forall r t,evaluate x=(r,t) ->r<>Some panSem.Break /\r<>Some panSem.Continue.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros K r t E.
assert(Desc:forall q u,child_run p st q u ->no_bc q=true ->forall rr v,evaluate(q,u)=(rr,v) ->rr<>Some panSem.Break /\rr<>Some panSem.Continue).
{ intros q u Step Kq rr v Ev;exact(IH(q,u)(child_decreases _ _ _ _ Step)Kq rr v Ev). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [no_bc] in K;try discriminate K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- _;split;discriminate].
- destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;split;discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;split;discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;split;discriminate).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E)|exact(Desc _ _ Step K2 _ _ E)].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;split;discriminate).
destruct(negb _)eqn:Z;[|injection E as <- _;split;discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[[]|];try(injection E as <- _;split;discriminate);
try exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B ltac:(auto))K _ _ E).
all:exfalso;exact(proj1(Desc _ _(while_body_run _ _ _ _ G Nz C)ltac:(destruct p;reflexivity||exact K)_ _ B)eq_refl).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- _;split;discriminate].
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;split;discriminate).
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- _;split;discriminate.
+ destruct o as[[dst[[label[binding body]]|]]|];try(injection E as <- _;split;discriminate).
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- _;split;discriminate].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- _;split;discriminate].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;split;discriminate].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)K _ _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- _;split;discriminate].
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try(injection E as <- _;split;discriminate).
destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;split;discriminate];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ _ Tail).
Qed.
Example rf_loop_no_bc:no_bc rf_loop=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque rf_loop rf_disp rf_fin.
Lemma cmp_eval {F}(s:state 64 F) c a b v:eval s(panLang.Cmp c a b)=Some v ->
exists x y,eval s a=Some(ValWord x) /\eval s b=Some(ValWord y) /\v=ValWord(if word_cmp c x y then n2w 1 else n2w 0).
Proof.
cbn [eval];destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate.
intros E;injection E as <-;exists x,y;auto.
Qed.
Lemma framed_base_kind {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->gas_cell s base 16=panSem.Word(n2w 0).
Proof. intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[exact K|exact IH]. Qed.
Import Qzf09 Qz100d Qzfea Qzf02 Qz469 Qzfb9 Qz100b.
Section Loop.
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
Definition go_key:=strlit "go".
Lemma frag_inv(p:prog 64)(s t:state 64 F) r:reached root start p s ->reached_av W root start p s ->excludes_site(w_call cm_w)cm_allowed p=true ->
frame_neutral p=true ->decls_good size_good p=true ->
excludes_site mark_store neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
frame_inv base oev ocont s ->evaluate(p,s)=(r,t) ->heap_resumes r ->frame_inv base oev ocont t.
Proof.
intros At Aa Xc Fn Dg Xm Xs Lv Ds(rec & ev & P & O)Run Hr.
pose proof(GlR root start C0 Dr Gs _ _ At)as Gl;pose proof(EsR root start Es _ _ At)as Em.
pose proof(path_code _ _ C0 _ _ At)as Cs.
pose proof(fragment_marked W root start C0 Wn Tab ResA MSum p s rec Aa Fn Xs Lv Ds(proj1(proj2 P))O)as ResP.
pose proof(marked_prog_placement p s s t p r base oev ocont rec ev Cs(reached_checked root start p s C0 Qr At)(reached_root _ _)Fn Dg Xm Gl Em P ResP Run)as Hp;destruct Hp as(Pt & _).
exists rec,ev;split;[exact Pt|exact(cap_run p s t(w2n rec)r(path_code _ _ C0 _ _ At)Xs Lv Ds O Run Hr)].
Qed.
Lemma call_direct f args d h:dst_local d=true ->(forall k,List.In k arena_fields ->match h with Some(_,(_,b))=>keeps_key k(fun _=>true)b | None=>true end=true) ->
directly_safe(panLang.Call(Some(d,h))f args).
Proof.
intros Dl Hb k In;cbn [keeps_key];destruct d as[[[] x]|];cbn in Dl;try discriminate Dl;cbn;
destruct h as[[e[x' b]]|];[rewrite(Hb k In);reflexivity|reflexivity|rewrite(Hb k In);reflexivity|reflexivity].
Qed.
Lemma exit_branch(y u:state 64 F) rec ev:marked_placement y base oev ocont rec ev ->gas_cell y rec 16=panSem.Word(n2w 0) ->
evaluate(rf_exit,y)=(None,u) ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u)go_key=Some(ValWord(n2w 0)).
Proof.
intros P K E;unfold rf_exit in E.
pose proof(seq_cases _ _ _ _ _ E)as H;destruct H as[(r' & Er & _)|(z1 & A1 & E2)];[discriminate Er|].
pose proof(seq_cases _ _ _ _ _ E2)as H;destruct H as[(r' & Er & _)|(z2 & A2 & E3)];[discriminate Er|].
pose proof(stack_exit y z1 z2 base oev ocont rec ev(marked_stack y base oev ocont rec ev P)K A1 A2)as Hx;destruct Hx as(_ & Ev & Cc & _).
rewrite evaluate_eqn in E3;cbn [evaluate_body eval] in E3;destruct(is_valid_value _ _ _ _);[injection E3 as <-|discriminate E3].
cbn [set_kvar set_var set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
unfold go_key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
Lemma finish_child_lookup:FLOOKUP guest_table(strlit "finish_child")=Some([],(function_body guestFn_finish_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pop_branch(y u:state 64 F) rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->marked_placement y base oev ocont rec ev ->
scratch_order(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->frame_inv base oev ocont u.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_ & _ & _ & _ & Fh & Dh & Xh & _ & _ & _ & _ & _ & Sh0 & Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y |+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",rf_handler "err2"))))(strlit "finish_child")[])y0)
by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(path_code _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn [evaluate_body extra.OPT_MMAP] in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists [];auto).
assert(Eb:b=function_body guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,finish_child_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(call_lift root start y0 _ _ [] _ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(entry_good_locals size_good guest_sizes_good y0 _ [] _ ls rt Cy0 L)as(Gf & Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))q w /\reached_av W root start q w).
assert(ClF:reach_closed RrF fs_ok)by(apply av_closed;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(av_step_call W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->frame_neutral q=true ->excludes_site sp_unsafe neutral q=true ->check_live false q=true ->directly_safe q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->scratch_order(w2n rc)(globals w) ->residual_marked q w)
by(intros zq zw zr ZH;exact(fragment_marked W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
assert(Pe:marked_placement(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(placement_same_marked y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:scratch_order(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(function_body guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as <-.
pose proof(marked_finish_child_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev & parent & Pz & Oz & _).
exists prev,parent;split;[refine(placement_same_marked z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_ && _)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' & ev' & Pz & Oz).
assert(Rh:reached root start(rf_handler "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))
by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
assert(Ih:frame_inv base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(placement_same_marked z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(frag_inv _ _ _ None Rh Rha ltac:(vm_compute;reflexivity)Fh Dh Xh Sh0 Lh(call_direct _ _ None None eq_refl(fun _ _=>eq_refl))Ih B I)as Iz.
destruct Iz as(r1 & e1 & Pz1 & Oz1);exists r1,e1;split;[refine(placement_same_marked z _ _ _ _ _ _ _ _ Pz1);reflexivity|exact Oz1].
Qed.
Lemma rf_iter(s u:state 64 F):reached root start rf_loop s ->reached_av W root start rf_loop s ->frame_inv base oev ocont s ->evaluate(rf_loop,s)=(None,u) ->
(frame_inv base oev ocont u /\FLOOKUP(locals u)go_key=FLOOKUP(locals s)go_key) \/
(FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u)go_key=Some(ValWord(n2w 0))).
Proof.
intros R Ra I E;destruct run_frames_shape as(_ & Hl & Hf).
destruct rf_checks as(Kd & Ne & Nh & Kgo & Fh & Dh & Xh & Fe & De & Xe & Se & Le & Sh0 & Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq rf_disp rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s |+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq rf_disp rf_fin)s1)
by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:frame_inv base oev ocont s1)by(refine(frame_inv_same base oev ocont s _ _ _ I);reflexivity).
assert(Go1:FLOOKUP(locals s1)go_key=FLOOKUP(locals s)go_key)by exact(set_var_key s(strlit "done")(ValWord(n2w 0))go_key ltac:(unfold go_key;discriminate)).
pose proof(seq_cases _ _ _ _ _ B)as H;destruct H as[(r' & Er & _)|(y1 & A1 & B2)];[discriminate Er|].
assert(Rd:reached root start rf_disp s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(disp_run root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(rf_disp,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(keeps_local_sound go_key(rf_disp,s1)Kgo None y1 A1(or_introl eq_refl))as Gy1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:(frame_inv base oev ocont u1 /\FLOOKUP(locals u1)go_key=FLOOKUP(locals y1)go_key) \/
(FLOOKUP(globals u1)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u1)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u1)go_key=Some(ValWord(n2w 0)))).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- (* done: epilogue, then exit or pop *)
pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step )as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(seq_cases _ _ _ _ _ B2)as H;destruct H as[(r' & Er & Sk)|(y1' & Sk & B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn [evaluate_body] in Sk;injection Sk as <-.
assert(Rb2:reached root start(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop))y1)
by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop))y1)
by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(seq_cases _ _ _ _ _ B3)as H;destruct H as[(r' & Er & _)|(y2 & A2 & B4)];[discriminate Er|].
assert(Re:reached root start rf_epilogue y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(frag_inv _ _ _ None Re Rea ltac:(vm_compute;reflexivity)Fe De Xe Se Le(call_direct _ _ None None eq_refl(fun _ _=>eq_refl))Iy1 A2 Logic.I)as Iy2.
pose proof(keeps_local_sound go_key(rf_epilogue,y1)eq_refl None y2 A2(or_introl eq_refl))as Gy2.
assert(Rx:reached root start(If rf_exit_guard rf_exit rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec & ev & P2 & O2).
pose proof P2 as(Ev2 & Cc2 & Ch2 & B0 & _).
rewrite evaluate_eqn in B4;cbn [evaluate_body] in B4.
destruct(eval y2 rf_exit_guard)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ rf_exit rf_pop _ _ G2)as Step2.
unfold rf_exit_guard in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k & z0 & Lk & Z0 & Wv).
cbn [eval] in Z0;injection Z0 as <-.
destruct(load_scalar_word _ _ _ _(global_increment_eval y2 _ _ (n2w 16) Cc2)Lk)as(k' & Ek & Kc);injection Ek as <-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+ right.
assert(K0:gas_cell y2 rec 16=panSem.Word(n2w 0)).
{ cbn [word_cmp] in Wv;destruct(bool_decide(k=n2w 0))eqn:Cmp.
- apply bool_decide_spec in Cmp;subst k;unfold gas_cell;rewrite Kc;reflexivity.
- subst w2.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Z2;discriminate Z2. }

exact(exit_branch y2 u1 rec ev P2 K0 B4).
+ left.
pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2 )as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(framed_base_kind y2 base base ev(marked_framed y2 base base ev Ch2))as K16.
unfold gas_cell in K16;rewrite Kc in K16;injection K16 as ->.
cbn [word_cmp] in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
split;[exact(pop_branch y2 u1 rec ev Rp Rpa P2 O2 NB B4)|].
rewrite(keeps_local_sound go_key(rf_pop,y2)ltac:(vm_compute;reflexivity)None u1 B4(or_introl eq_refl));exact Gy2.
- left;rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;injection B2 as <-;split;[exact Iy1|reflexivity]. }
destruct Fin as[(Iu & Gu)|(Ev & Cc & Gu)].
- left;split;[refine(frame_inv_same base oev ocont u1 _ _ _ Iu);reflexivity|].
cbn [set_locals locals];destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Eq|_];[discriminate Eq|]);rewrite Gu,Gy1;exact Go1.
- right;cbn [set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Eq|_];[discriminate Eq|exact Gu]).
Qed.
(* The loop: from a placed frame with go <> 0, a normally ending run_frames loop restores the
   outer ev and cur_cont saved in the base record. *)


End Loop.
End Qz1012.

Module Qz1013.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 LowCells.
Import Parameters.
Import alignment.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.


Import Qzf02 Qzefe Qz468 Qz46c Qzfb9.
Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(returned_decl_shape _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok)(low:word 64->Prop) root(start s t:state 64 F) base oev ocont rec ev ret:
(forall a,low a ->w2n a<scratchStart) ->residual_low low root start ->
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_finish_child)s ->mapped s ->
marked_placement s base oev ocont rec ev ->rec<>base ->scratch_order(w2n rec)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists prev parent,marked_placement t base oev ocont prev parent /\scratch_order(w2n prev)(globals t) /\w2n ev+280<=w2n prev /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(x & Gx & Sx);pose proof(reached_global_shape root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(record_load st rec0 0 v3 parent ltac:(hw) V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(record_load st rec0 16 v4 kind ltac:(hw) V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(record_load st rec0 48 v7 m48 ltac:(hw) V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(record_load st rec0 56 v8 m56 ltac:(hw) V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,marked_placement u11 base oev ocont prev parent /\scratch_order(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev /\low_kept low u11 s).
{ destruct Final as(pr & pa & Pl & Ord & Rest);exists pr,pa;rewrite Gend.
split;[exact(placement_same_marked _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:scratch_order(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=guest_table)by exact C.
assert(Pw:marked_placement w base oev ocont rec0 ev0)by exact(placement_same_marked s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:has_word w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:has_word w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:has_word w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:has_word w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->marked_cells rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold marked_cells,stack_cells;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(fin_pre,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_pre,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(finish_pop_ev,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_ev,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(finish_pop_cont,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_cont,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(fin_post,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_post,a)Nq _ _ Bad x eq_refl)).
(* the pre-pop block *)
pose proof(seq_return_after fin_pre _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1 & A1 & E12).
assert(Rpre:reached root start fin_pre w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr fin_pre w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(marked_prog_placement fin_pre w w y1 fin_pre None base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw
(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1 & Keep1).
pose proof(frag_low low LowH root start w y1 fin_pre None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:has_word y1(strlit "rec")rec0)by(unfold has_word;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:has_word y1(strlit "parent")parent)by(unfold has_word;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:has_word y1(strlit "child_mark")m48)by(unfold has_word;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:has_word y1(strlit "child_mem_mark")m56)by(unfold has_word;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:gas_cell y1 rec0 0=panSem.Word parent)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:gas_cell y1 rec0 16=panSem.Word kind)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:gas_cell y1 rec0 48=panSem.Word m48)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:gas_cell y1 rec0 56=panSem.Word m56)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
(* the pop *)
pose proof(seq_return_after finish_pop_ev _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2 & A2 & E13).
pose proof(seq_return_after finish_pop_cont _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3 & A3 & E14).
destruct(marked_finish_pop y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)
as(prev' & m48' & m56' & P3 & Gap' & G48' & G56' & L1' & L2' & L3' & Mem3).
rewrite G48 in G48';injection G48' as <-;rewrite G56 in G56';injection G56' as <-.
assert(Ry3:reached root start(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(global_assign_effect _ _ _ _ A2)as Hd17;destruct Hd17 as(e2 & _ & Y2);pose proof(global_assign_effect _ _ _ _ A3)as Hd18;destruct Hd18 as(e3 & _ & Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:scratch_order(w2n prev')(globals y3)).
{ destruct(cap_run fin_pre w y1(w2n rec0)None Cw SXp SLp fin_pre_direct ZOw A1 I)as(zfp & zsp & ZF1 & ZS1 & ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
(* the post-pop block *)
pose proof(seq_return_after fin_post _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4 & A4 & E15).
assert(Rpost:reached root start fin_post y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr fin_post y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(marked_prog_placement fin_post y3 y3 y4 fin_post None base oev ocont prev' parent(path_code _ _ C0 _ _ Rpost)(reached_checked root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3
(ResF fin_post y3 prev' RrPost Fq SXq SLq fin_post_direct(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4 & _).
pose proof(frag_low low LowH root start y3 y4 fin_post None base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
assert(Hcm4:has_word y4(strlit "child_mark")m48).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Km' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:has_word y4(strlit "child_mem_mark")m56).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Kmm' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(path_code _ _ C0 _ _ Ry4)as Cy4.
(* scratch_release(child_mark): sp := m48 *)
pose proof E15 as E15'.
pose proof(call_then_return _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1 & pc1 & ls1 & sh1 & val1 & z1 & Ar1 & Lr1 & Cr1 & E16).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn [extra.OPT_MMAP eval] in Ar1;unfold has_word in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as <-.
rewrite Cy4 in Lr1;pose proof(release_result pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1 & Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)y5)
by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(path_code _ _ C0 _ _ Ry5)as Cy5.
(* frame_mem_release(child_mem_mark): fp := m56 *)
pose proof E16 as E16'.
pose proof(call_then_return _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2 & pc2 & ls2 & sh2 & val2 & z2 & Ar2 & Lr2 & Cr2 & E17).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn [extra.OPT_MMAP eval] in Ar2;rewrite Y5 in Ar2;cbn [set_locals locals] in Ar2;unfold has_word in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as <-.
rewrite Cy5 in Lr2;pose proof(frame_release_result pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2 & Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start fin_tail y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr fin_tail y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:scratch_order(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn [set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:marked_placement y6 base oev ocont prev' parent).
{ apply(marked_placement_keep y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn [set_locals memory];rewrite Mz2,Y5;cbn [set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn [set_locals globals];rewrite Gz2,Y5;cbn [set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn [set_locals globals];rewrite Gz2,Y5;cbn [set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
(* pc_add and the return *)
pose proof(marked_prog_placement fin_tail y6 y6 _ fin_tail _ base oev ocont prev' parent(path_code _ _ C0 _ _ Ry6)(reached_checked root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6
(ResF fin_tail y6 prev' RrY6 Ft SXt SLt fin_tail_direct(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend & _).
pose proof(frag_low low LowH root start y6 _ fin_tail _ base oev ocont prev' parent C0 Qr Ry6 Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6 ResL E17)as Lw6.
rewrite Tail in E17.
pose proof(call_then_return _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3 & pc3 & ls3 & sh3 & val3 & z3 & Ar3 & Lr3 & Cr3 & E18).
pose proof(path_code _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn [extra.OPT_MMAP eval] in Ar3;injection Ar3 as <-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(routine_keeps_global_sound _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn [evaluate_body eval] in E18;destruct(_<=?_)in E18;[injection E18 as _ <-|discriminate E18].
exists prev',parent;split;[|split;[|split;[exact Gap'|]]].
- refine(placement_same_marked _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn [globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn [set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
- intros a La;etransitivity;[exact(Lw6 a La)|].
rewrite Y6;cbn [set_locals memory];rewrite Mz2,Y5;cbn [set_locals memory];rewrite Mz1,(Lw4 a La),Mem3,(Lw1 a La),Mw;reflexivity.
Qed.
End Qz1013.

Module Qz1014.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b LowCells.
Import Parameters.
Import alignment.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.
Import Qzf02 Qzefe Qz468 Qz46c Qzfb9.


Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(decl_exn _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok)(low:word 64->Prop) root(start s t:state 64 F) base oev ocont rec ev x:
(forall a,low a ->w2n a<scratchStart) ->residual_low low root start ->
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_finish_child)s ->mapped s ->
marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->rec<>base ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->
exists rec' ev',marked_placement t base oev ocont rec' ev' /\scratch_order(w2n rec')(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(y & Gy & Sy);pose proof(reached_global_shape root start p w _ _ P Gy)as Hg;destruct Hg as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(record_load st rec0 0 v3 parent ltac:(hw) V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(record_load st rec0 16 v4 kind ltac:(hw) V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,marked_placement u11 base oev ocont pr pa /\scratch_order(w2n pr)(globals u11) /\low_kept low u11 s).
{ destruct Final as(pr & pa & Pl & Rest);exists pr,pa;rewrite Gend.
split;[exact(placement_same_marked _ _ _ _ _ _ _ Mend Gend Pl)|].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=guest_table)by exact C.
assert(Pw:marked_placement w base oev ocont rec0 ev0)by exact(placement_same_marked s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:scratch_order(w2n rec0)(globals w))by exact Order.
assert(Wrec:has_word w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:has_word w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->marked_cells rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold marked_cells,stack_cells;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start fin_pre w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr fin_pre w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',marked_placement u11 base oev ocont rec' ev' /\scratch_order(w2n rec')(globals u11) /\low_kept low u11 w).
{ pose proof(seq_cases _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' & Er & A1)|(y1 & A1 & E12)].
- injection Er as <-.
pose proof(marked_prog_placement fin_pre w w u11 fin_pre _ base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & _).
pose proof(frag_low low LowH root start w u11 fin_pre _ base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw.
exists rec0,ev0;split;[exact P1|split;[exact(cap_run fin_pre w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)|exact Lw]].
- pose proof(marked_prog_placement fin_pre w w y1 fin_pre None base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & Keep1).
pose proof(frag_low low LowH root start w y1 fin_pre None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
pose proof(cap_run fin_pre w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:has_word y1(strlit "rec")rec0)by(unfold has_word;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:has_word y1(strlit "parent")parent)by(unfold has_word;rewrite(Lk _ Kp);exact Wpar).
assert(G0:gas_cell y1 rec0 0=panSem.Word parent)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:gas_cell y1 rec0 16=panSem.Word kind)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(seq_cases _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' & Er & A2)|(y2 & A2 & E13)].
{ exfalso;injection Er as <-.
assert(Cy1:code y1=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(evm_free_sound(finish_pop_ev,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(seq_cases _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' & Er & A3)|(y3 & A3 & E14)].
{ exfalso;injection Er as <-.
assert(Cy2:code y2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(evm_free_sound(finish_pop_cont,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(marked_finish_pop y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' & m48' & m56' & P3 & Gap' & _ & _ & _ & _ & _ & _).
pose proof(global_assign_effect _ _ _ _ A2)as Hy2;destruct Hy2 as(e2 & _ & Y2).
pose proof(global_assign_effect _ _ _ _ A3)as Hy3;destruct Hy3 as(e3 & _ & Y3).
assert(O3:scratch_order(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(frame_record_room ev0 Rd);lia|].
destruct O1 as(fp & sp & Fo1 & So1 & Oo);exists fp,sp;rewrite Y3,Y2;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start fin_post y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr fin_post y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=guest_table)by exact(path_code _ _ C0 _ _ Ry3).
pose proof(seq_cases _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' & Er & A4)|(y4 & A4 & E15)].
+ injection Er as <-.
pose proof(marked_prog_placement fin_post y3 y3 u11 fin_post _ base oev ocont prev' parent Cy3(reached_checked root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF fin_post y3 prev' RrPost Fq SXq SLq fin_post_direct(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4 & _).
pose proof(frag_low low LowH root start y3 u11 fin_post _ base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
exists prev',parent;split;[exact P4|split;[exact(cap_run fin_post y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)|]].
intros a La;rewrite(Lw4 a La),Y3,Y2;exact(Lw1 a La).
+ exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(evm_free_sound(_,y4)(path_code _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' & ev' & Pf & Of & Lf).
exists rec',ev';split;[refine(placement_same_marked u11 _ _ _ _ _ _ _ _ Pf);reflexivity|split;[exact Of|]].
intros a La;exact(eq_trans(Lf a La)(f_equal(fun m=>m a)Mw)).
Qed.
End Qz1014.

Module Qz1015.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 LowCells Qzddd Qzaf Qz869 Qz769 Qzecf Qzed.
Import Parameters.
Import alignment.
Import Qz4ae.
Import Qzf02 Qzf03 Qzfb8.
Theorem marked_start_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok)(low:word 64->Prop) root(start s t:state 64 F) msg kind ret base oev ocont rec0 ev0 m48 m56:
(forall a,low a ->w2n a<scratchStart) ->residual_low low root start ->
(forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp) ->
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_start_child)s ->
mapped s ->has_word s(strlit "cm")msg ->has_word s(strlit "kind")kind ->kind<>n2w 0 ->empty_word s ->
scalar_locals s resume_args ->has_word s(strlit "child_mark")m48 ->has_word s(strlit "child_mem_mark")m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->
marked_placement s base oev ocont rec0 ev0 ->scratch_order(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->
w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),w2n child+280<=w2n rec0 /\marked_placement t base oev ocont rec child /\scratch_order(w2n rec)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL Arena C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map) as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & Fa & Da & Xa & La).
destruct frame_start_fragment as(Fs & Ds & Xs & Xmp).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(x & Gx & Sx);destruct(reached_global_shape root start p w _ _ P Gx)as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & endst & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set (s0:=st) in Body end.
destruct(seq_return_after child_prelude _ s0 endst ret
(fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) Body) as(u & Prefix & Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::resume_args) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn [resume_args List.map List.In] in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with |-context[FLOOKUP(locals u)?key]=>rewrite(framed_sound key child_prelude eq_refl _ _ _ Prefix Logic.I) end;
unfold s0;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:has_word u(strlit "cm")msg /\has_word u(strlit "kind")kind).
{ split;unfold has_word;rewrite Keep_u by(cbn;auto);assumption. }
destruct(after_raise_guard _ _ _ _ _ _ _ Guard) as(G & Skip).
assert(Rs0:reached root start(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(function_body guestFn_start_child)s(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start child_prelude s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr child_prelude s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Skip.
destruct(call_then_return _ _ _ _ _ _ Skip) as(args & pc & ls & sh & value & opened & A & L & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call) as Normal.
assert(Ru:exists q,reached root start(Seq q after_open)u /\reached(function_body guestFn_start_child)s(Seq q after_open)u /\Rr(Seq q after_open)u /\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo & Ru & RuL & RuR & Nq).
assert(Rentry:reached root start after_open(set_locals(locals u)opened))
by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr after_open(set_locals(locals u)opened))
by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn [eval extra.OPT_MMAP] in A;rewrite(proj1 U),(proj2 U) in A;injection A as <-.
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),frame_open_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st) in Call end.
(* prelude *)
assert(P0:marked_placement s0 base oev ocont rec0 ev0)by exact(placement_same_marked s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:scratch_order(w2n rec0)(globals s0))by(unfold s0;cbn [set_locals globals];exact Order).
assert(C1:code s0=guest_table)by(unfold s0;cbn [set_locals code];exact C).
destruct(marked_prog_placement child_prelude s0 s0 u child_prelude None base oev ocont rec0 ev0 C1(reached_checked root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0
(ResF child_prelude s0 rec0 RrP Fp Xp Lp prelude_direct(proj1(proj2 P0))O0)Prefix)as(Pu & _).
pose proof(cap_run child_prelude s0 u(w2n rec0)None C1 Xp Lp prelude_direct O0 Prefix I)as Su.
pose proof(frag_low low LowH root start s0 u child_prelude None base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL Prefix)as Lpre.
(* frame_open *)
assert(Om0:scratch_order(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn [set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(cap_run child_prelude s0 u(w2n msg)None C1 Xp Lp prelude_direct Om0 Prefix I)as(fp & sp & Fpu & Spu & Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))
by exact(run_keeps_key(strlit "frame_mem_ptr")fp_allow fp_closed(child_prelude,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn [set_var set_locals globals] in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(gas_cell u msg 120)as[len]eqn:Len;destruct(gas_cell u msg 40)as[gas]eqn:Gas;destruct(gas_cell u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' & sp' & Fg & Sg & O');rewrite Fpu in Fg;injection Fg as <-;rewrite Spu in Sg;injection Sg as <-.
assert(K:has_word frame(strlit "kind")kind /\has_word frame(strlit "msg")msg) by(split;unfold has_word;change(FLOOKUP ((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) || change(FLOOKUP ((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU & _).
pose proof(returned_frame_open_length frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:empty_word frame).
{ destruct Ew as(w & Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(run_keeps_key(strlit "evm_empty")empty_allow empty_closed(child_prelude,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(marked_push frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu))
(placement_same_marked u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)
Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)
as(child & rec & -> & Gap & Below & Record & Evt & Rt & N0 & N8 & N16 & Tail & B0 & B8).
destruct(Arena _ _ Ru)as(hp & fpa & spa & Ap & Oa).
assert(Ap':arena_pointers frame hp fpa spa)by exact Ap.
pose proof(opening_heap_frame frame opened ev0 kind msg hp fpa spa _(conj(proj1 Mu)(proj2 Mu))Ewu Ap' Oa
ltac:(destruct Ap as(_ & Fa9 & Sa9);rewrite Fpu in Fa9;injection Fa9 as <-;rewrite Spu in Sa9;injection Sa9 as <-;exact Place)Room
ltac:(unfold load_table;change(memory frame(msg+n2w 120)%w)with(gas_cell u msg 120);rewrite Len;exact Fit)
(proj1 Pu)(ex_intro _ rec0(proj1(proj2 Pu)))(proj1 K)(proj2 K)Call)as Hopen.
destruct Hopen as(_ & Lopen & _).
destruct(frame_open_record_order frame opened _ (proj1 Mu) Call)as(_ & (rec' & Rc & So)).
rewrite Rt in Rc;injection Rc as <-.
(* resume stores and frame_start *)
set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=guest_table).
{ change(code opened=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:scalar_locals entry(strlit "csnap"::resume_args)).
{ intros k[<-|In].
- pose proof(shape_checked_sound (strlit "csnap") child_prelude eq_refl s0 u None Prefix Logic.I) as Shape.
unfold slot_shape,s0 in Shape;cbn [set_var set_locals locals] in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map (@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One) in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap")) as[[[w]|fs|ty fs]|] eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w & W);exists w;unfold has_word;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)
as(entry2 & final & out & At2r & Me2 & Ge2 & F48 & F56 & F0 & Upper & Body2 & End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,marked_cells rec0 ev0 a \/w2n rec0<=w2n a ->~Qzf02.resume_record_cells rec a).
{ intros a Where(off & Off & ->).
unfold marked_cells,stack_cells in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(framed_top opened base rec0 ev0(marked_framed opened base rec0 ev0 Tail))as(Bt & _).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(marked_keep opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(marked_framed opened base rec0 ev0 Tail)as Fc.
rewrite(base_offset opened base rec0 ev0 k Fc ltac:(lia));destruct(framed_base_above opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(framed_top opened base rec0 ev0 Fc);lia. }
assert(P2:marked_placement entry2 base oev ocont rec child).
{ split;[rewrite Ge2;exact Evt|split;[rewrite Ge2;exact Rt|split]].
- apply(marked_link entry2 base rec child ev0 rec0 kind m48 m56 Below Record).
+ rewrite F0 by auto;exact N0.
+ rewrite F0 by auto;exact N8.
+ rewrite F0 by auto;exact N16.
+ exact Nz.
+ apply F48;unfold has_word;change(FLOOKUP(locals u)(strlit "child_mark")=Some(ValWord m48));rewrite Keep_u by(cbn;tauto);exact M48.
+ apply F56;unfold has_word;change(FLOOKUP(locals u)(strlit "child_mem_mark")=Some(ValWord m56));rewrite Keep_u by(cbn;tauto);exact M56.
+ exact L1.
+ exact L2.
+ exact L3.
+ lia.
+ exact Tail2.
- split;unfold gas_cell;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF & LvF).
destruct(marked_prog_placement(function_body guestFn_frame_start)entry2 entry2 final(function_body guestFn_frame_start)_ base oev ocont rec child(proj1 Me2)
(reached_checked root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2
(ResF _ entry2 rec At2r Fs XsF LvF frame_start_direct ltac:(rewrite Ge2;exact Rt) ltac:(rewrite Ge2;exact So))Body2)as(Pf & _).
pose proof(frag_low low LowH root start entry2 final(function_body guestFn_frame_start)_ base oev ocont rec child C0 Qr At2 Fs Ds Xs
(GlR _ _ At2)(EsR _ _ At2)P2 ResL Body2)as Lstart.
assert(RecLow:scratchStart<=w2n rec).
{ pose proof(open_preserves_arenas frame opened _(conj(proj1 Mu)(proj2 Mu))(ex_intro _ hp(ex_intro _ fpa(ex_intro _ spa(conj Ap' Oa))))Call I)as Ga.
destruct Ga as(h2 & f2 & s2 & (H2 & F2 & S2) & O2).
destruct So as(f3 & s3 & F3 & S3 & O3);rewrite F2 in F3;injection F3 as <-.
unfold ordered_arenas in O2;lia. }
pose proof(cap_run after_open entry endst(w2n rec)_ Ce Xa La after_open_direct So Rest I)as Send.
injection End2 as Mend Gend.
assert(Lall:low_kept low endst s).
{ intros a Lw;pose proof(LowH a Lw)as Ha.
rewrite Mend,(Lstart a Lw),Upper.
- change(memory opened a=memory s a);rewrite(Lopen a Ha);exact(Lpre a Lw).
- intros(off & Off & Ea);subst a;rewrite(cell_offset rec child off Record Below ltac:(lia))in Ha;lia. }
exists child,rec;split;[lia|split;[|split;[exact Send|exact Lall]]].
exact(placement_same_marked endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl
(placement_same_marked final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End Qz1015.

Module Qz1016.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 LowCells.
Import Parameters.
Import alignment.
Import Qzf02 Qzefe Qz468 Qz46c.


Theorem marked_start_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok)(low:word 64->Prop) root(start s t:state 64 F) x base oev ocont rec0 ev0:
(forall a,low a ->w2n a<scratchStart) ->residual_low low root start ->
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_start_child)s ->mapped s ->
marked_placement s base oev ocont rec0 ev0 ->scratch_order(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->
marked_placement t base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & _).
destruct frame_start_fragment as(_ & _ & _ & Xmp).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(y & Gy & Sy);destruct(reached_global_shape root start p w _ _ P Gy)as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s |+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start child_prelude s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr child_prelude s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:marked_placement s0 base oev ocont rec0 ev0)by exact(placement_same_marked s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=guest_table)by exact C.
assert(Inv:forall u r,evaluate(child_prelude,s0)=(r,u) ->heap_resumes r ->
marked_placement u base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals u) /\low_kept low u s).
{ intros u1 r A Hr;split;[exact(proj1(marked_prog_placement child_prelude s0 s0 u1 child_prelude r base oev ocont rec0 ev0 C1(reached_checked root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF child_prelude s0 rec0 RrP Fp Xp Lp prelude_direct(proj1(proj2 P0))Order)A))|].
split;[exact(cap_run child_prelude s0 u1(w2n rec0)r C1 Xp Lp prelude_direct Order A Hr)|].
exact(frag_low low LowH root start s0 u1 child_prelude r base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL A). }
assert(Fin:marked_placement u base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals u) /\low_kept low u s).
{ destruct(seq_cases _ _ _ _ _ B)as[(r' & Er & A)|(u1 & A & B2)].
- injection Er as <-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1 & O1 & Lw1).
destruct(seq_cases _ _ _ _ _ B2)as[(r' & _ & G)|(u2 & G & B3)].
+ destruct(guard_effect _ _ _ _ _ _ G)as(Mg & Gg).
split;[exact(placement_same_marked u1 u _ _ _ _ _ Mg Gg P1)|split;[unfold scratch_order in *;rewrite Gg;exact O1|intros a La';rewrite Mg;exact(Lw1 a La')]].
+ exfalso;destruct(guard_effect _ _ _ _ _ _ G)as(Mg & Gg).
assert(Cu2:code u2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(seq_cases _ _ _ _ _ B3)as[(r' & _ & Sk)|(u3 & Sk & B4)].
* rewrite evaluate_eqn in Sk;discriminate Sk.
* rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(seq_cases _ _ _ _ _ B4)as[(r' & Eq & Op)|(u4 & Op & Af)].
-- injection Eq as <-.
exact(evm_free_sound(sc_open,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(after_open_quiet u4 u x Cu4 Af). }
destruct Fin as(Pu & Ou & Lu);split;[refine(placement_same_marked u _ _ _ _ _ _ _ _ Pu);reflexivity|split;[exact Ou|exact Lu]].
Qed.
End Qz1016.

Module Qz1017.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 Qz30f Qz1011 LowCells Qz1015 Qz1016 Qzaf Qz255 Qz100c Qz37f Qze07 Qz953 Qzf09 Qz100d Qz100f Qz1010.
Import list.
Import alist.
Import Parameters.
Import alignment.
(* The dispatch class keeps the low cells: every continuing run from frame_inv leaves them
   unchanged. Intermediate frame invariants come from disp_run. *)
Import Qzfea Qzf02 Qz469 Qzf09 Qz100d Qz248.
Section DispLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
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
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Definition dinv:=frame_inv(F:=F)base oev ocont.
Lemma neutral_callee_low p(s:state 64 F) f args pc ls rt o u:reached root start p s ->calls_here p f args ->
neutral_call_ok f args=true ->entry_call s f args pc ls rt ->dinv s ->
residual_low low pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->low_kept low u s.
Proof.
intros At Here Ok Entry(rec & ev & P & O)ResLC Run.
pose proof(path_code _ _ C0 _ _ At)as Cs.
unfold neutral_call_ok in Ok;apply Bool.andb_true_iff in Ok as(Xc & Lc).
assert(N:neutral f=true)by(cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
destruct neutral_frame_globals as(Gev & Gcc).
pose proof(call_lift root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:frame_neutral pc=true).
{ unfold frame_neutral;rewrite(allowed_callee(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);
exact(allowed_callee(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs & _ & L & _).
pose proof(proj2(entry_good_locals size_good guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(excluded_body mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
exact(frag_low low LowH pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR root start C0 Dr Gs _ _ Rb)(EsR root start Es _ _ Rb)
(placement_same_marked s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResLC Run).
Qed.
Lemma fragment_low_fam p(s:state 64 F):reached_av W root start p s ->code s=guest_table ->
excludes_site(w_call cm_w)cm_allowed p=true ->residual_low low p s.
Proof.
intros Ap C Xb.
apply(family_residual_low W low p s(residual_low_av_at W low root start _ _ ResLA Ap)).
intros body e'(p' & s' & g & args' & ls' & rt' & Ap' & Wg & Here' & Entry' & ->) a La.
assert(Ncm:cm_w g=false).
{ pose proof(excluded_reach _ _ cm_table _ _ p' s' C Xb(av_reached _ _ _ _ _ Ap'))as Off.
destruct p';cbn [calls_here] in Here';try contradiction;destruct Here' as[-> _];cbn [w_call] in Off;exact Off. }
exact(LSum p' s' g args' body ls' rt'(av_trans W root start _ _ p' s' Ap Ap')Wg Ncm Here' Entry' a La).
Qed.
Lemma callee_low_fam p(s:state 64 F) f args pc ls rt:reached_av W root start p s ->code s=guest_table ->calls_here p f args ->
entry_call s f args pc ls rt ->cm_allowed f=true ->W f=false ->residual_low low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry Al Wf.
assert(Edge:child_run p s pc(set_locals ls(dec_clock s))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(fragment_low_fam _ _(av_step_call W root start _ _ _ _ _ _ Aa Edge Here Wf)C(excluded_body _ _ cm_table _ _ _ _ _ _ C Entry Al)).
Qed.
Lemma w_call_low p(s:state 64 F) f args pc ls rt:reached_av W root start p s ->W f=true ->cm_w f=false ->calls_here p f args ->
entry_call s f args pc ls rt ->residual_low low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa Wf Ncm Here Entry.
assert(S:forall a,low a ->table_writes_separate pc(set_locals ls(dec_clock s))a)by(intros a La;exact(LSum p s f args pc ls rt Aa Wf Ncm Here Entry a La)).
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(S a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(S a La)_ _ _ _ R D).
Qed.
Lemma callee_low_any p(s:state 64 F) f args pc ls rt:reached_av W root start p s ->code s=guest_table ->calls_here p f args ->
entry_call s f args pc ls rt ->neutral f=true ->cm_w f=false ->residual_low low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry N Ncm;destruct(W f)eqn:Wf;[exact(w_call_low p s f args pc ls rt Aa Wf Ncm Here Entry)|].
exact(callee_low_fam p s f args pc ls rt Aa C Here Entry(neutral_cm_allowed f N Ncm)Wf).
Qed.

Lemma cm_residual_low(st:state 64 F) args q ls rt c fv:code st=guest_table ->entry_call st(strlit "child_message")args q ls rt ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->
w2n fv<=w2n c ->scratchStart<=w2n fv ->residual_low low q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Lo.
assert(Sum:forall a,low a ->table_writes_separate q(set_locals ls(dec_clock st))a).
{ intros a La;apply(child_message_summary st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|left]]].
pose proof(LowH8 a La);lia. }
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(Sum a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(Sum a La)_ _ _ _ R D).
Qed.
Lemma callee_frame_inv p(st:state 64 F) f l pc ls rt o u:reached root start p st ->reached_av W root start p st ->calls_here p f l ->entry_call st f l pc ls rt ->
(disp_fn f=true \/neutral_call_ok f l=true) ->cm_w f=false ->dinv st ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->dinv u.
Proof.
intros At Aa Here Entry Which Ncm I Run Out;pose proof(path_code _ _ C0 _ _ At)as Cs.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(frame_inv_same base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(disp_callee st f l pc ls rt Cs Entry Dp)as Kb.
pose proof(call_lift root start st p f l pc ls rt At Here Entry)as Lift.
assert(Aav:reached_av W root start pc(set_locals ls(dec_clock st))).
{ apply(av_child _ _ _ _ _ _ _ Aa);[destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]|exact(no_enter_at W _ _ _ _ _ _ Here(Wd f Dp))]. }
refine(disp_run root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(pc,_)Off(Lift _ _(reached_root _ _))Aav Kb Ie Logic.I o u Run _).
destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:residual_marked pc(set_locals ls(dec_clock st))).
{ destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(w_call_marked W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & Lc).
exact(callee_marked_tr W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(plain_direct f l)Cc O). }
exact(neutral_callee_inv root start base oev ocont C0 Dr Gs Es p st f l pc ls rt o u At Here Nc Entry I ResC Run Out).
Qed.
Lemma low_trans(s u t:state 64 F):low_kept low t u ->low_kept low u s ->low_kept low t s.
Proof. intros A B a La;rewrite(A a La);exact(B a La). Qed.
Ltac lsame:=intros ? ?;reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v & D)|(v & D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Ltac dcall_pre E Cn A L Ck Entry:=
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as <- _;noc Cn];
destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as <- _;noc Cn];
destruct(clock _=?0)eqn:Ck;[injection E as <- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
(* The tail start_child call of a launch suffix keeps the low cells. *)
Lemma start_tail_low(st:state 64 F) args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->
reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->
dinv st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) ->
(o=None \/continues o) ->low_kept low u st.
Proof.
intros At Aa La I(rec0 & c & v & m & Lf) E Out.
pose proof(path_code _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as <- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(start_child_entry st args b ls rt Cs Entry)as(-> & a & k' & c' & d & x & f & g & h & A' & Cm & Kd & M48 & M56 & Sc).
destruct(launch_args_shape args La)as(k & a4 & a5 & a6 & a7 & Nz & ->).
destruct(mmap_four _ _ _ _ _ _ _ _ _ _ _ A')as(E0 & E1 & E2 & E3);cbn [eval] in E0,E1,E2,E3.
destruct Lf as(Hc & Hv & Hm & Cc0 & Sp & Fp & L1 & L1' & L2).
unfold has_word in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as <-;injection E1 as <-;injection E2 as <-;injection E3 as <-.
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & _);rewrite Cc0 in Cc;injection Cc as <-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))
as(Me & Ew & L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(call_lift root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(entry_good_locals size_good guest_sizes_good st _ vs _ ls rt Cs L)as(Gse & Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR root start Es _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))q w /\reached_av W root start q w).
assert(ClS:reach_closed RrS fs_ok)by(apply av_closed;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(function_body guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(av_step_call W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->frame_neutral q=true ->excludes_site sp_unsafe neutral q=true ->check_live false q=true ->directly_safe q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->scratch_order(w2n rc)(globals w) ->residual_marked q w)
by(intros zq zw zr ZH;exact(fragment_marked W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(callee_low_fam _ st _ _ _ ls rt Aa Cs(conj eq_refl eq_refl)Entry(proj2 neutral_cm)Wsc)as ResLC.
assert(ArenaC:forall q w,reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))(Seq q after_open)w ->
exists hp fp sp,arena_pointers w hp fp sp /\ordered_arenas hp fp sp)by(intros q w Rw;exact(Arena q w(reached_trans _ _ _ _ _ _ Rb Rw))).
destruct(evaluate(function_body guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;noc2 Out|];injection E as <- <-.
destruct(marked_start_child_low_R RrS ClS low(function_body guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v LowH ResLC ArenaC Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3
(placement_same_marked st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child & recn & _ & _ & _ & Lw).
exact Lw.
- injection E as <- <-;destruct Out as[D|[D|[(w & D)|(w & D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_low_R RrS ClS low(function_body guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev LowH ResLC Cs Qs Ds Gse Ese SubS R0S Me
(placement_same_marked st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(_ & _ & Lw).
exact Lw.
Qed.
Theorem disp_low(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->dinv(snd x) ->phase_ok ph(snd x) ->
forall r t,evaluate x=(r,t) ->continues r ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(path_code _ _ C0 _ _ At)as Cs.
assert(DR:forall ph' q u,reached root start q u ->reached_av W root start q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->dinv v)
by(intros ph' q u Rq Raq Kq Iu Pu rr v Ev Cv;exact(disp_run root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(q,u)ph' Rq Raq Kq Iu Pu rr v Ev Cv)).
assert(Desc:forall ph' q u,child_run p st q u ->~enters_family W p st q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->low_kept low v u).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(child_decreases _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
assert(Callee:forall f l pc ls rt o u,calls_here p f l ->entry_call st f l pc ls rt ->
(disp_fn f=true \/neutral_call_ok f l=true) ->cm_w f=false ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->low_kept low u st).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(frame_inv_same base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(disp_callee st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(no_enter_at W _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
exact(neutral_callee_low p st f l pc ls rt o u At Here Nc Entry I(callee_low_any p st f l pc ls rt Aa Cs Here Entry N Ncm)Run). }
destruct ph.
- destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn [disp_ok] in K;try discriminate K.
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as _ <-;lsame.
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
exact(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply no_enter_nc;intros ? ? H;exact H) K ltac:(refine(frame_inv_same base oev ocont st _ _ _ I);reflexivity)Logic.I _ _ B Cn).
+ destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as <- <-;[lsame|noc Cn].
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as <- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as <- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _ <-|injection E as <- _;noc Cn].
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(framed_top st base rec ev(marked_framed st base rec ev Chain))as(B & R).
destruct(frame_record_room ev R)as(_ & Lo).
intros a La;cbn [memory set_memory];refine(misses_words_sound a _ _ _ _ _ _ Sm).
destruct(full_site ea eb)eqn:G.
* assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in *;lia).
exact(marked_full_site_misses st ea eb rec ev dst val a(GlR root start C0 Dr Gs _ _ At)(EsR root start Es _ _ At)G Ev R B D Vv(or_introl Bl)).
* apply Bool.negb_true_iff in K.
exact(proj1 ResLA ea eb st dst val Aa G K D Vv a La).
+ apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
* injection E as <- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ L Cn).
* pose proof(DR Off _ _(reached_child _ _ _ _ _ _ At(seq_left_run p1 p2 st))(av_child _ _ _ _ _ _ _ Aa(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H))K1 I Logic.I _ _ L(or_introl eq_refl))as Iu.
exact(low_trans _ _ _(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply no_enter_nc;intros ? ? H;exact H) K2 Iu Logic.I _ _ E Cn)(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ L(or_introl eq_refl))).
+ apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply no_enter_nc;intros ? ? H;exact H) K2 I Logic.I _ _ E Cn)].
+ destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K & Kh);apply Bool.andb_true_iff in K as(K & Which);apply Bool.andb_true_iff in K as(K & Ncm);apply Bool.andb_true_iff in K as(Dl & _);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:disp_fn f=true \/neutral_call_ok f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
* destruct(negb _)eqn:Sh in E;[injection E as <- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Lu.
destruct d as[[[] xx]|];cbn [dst_local] in Dl;try discriminate Dl.
-- destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[exact Lu|noc Cn].
-- injection E as <- <-;exact Lu.
* destruct h as[[label[binding hb]]|].
-- destruct(bool_decide(tag=label))eqn:Tag.
++ apply bool_decide_spec in Tag;subst label.
cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & Khb);apply bool_decide_spec in Te;subst tag.
destruct(FLOOKUP(eshapes st)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;noc Cn].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;noc Cn].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ exn eq_refl)))as Lu.
pose proof(callee_frame_inv _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(low_trans _ _ _(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply no_enter_handler) Khb ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ E Cn)Lu).
++ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & _);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))).
+ dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
* apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Sh1 & Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
pose proof(callee_frame_inv _ st _ [] b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(nullary_mark_read st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu & Sp).
destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct O as(fp & sp & Fg & Sg & _ & Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold has_word;cbn [set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(low_trans _ _ _(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont) Kq ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Ph1 _ _ Tail Cn)Lu).
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_intror(ex_intro _ v eq_refl))).
* apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(Which & Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:disp_fn f=true \/neutral_call_ok f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(callee_frame_inv _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
exact(low_trans _ _ _(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont) Kq ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ Tail Cn)Lu).
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))).
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as <- _;noc Cn);destruct(_ && _)%bool;injection E as _ <-;lsame.
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as _ <-;lsame.
- destruct p;cbn [disp_ok] in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
pose proof(callee_frame_inv _ st _ [] b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(nullary_mark_read st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu & Fp).
destruct Ph as(rec & c & Hc & Cc & Sp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & _);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1 & _).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold has_word in *;cbn [set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(low_trans _ _ _(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont) Kq ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Ph2 _ _ Tail Cn)Lu).
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_intror(ex_intro _ v eq_refl))).
- destruct p;cbn [disp_ok] in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(child_message_callee st l b ls rt Cs Entry)as Hb.
assert(RCM:residual_marked b(set_locals ls(dec_clock st)) /\residual_low low b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
pose proof I as(rec'' & ev'' & P'' & fp'' & sp'' & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
destruct(ArenaCM _ st l Aa(conj eq_refl eq_refl))as(hp & fp & sp & (_ & Fa & _) & Oa).
rewrite Fp in Fa;injection Fa as <-;unfold ordered_arenas in Oa.
split;[exact(cm_residual st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le)|exact(cm_residual_low st l b ls rt c fv Cs Entry Sp Fp Ord ltac:(lia))]. }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(neutral_callee_low _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb)as Lu.
pose proof(neutral_callee_inv root start base oev ocont C0 Dr Gs Es _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj1 RCM)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
subst b.
destruct(child_message_globals(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m & -> & Lv & Lm & Gu).
destruct launch_keys as(K1 & K2 & K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold launch_at,has_word in *;cbn [set_var set_locals locals globals];rewrite Gu;cbn [set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|
split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(low_trans _ _ _(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Ph3 _ _ Tail Cn)Lu).
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(neutral_callee_low _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb).
- destruct p;cbn [disp_ok] in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;
destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs & La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply no_enter_nc;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+ injection E as <- <-;exact(start_tail_low st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+ pose proof(start_tail_low st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Lu.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval u1 e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as <- <-;[exact Lu|noc Cn].
Qed.
End DispLow.
End Qz1017.

Module Qz1018.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz869 Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf.
Import Parameters.
Import alignment.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1013 Qz1014 Qz248.
Section LoopLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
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
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Local Opaque rf_loop rf_disp rf_fin.
Lemma pop_branch_low(y u:state 64 F) rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->marked_placement y base oev ocont rec ev ->
scratch_order(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->low_kept low u y.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_ & _ & _ & _ & Fh & Dh & Xh & _ & _ & _ & _ & _ & Sh0 & Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y |+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",rf_handler "err2"))))(strlit "finish_child")[])y0)
by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(path_code _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn [evaluate_body extra.OPT_MMAP] in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists [];auto).
assert(Eb:b=function_body guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,finish_child_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(call_lift root start y0 _ _ [] _ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(entry_good_locals size_good guest_sizes_good y0 _ [] _ ls rt Cy0 L)as(Gf & Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))q w /\reached_av W root start q w).
assert(ClF:reach_closed RrF fs_ok)by(apply av_closed;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(av_step_call W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->frame_neutral q=true ->excludes_site sp_unsafe neutral q=true ->check_live false q=true ->directly_safe q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->scratch_order(w2n rc)(globals w) ->residual_marked q w)
by(intros zq zw zr ZH;exact(fragment_marked W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(callee_low_fam root start low W ResLA LSum _ y0 _ [] _ ls rt R0a Cy0(conj eq_refl eq_refl)Entry ltac:(vm_compute;reflexivity)Wfc)as ResLF.
assert(Pe:marked_placement(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(placement_same_marked y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:scratch_order(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(function_body guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as <-.
pose proof(marked_finish_child_low_R RrF ClF low _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val LowH ResLF Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev & parent & Pz & Oz & _ & Lz).
intros a La;exact(Lz a La).
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_ && _)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_low_R RrF ClF low _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn LowH ResLF Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' & ev' & Pz & Oz & Lz).
assert(Rh:reached root start(rf_handler "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))
by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
pose proof(path_code _ _ C0 _ _ Rh)as Ch.
assert(Xch:excludes_site(w_call cm_w)cm_allowed(rf_handler "err2")=true)by(vm_compute;reflexivity).
pose proof(fragment_low_fam root start low W ResLA LSum _ _ Rha Ch Xch)as ResLH.
assert(Ih:frame_inv base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(placement_same_marked z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(frag_low low LowH(rf_handler "err2")_ _ z(rf_handler "err2")None base oev ocont rec' ev' Ch(reached_checked root start _ _ C0 Qr Rh)(reached_root _ _)Fh Dh Xh
(GlR root start C0 Dr Gs _ _ Rh)(EsR root start Es _ _ Rh)(placement_same_marked z1(set_var(strlit "err2")exn(set_locals(locals y0)z1))_ _ _ _ _ eq_refl eq_refl Pz)ResLH B)as Lh2.
intros a La;exact(eq_trans(Lh2 a La)(Lz a La)).
Qed.
Lemma rf_iter_low(s u:state 64 F):reached root start rf_loop s ->reached_av W root start rf_loop s ->frame_inv base oev ocont s ->evaluate(rf_loop,s)=(None,u) ->low_kept low u s.
Proof.
intros R Ra I E;destruct run_frames_shape as(_ & Hl & Hf).
destruct rf_checks as(Kd & Ne & Nh & Kgo & Fh & Dh & Xh & Fe & De & Xe & Se & Le & Sh0 & Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq rf_disp rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s |+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq rf_disp rf_fin)s1)
by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:frame_inv base oev ocont s1)by(refine(frame_inv_same base oev ocont s _ _ _ I);reflexivity).
pose proof(seq_cases _ _ _ _ _ B)as H;destruct H as[(r' & Er & _)|(y1 & A1 & B2)];[discriminate Er|].
assert(Rd:reached root start rf_disp s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(disp_run root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(rf_disp,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(disp_low root start base oev ocont low LowH C0 Dr Gs Es LowH8 W Wn Wd Wfs Wsc Tab ResA MSum ResLA LSum ArenaCM Arena Sites(rf_disp,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Ly1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:low_kept low u1 y1).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step)as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(seq_cases _ _ _ _ _ B2)as H;destruct H as[(r' & Er & Sk)|(y1' & Sk & B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn [evaluate_body] in Sk;injection Sk as <-.
assert(Rb2:reached root start(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop))y1)
by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop))y1)
by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(seq_cases _ _ _ _ _ B3)as H;destruct H as[(r' & Er & _)|(y2 & A2 & B4)];[discriminate Er|].
assert(Re:reached root start rf_epilogue y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(path_code _ _ C0 _ _ Re)as Ce.
assert(Xce:excludes_site(w_call cm_w)cm_allowed rf_epilogue=true)by(vm_compute;reflexivity).
pose proof(fragment_low_fam root start low W ResLA LSum _ _ Rea Ce Xce)as ResLE.
destruct Iy1 as(rec1 & ev1 & P1 & O1).
pose proof(frag_low low LowH rf_epilogue y1 y1 y2 rf_epilogue None base oev ocont rec1 ev1 Ce(reached_checked root start _ _ C0 Qr Re)(reached_root _ _)Fe De Xe
(GlR root start C0 Dr Gs _ _ Re)(EsR root start Es _ _ Re)P1 ResLE A2)as Ly2.
pose proof(frag_inv root start base oev ocont C0 Qr Dr Gs Es W Wn Tab ResA MSum _ _ _ None Re Rea Xce Fe De Xe Se Le(call_direct _ _ None None eq_refl(fun _ _=>eq_refl))(ex_intro _ rec1(ex_intro _ ev1(conj P1 O1)))A2 Logic.I)as Iy2.
assert(Rx:reached root start(If rf_exit_guard rf_exit rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec & ev & P2 & O2).
pose proof P2 as(Ev2 & Cc2 & Ch2 & B0 & _).
rewrite evaluate_eqn in B4;cbn [evaluate_body] in B4.
destruct(eval y2 rf_exit_guard)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ rf_exit rf_pop _ _ G2)as Step2.
unfold rf_exit_guard in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k & z0 & Lk & Z0 & Wv).
cbn [eval] in Z0;injection Z0 as <-.
destruct(load_scalar_word _ _ _ _(global_increment_eval y2 _ _ (n2w 16) Cc2)Lk)as(k' & Ek & Kc);injection Ek as <-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+ (* exit: memory unchanged *)
unfold rf_exit in B4.
pose proof(seq_cases _ _ _ _ _ B4)as H;destruct H as[(r' & Er & _)|(z1 & X1 & B5)];[discriminate Er|].
pose proof(seq_cases _ _ _ _ _ B5)as H;destruct H as[(r' & Er & _)|(z2 & X2 & X3)];[discriminate Er|].
destruct(global_assign_effect _ _ _ _ X1)as(v1 & _ & ->);destruct(global_assign_effect _ _ _ _ X2)as(v2 & _ & ->).
rewrite evaluate_eqn in X3;cbn [evaluate_body eval] in X3;destruct(is_valid_value _ _ _ _);[injection X3 as <-|discriminate X3].
intros a La;exact(Ly2 a La).
+ pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2)as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(framed_base_kind y2 base base ev(marked_framed y2 base base ev Ch2))as K16.
unfold gas_cell in K16;rewrite Kc in K16;injection K16 as ->.
cbn [word_cmp] in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
intros a La;rewrite(pop_branch_low y2 u1 rec ev Rp Rpa P2 O2 NB B4 a La);exact(Ly2 a La).
- rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;injection B2 as <-;intros a La;reflexivity. }
intros a La;change(memory u1 a=memory s a);rewrite(Fin a La);exact(Ly1 a La).
Qed.
Theorem rf_while_low(x:prog 64*state 64 F):fst x=While rf_guard rf_loop ->reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->
frame_inv base oev ocont(snd x) ->(exists w,FLOOKUP(locals(snd x))go_key=Some(ValWord w) /\ w<>n2w 0) ->
forall t,evaluate x=(None,t) ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros -> R Ra I(w & Gw & Nz)t E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
unfold rf_guard at 1 in E;cbn [eval] in E;unfold go_key in Gw;rewrite Gw in E;cbn in E.
assert(Bw:bool_decide(w=n2w 0)=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;contradiction).
rewrite Bw in E;cbn [negb] in E.
assert(G:eval st rf_guard=Some(ValWord(n2w 1))).
{ unfold rf_guard;cbn [eval];rewrite Gw;cbn;rewrite Bw;reflexivity. }
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
destruct(evaluate(rf_loop,dec_clock st))as[o u]eqn:B.
assert(N1:n2w 1<>(n2w 0:word 64))by(intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
assert(Rb:reached root start rf_loop(dec_clock st))by(eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G N1 C)]).
pose proof(av_child W _ _ _ _ _ _ Ra(while_body_run _ _ _ _ G N1 C))as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(no_bc_sound(rf_loop,dec_clock st)rf_loop_no_bc o u B)as(NB & NC).
destruct o as[res|].
- destruct res;try contradiction;discriminate E.
- assert(Iu0:frame_inv base oev ocont(dec_clock st))by(refine(frame_inv_same base oev ocont st _ _ _ I);reflexivity).
pose proof(rf_iter_low _ u Rb Rba Iu0 B)as Lu.
destruct(rf_iter root start base oev ocont C0 Ms Qr Dr Gs Es W Wn Wd Wfs Wsc Wl Tab ResA MSum Sites _ u Rb Rba Iu0 B)as[(Iu & Gu)|(Ev & Cc & Gu)].
+ assert(Gu':FLOOKUP(locals u)go_key=Some(ValWord w))by(rewrite Gu;exact Gw).
pose proof(av_child W _ _ _ _ _ _ Ra(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))as Rna;specialize(Rna ltac:(wstep Wl)).
pose proof(IH(While rf_guard rf_loop,u)(child_decreases _ _ _ _(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))eq_refl
(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))Rna Iu(ex_intro _ w(conj Gu' Nz))t E)as Lt.
intros a La;rewrite(Lt a La);exact(Lu a La).
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
unfold rf_guard at 1 in E;cbn [eval] in E;unfold go_key in Gu;rewrite Gu in E;cbn in E.
injection E as <-;exact Lu.
Qed.
End LoopLow.
End Qz1018.

Module Qz1019.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8.
Import Parameters.
(* process_message: the kind-0 base push, depth0_prepare under try/catch (whose handler may
   halt the frame and return), the cur_cont+24 record store, frame_start and run_frames. Every
   returning run keeps the low cells. Step lemmas peel one statement off a returning sequence
   while keeping the frame invariant and the low cells. *)
Definition pm_after_open:=match function_body guestFn_process_message with
Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ c))))=>c | _=>panLang.Skip end.
Definition pm_guard:=match function_body guestFn_process_message with Seq g _=>g | _=>panLang.Skip end.
Definition pm_depth:=match pm_after_open with Seq _(Seq d _)=>d | _=>panLang.Skip end.
Definition pm_rest:=match pm_after_open with Seq _(Seq _(Seq _ r))=>r | _=>panLang.Skip end.
Definition pm_try:=match pm_depth with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _ t)))_=>t | _=>panLang.Skip end.
Definition pm_handler:=match pm_try with panLang.Call(Some(_,Some(_,(_,h))))_ _=>h | _=>panLang.Skip end.
Definition pm_perr1:=match pm_handler with Seq(If _ a _)_=>a | _=>panLang.Skip end.
Definition pm_htail:=match pm_handler with Seq _ b=>b | _=>panLang.Skip end.
Definition ldl(k:string)(o:N):exp 64:=panLang.Load One(increment(strlit k)(n2w o)).
Definition pcall(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(None,None))(strlit f)args.
Example pm_shape:
function_body guestFn_process_message=Seq pm_guard(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)))) /\
pm_after_open=Seq panLang.Skip(Seq pm_depth(Seq panLang.Skip pm_rest)) /\
pm_depth=If(panLang.Cmp Equal(ldl "msg" 128)(panLang.Const(n2w 0)))(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]
(Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))panLang.Skip /\
pm_try=panLang.Call(Some(None,Some(evm_tag,(strlit "perr",pm_handler))))(strlit "depth0_prepare")[] /\
pm_handler=Seq(If(panLang.Cmp Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)))pm_perr1 panLang.Skip)pm_htail /\
pm_htail=Seq(pcall "state_restore"[Var Local(strlit "prep_snapshot")])(Seq(panLang.Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 200)])(panLang.Const(n2w 0)))(Seq(pcall "refill_frame_state_gas" [])
(Seq(pcall "frame_halt"[Var Local(strlit "perr")])(Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))
(Seq(Assign Global(strlit "cur_cont")(Var Local(strlit "parent_cont")))(panLang.Return(Var Local(strlit "child"))))))))) /\
pm_rest=DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq(panLang.Store(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 24)])(Var Local(strlit "snapshot")))
(Seq(pcall "frame_start" [])(Seq(pcall "run_frames" [])(panLang.Return(Var Local(strlit "child")))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_checks:
neutral_call_ok(strlit "state_snapshot")[]=true /\neutral_call_ok(strlit "depth0_prepare")[]=true /\
neutral_call_ok(strlit "state_restore")[Var Local(strlit "prep_snapshot")]=true /\neutral_call_ok(strlit "refill_frame_state_gas")[]=true /\
neutral_call_ok(strlit "frame_halt")[Var Local(strlit "perr")]=true /\neutral_call_ok(strlit "frame_start")[]=true /\
no_return pm_guard=true /\no_return pm_perr1=true /\no_return(While rf_guard rf_loop)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_guard_shape:pm_guard=If(panLang.Cmp Lower(panLang.Const(n2w 1024))(ldl "msg" 128))(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
Lemma base_marked_gen {F}(s:state 64 F) b r ev:framed_chain s b r ev ->r=b ->marked_chain s b r ev.
Proof.
intros Ch;pose proof(framed_base_kind s b r ev Ch)as K0.
destruct Ch as[ev' B R K|r e pa pr kd B R P V K Nz Gap Tl];intros Eq;[exact(marked_base s b ev' B R K)|].
exfalso;subst r;rewrite K0 in K;injection K as <-;apply Nz;reflexivity.
Qed.
Lemma base_marked {F}(s:state 64 F) b ev:framed_chain s b b ev ->marked_chain s b b ev.
Proof. intros Ch;exact(base_marked_gen s b b ev Ch eq_refl). Qed.
Fixpoint ends_out(p:prog 64):bool:=match p with Seq _ b=>ends_out b | panLang.Return _|Raise _ _=>true | _=>false end.
Lemma ends_out_sound {F} p(s t:state 64 F):ends_out p=true ->evaluate(p,s)<>(None,t).
Proof.
revert s t;induction p;intros s0 t0 K E;cbn [ends_out] in K;try discriminate K.
- destruct(seq_cases _ _ _ _ _ E)as[(r' & D & _)|(u & _ & E2)];[discriminate D|exact(IHp2 _ _ K E2)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Example pm_ends:ends_out pm_perr1=true /\ends_out pm_htail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1017 Qz1018 Qz248.
Section PM.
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
Lemma pm_callee base oev ocont p(y:state 64 F) f args pc ls rt o u:reached_av W root start p y ->calls_here p f args ->
neutral_call_ok f args=true ->cm_w f=false ->entry_call y f args pc ls rt ->frame_inv base oev ocont y ->
evaluate(pc,set_locals ls(dec_clock y))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->frame_inv base oev ocont u /\low_kept low u y.
Proof.
intros Ra Here Ok Ncm Entry I Run Out.
pose proof(av_reached _ _ _ _ _ Ra)as R;pose proof(path_code _ _ C0 _ _ R)as C.
assert(N:neutral f=true)by(unfold neutral_call_ok in Ok;apply Bool.andb_true_iff in Ok as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:residual_marked pc(set_locals ls(dec_clock y))).
{ pose proof I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(w_call_marked W root start C0 Wn MSum p y f args pc ls rt rec Ra Wf Here Entry Cc O).
- pose proof Ok as Ok';unfold neutral_call_ok in Ok';apply Bool.andb_true_iff in Ok' as(Xc & Lc).
exact(callee_marked_tr W root start p(plain_call f args)y f args pc ls rt rec C0 Wn Tab ResA MSum Ra Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(plain_direct f args)Cc O). }
split.
- exact(neutral_callee_inv root start base oev ocont C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I ResC Run Out).
- exact(neutral_callee_low root start base oev ocont low LowH C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I(callee_low_any root start low W ResLA LSum p y f args pc ls rt Ra C Here Entry N Ncm)Run).
Qed.
Lemma call_normal(y z:state 64 F) f args vs pc ls sh v:extra.OPT_MMAP(eval y)args=Some vs ->lookup_code(code y)f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
evaluate(panLang.Call(Some(None,None))f args,y)=(None,set_locals(locals y)z) ->
clock y<>0 /\shape_of v=sh.
Proof.
intros A L B N;rewrite evaluate_eqn in N;cbn [evaluate_body] in N;rewrite A,L in N.
destruct(clock y=?0)eqn:Ck;[discriminate N|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate,B in N.
destruct(negb _)eqn:Sh in N;[discriminate N|];apply Bool.negb_false_iff,bool_decide_spec in Sh;exact(conj Ck Sh).
Qed.
Lemma step_call base oev ocont(y t:state 64 F) f args rest v:reached_av W root start(Seq(panLang.Call(Some(None,None))f args)rest)y ->
neutral_call_ok f args=true ->cm_w f=false ->frame_inv base oev ocont y ->evaluate(Seq(panLang.Call(Some(None,None))f args)rest,y)=(Some(panSem.Return v),t) ->
exists y',frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R Ok Ncm I E.
pose proof E as E'.
destruct(call_then_return _ _ _ _ _ _ E)as(vs & pc & ls & sh & value & u & A & L & Cb & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E' A L Cb)as N.
destruct(call_normal y u f args vs pc ls sh value A L Cb N)as(Ck & Sh).
assert(Entry:entry_call y f args pc ls sh)by(exists vs;repeat split;assumption).
assert(Rc:reached_av W root start(panLang.Call(Some(None,None))f args)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(pm_callee base oev ocont _ y f args pc ls sh _ u Rc(conj eq_refl eq_refl)Ok Ncm Entry I Cb(or_introl(ex_intro _ value(conj eq_refl Sh))))as(Iu & Lu).
exists(set_locals(locals y)u);split;[refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ N)|wstep Wl]|exact Rest]].
Qed.
Lemma step_store base oev ocont(y t:state 64 F) e val rest v:reached_av W root start(Seq(panLang.Store e val)rest)y ->
mark_store(panLang.Store e val)=false ->frame_inv base oev ocont y ->evaluate(Seq(panLang.Store e val)rest,y)=(Some(panSem.Return v),t) ->
exists y',frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R K I E.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & S)|(y' & S & Rest)].
{ exfalso;injection Er as <-;rewrite evaluate_eqn in S;cbn [evaluate_body] in S.
repeat match type of S with context[match ?x with _=>_ end]=>destruct x in S end;discriminate S. }
assert(Rs:reached_av W root start(panLang.Store e val)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(store_effect _ _ _ _ S)as(dst & w & m & D & Vv & Sm & ->).
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(framed_top y _ rec ev(marked_framed y _ rec ev Chain))as(B & Rr).
destruct(frame_record_room ev Rr)as(_ & Lo).
assert(Miss:forall a,(marked_cells rec ev a \/low a) ->misses_words a dst(flatten w)).
{ intros a Where;destruct(full_site e val)eqn:G.
- destruct Where as[Cell|La].
+ exact(marked_full_site_misses y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(av_reached _ _ _ _ _ Rs))(EsR root start Es _ _(av_reached _ _ _ _ _ Rs))G Ev Rr B D Vv(marked_cells_outside rec ev a B Cell)).
+ assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in *;lia).
exact(marked_full_site_misses y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(av_reached _ _ _ _ _ Rs))(EsR root start Es _ _(av_reached _ _ _ _ _ Rs))G Ev Rr B D Vv(or_introl Bl)).
- destruct Where as[Cell|La].
+ exact(proj1 ResA e val y dst w rec ev Rs G K Ev Cc Rr B D Vv a Cell).
+ exact(proj1 ResLA e val y dst w Rs G K D Vv a La). }
exists(set_memory m y);split;[exists rec,ev;split;[|exact O]|split;[|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ S)|wstep Wl]|exact Rest]]].
- apply(marked_placement_keep y _ _ oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn [memory set_memory];exact(misses_words_sound a _ _ _ _ _(Miss a(or_introl Cell))Sm).
- intros a La;cbn [memory set_memory];exact(misses_words_sound a _ _ _ _ _(Miss a(or_intror La))Sm).
Qed.
Lemma assigns_memory(y t:state 64 F) k1 e1 k2 e2 e3 r:evaluate(Seq(Assign Global k1 e1)(Seq(Assign Global k2 e2)(panLang.Return e3)),y)=(r,t) ->
memory t=memory y.
Proof.
intros E;destruct(seq_cases _ _ _ _ _ E)as[(r' & -> & A)|(y1 & A & E2)].
- rewrite evaluate_eqn in A;cbn [evaluate_body] in A;repeat match type of A with context[match ?x with _=>_ end]=>destruct x in A end;injection A as _ <-;reflexivity.
- destruct(global_assign_effect _ _ _ _ A)as(v1 & _ & ->).
destruct(seq_cases _ _ _ _ _ E2)as[(r' & -> & A2)|(y2 & A2 & E3)].
+ rewrite evaluate_eqn in A2;cbn [evaluate_body] in A2;repeat match type of A2 with context[match ?x with _=>_ end]=>destruct x in A2 end;injection A2 as _ <-;reflexivity.
+ destruct(global_assign_effect _ _ _ _ A2)as(v2 & _ & ->).
rewrite evaluate_eqn in E3;cbn [evaluate_body] in E3;repeat match type of E3 with context[match ?x with _=>_ end]=>destruct x in E3 end;injection E3 as _ <-;reflexivity.
Qed.
Lemma step_deccall base oev ocont(y t:state 64 F) x f args q r:reached_av W root start(DecCall x One f args q)y ->
neutral_call_ok f args=true ->cm_w f=false ->frame_inv base oev ocont y ->evaluate(DecCall x One f args q,y)=(r,t) ->
(r=None \/exists v,r=Some(panSem.Return v)) ->
exists y' z,frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start q y' /\evaluate(q,y')=(r,z) /\memory t=memory z /\globals t=globals z.
Proof.
intros R Ok Ncm I E Rr.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D].
destruct(clock y=?0)eqn:Ck;[injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val| |]|];try(injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D).
destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[o z]eqn:Tail;injection E as <- <-.
destruct(pm_callee base oev ocont _ y f args b ls rt _ u R(conj eq_refl eq_refl)Ok Ncm Entry I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as(Iu & Lu).
exists(set_var x val(set_locals(locals y)u)),z;split;[refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)|apply no_enter_cont]|]].
split;[exact Tail|split;reflexivity].
Qed.
Lemma run_frames_lookup:FLOOKUP guest_table(strlit "run_frames")=Some([],(function_body guestFn_run_frames,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rest_low base oev ocont(y t:state 64 F) v:reached_av W root start pm_rest y ->frame_inv base oev ocont y ->
evaluate(pm_rest,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & _ & _ & _ & Hr);destruct pm_checks as(Ns & _ & _ & _ & _ & Nfs & _ & _ & Nw).
rewrite Hr in E,R.
destruct(step_deccall base oev ocont y t _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity) I E(or_intror(ex_intro _ v eq_refl)))as(y1 & z & I1 & L1 & R1 & E1 & Mt & _).
destruct(step_store base oev ocont y1 z _ _ _ v R1 eq_refl I1 E1)as(y2 & I2 & L2 & R2 & E2).
destruct(step_call base oev ocont y2 z _ _ _ v R2 Nfs ltac:(vm_compute;reflexivity) I2 E2)as(y3 & I3 & L3 & R3 & E3).
pose proof E3 as E3'.
destruct(call_then_return _ _ _ _ _ _ E3)as(vs & pc & ls & sh & value & u & A & L & Cb & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E3' A L Cb)as N.
destruct(call_normal y3 u _ _ vs pc ls sh value A L Cb N)as(Ck & _).
cbn [extra.OPT_MMAP] in A;injection A as <-.
assert(Entry:entry_call y3(strlit "run_frames")[]pc ls sh)by(exists [];repeat split;assumption).
assert(Rc:reached_av W root start(pcall "run_frames"[])y3)by(eapply(av_child W);[exact R3|apply seq_left_run|wstep Wl]).
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ R3))as Cy3.
assert(Pc:pc=function_body guestFn_run_frames).
{ unfold lookup_code in L;rewrite Cy3,run_frames_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst pc.
pose proof(call_lift root start y3 _ _ [] _ ls sh (av_reached _ _ _ _ _ Rc)(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(av_child W _ _ _ _ _ _ Rc(called_run _ _ _ _ _ _ _ Entry))as Rba;specialize(Rba ltac:(wstep Wl)).
destruct run_frames_shape as(Hb & _ & _).
rewrite Hb in Cb,Rb,Rba.
destruct(returned_decl_shape _ _ _ _ _ _ _ Cb)as(g & e1 & G & Sg & B1 & ->).
cbn [eval] in G;injection G as <-.
assert(Re1:reached_av W root start(Seq(While rf_guard rf_loop)(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(eapply(av_child W);[exact Rba|exact(dec_run(strlit "go")One(panLang.Const(n2w 1))_ (set_locals ls(dec_clock y3))(ValWord(n2w 1))eq_refl Sg)|wstep Wl]).
destruct(seq_cases _ _ _ _ _ B1)as[(r' & Er & Wr)|(wend & Wr & Ret)].
{ exfalso;injection Er as <-;exact(no_return_sound(While rf_guard rf_loop,_)Nw _ _ Wr value eq_refl). }
assert(Rw:reached_av W root start(While rf_guard rf_loop)(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(eapply(av_child W);[exact Re1|apply seq_left_run|wstep Wl]).
destruct I3 as(rec & ev & P3 & O3).
assert(Ie:frame_inv base oev ocont(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(exists rec,ev;split;[refine(placement_same_marked y3 _ _ _ _ _ _ _ _ P3);reflexivity|exact O3]).
assert(Go:exists w,FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))go_key=Some(ValWord w) /\w<>n2w 0).
{ exists(n2w 1);split;[unfold go_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity]|].
intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. }
pose proof(rf_while_low root start base oev ocont low LowH C0 Ms Qr Dr Gs Es LowH8 W Wn Wd Wfs Wsc Wl Tab ResA MSum ResLA LSum ArenaCM Arena(SitesAll base oev ocont)
(While rf_guard rf_loop,_)eq_refl(av_reached _ _ _ _ _ Rw)Rw Ie Go wend Wr)as Lw.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
rewrite evaluate_eqn in Rest;cbn [evaluate_body eval] in Rest;destruct(FLOOKUP _ _)in Rest;[|discriminate Rest];
destruct(_<=?_)in Rest;[injection Rest as _ <-|discriminate Rest].
intros a La;rewrite Mt;cbn [memory empty_locals set_locals].
rewrite(Lw a La);cbn [memory set_var set_locals dec_clock set_clock].
transitivity(memory y3 a);[reflexivity|];rewrite(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma if_skip_none(g:exp 64) p(y u:state 64 F):ends_out p=true ->evaluate(If g p panLang.Skip,y)=(None,u) ->u=y.
Proof.
intros K E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exfalso;exact(ends_out_sound p y u K E)|rewrite evaluate_eqn in E;injection E as <-;reflexivity].
Qed.
Lemma if_skip_noreturn(g:exp 64) p(y u:state 64 F) v:no_return p=true ->evaluate(If g p panLang.Skip,y)<>(Some(panSem.Return v),u).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(no_return_sound(p,y)K _ _ E v eq_refl)|rewrite evaluate_eqn in E;discriminate E].
Qed.
Lemma handler_low base oev ocont(y t:state 64 F) v:reached_av W root start pm_handler y ->frame_inv base oev ocont y ->
evaluate(pm_handler,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & _ & Hh & Ht & _);destruct pm_checks as(_ & _ & Nr & Nrf & Nfh & _ & _ & Np & _).
destruct pm_ends as(Ep & _).
rewrite Hh in E,R.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & A)|(y0 & A & E2)].
{ exfalso;injection Er as <-;exact(if_skip_noreturn _ _ _ _ _ Np A). }
pose proof(if_skip_none _ _ _ _ Ep A)as ->.
assert(Rt:reached_av W root start pm_htail y)by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ A)|wstep Wl]).
rewrite Ht in E2,Rt.
destruct(step_call base oev ocont y t _ _ _ v Rt Nr ltac:(vm_compute;reflexivity) I E2)as(y1 & I1 & L1 & R1 & E3).
destruct(step_store base oev ocont y1 t _ _ _ v R1 eq_refl I1 E3)as(y2 & I2 & L2 & R2 & E4).
destruct(step_store base oev ocont y2 t _ _ _ v R2 eq_refl I2 E4)as(y3 & I3 & L3 & R3 & E5).
destruct(step_call base oev ocont y3 t _ _ _ v R3 Nrf ltac:(vm_compute;reflexivity) I3 E5)as(y4 & I4 & L4 & R4 & E6).
destruct(step_call base oev ocont y4 t _ _ _ v R4 Nfh ltac:(vm_compute;reflexivity) I4 E6)as(y5 & I5 & L5 & R5 & E7).
pose proof(assigns_memory _ _ _ _ _ _ _ _ E7)as Mt.
intros a La;rewrite Mt,(L5 a La),(L4 a La),(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma dec_peel(x:varname) sh e p(s t:state 64 F) r:evaluate(Dec x sh e p,s)=(r,t) ->r<>Some Error ->
exists val u,eval s e=Some val /\sh=shape_of val /\evaluate(p,set_var x val s)=(r,u) /\t=set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e)as[val|];[|intros E;injection E as <- _;intros D;contradiction].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|intros E;injection E as <- _;intros D;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;intros[= <- <-] _;exists val,u;auto.
Qed.
Definition dlow base oev ocont(r:option(result 64))(u y:state 64 F):=
(r=None ->frame_inv base oev ocont u /\low_kept low u y) /\(forall v,r=Some(panSem.Return v) ->low_kept low u y).
Lemma dlow_other base oev ocont r(u y:state 64 F):r<>None ->(forall v,r<>Some(panSem.Return v)) ->dlow base oev ocont r u y.
Proof. intros A B;split;[intros D;contradiction|intros v D;exfalso;exact(B v D)]. Qed.
Lemma try_low base oev ocont(y u:state 64 F) r:reached_av W root start pm_try y ->frame_inv base oev ocont y ->
evaluate(pm_try,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & Htry & Hh & _);destruct pm_checks as(_ & Nd & _);destruct pm_ends as(_ & Eh).
assert(Ehand:ends_out pm_handler=true)by(rewrite Hh;exact Eh).
rewrite Htry in R,E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(clock y=?0)eqn:Ck;[injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in Ck].
rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y(strlit "depth0_prepare")[]b ls rt)by(exists [];repeat split;assumption).
destruct(evaluate(b,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]|].
apply Bool.negb_false_iff,bool_decide_spec in Sh;injection E as <- <-.
destruct(pm_callee base oev ocont _ y _ [] b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as(Iz & Lz).
split;[intros _;split;[refine(frame_inv_same base oev ocont z1 _ _ _ Iz);reflexivity|intros a La;exact(Lz a La)]|intros v D;discriminate D].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(FLOOKUP(eshapes y)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(pm_callee base oev ocont _ y _ [] b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_intror(ex_intro _ exn eq_refl)))as(Iz & Lz).
assert(Rh:reached_av W root start pm_handler(set_var(strlit "perr")exn(set_locals(locals y)z1)))
by(eapply(av_child W);[exact R|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)|wstep Wl]).
assert(Ih:frame_inv base oev ocont(set_var(strlit "perr")exn(set_locals(locals y)z1)))by(refine(frame_inv_same base oev ocont z1 _ _ _ Iz);reflexivity).
split;[intros ->;exfalso;exact(ends_out_sound _ _ _ Ehand E)|].
intros v ->;intros a La;rewrite(handler_low base oev ocont _ _ v Rh Ih E a La);exact(Lz a La).
Qed.
Lemma then_low base oev ocont(y u:state 64 F) r:
reached_av W root start(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))y ->
frame_inv base oev ocont y ->
evaluate(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)),y)=(r,u) ->
dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_checks as(Ns & _).
assert(Rok:r=None \/(exists v,r=Some(panSem.Return v)) \/((r<>None) /\forall v,r<>Some(panSem.Return v))).
{ destruct r as[[| | | |v| |]|];try(right;right;split;[discriminate 1|intros v' D;discriminate D]);[right;left;exists v;reflexivity|left;reflexivity]. }
destruct Rok as[Rn|[Rr|(Nn & Nr)]];[| |exact(dlow_other _ _ _ r u y Nn Nr)].
all:assert(Rc:r=None \/exists v,r=Some(panSem.Return v))by(first[left;exact Rn|right;exact Rr]).
all:destruct(step_deccall base oev ocont y u _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity) I E Rc)as(y1 & z & I1 & L1 & Rq & Eq & Mu & Gu).
all:assert(NE:r<>Some Error)by(destruct Rc as[->|(v & ->)];discriminate).
all:destruct(dec_peel _ _ _ _ _ _ _ Eq NE)as(v1 & z1 & V1 & S1 & Eq1 & Ez).
all:destruct(dec_peel _ _ _ _ _ _ _ Eq1 NE)as(v2 & z2 & V2 & S2 & Eq2 & Ez1).
all:assert(R2:reached_av W root start pm_try(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))
by(eapply(av_child W);[eapply(av_child W);[exact Rq|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
all:assert(I2:frame_inv base oev ocont(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))by(refine(frame_inv_same base oev ocont y1 _ _ _ I1);reflexivity).
all:destruct(try_low base oev ocont _ _ r R2 I2 Eq2)as(Fn & Fr).
all:split;[intros Dn;destruct(Fn Dn)as(Iz & Lz);split;[refine(frame_inv_same base oev ocont z2 _ _ _ Iz);[rewrite Mu,Ez,Ez1;reflexivity|rewrite Gu,Ez,Ez1;reflexivity]|]
|intros v' Dv;pose proof(Fr v' Dv)as Lz].
all:intros a La;rewrite Mu,Ez,Ez1;cbn [memory set_locals];rewrite(Lz a La);exact(L1 a La).
Qed.
Lemma depth_low base oev ocont(y u:state 64 F) r:reached_av W root start pm_depth y ->frame_inv base oev ocont y ->
evaluate(pm_depth,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & Hd & _).
rewrite Hd in E,R;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y _)as[[[w]| | ]|]eqn:G;try(injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]).
lazymatch type of R with reached_av _ _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(av_child W _ _ _ _ _ _ R Step)as RS;specialize(RS ltac:(wstep Wl));exact(then_low base oev ocont y u r RS I E).
- rewrite evaluate_eqn in E;injection E as <- <-;split;[intros _;split;[exact I|intros a _;reflexivity]|intros v D;discriminate D].
Qed.

Import Qz4ae.
Definition pm_open_ready(s:state 64 F):=mapped s /\exists msg hp fp sp len gas bank oev ocont,
has_word s(strlit "msg")msg /\arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) /\
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64 /\
gas_cell s msg 120=panSem.Word len /\gas_cell s msg 40=panSem.Word gas /\gas_cell s msg 48=panSem.Word bank /\empty_word s.
Theorem pm_low(s t:state 64 F) v:reached_av W root start(function_body guestFn_process_message)s ->pm_open_ready s ->
evaluate(function_body guestFn_process_message,s)=(Some(panSem.Return v),t) ->low_kept low t s.
Proof.
intros R(Map & msg & hp & fp & sp & len & gas & bank & oev & ocont & Hm & Ap & Oa & Ev & Cc & Place & Room & Len & Gas & Bank & Ew) E.
destruct pm_shape as(Hb & Ha & _);destruct pm_checks as(_ & _ & _ & _ & _ & _ & Ng & _).
rewrite Hb in E,R.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & G)|(g1 & G & E1)].
{ exfalso;injection Er as <-;exact(no_return_sound(pm_guard,s)Ng _ _ G v eq_refl). }
assert(Gg:=G);rewrite pm_guard_shape in G;pose proof(if_skip_none _(Raise evm_tag(panLang.Const(n2w 7)))_ _ eq_refl G)as ->.
assert(R1:reached_av W root start(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open))))s)
by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ Gg)|wstep Wl]).
destruct(seq_cases _ _ _ _ _ E1)as[(r' & Er & Sk)|(g2 & Sk & E2)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(R2:reached_av W root start(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)))s)
by(eapply(av_child W);[exact R1|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
destruct(dec_peel _ _ _ _ _ _ _ E2 ltac:(discriminate))as(v1 & u1 & V1 & S1 & E3 & ->).
destruct(dec_peel _ _ _ _ _ _ _ E3 ltac:(discriminate))as(v2 & u2 & V2 & S2 & E4 & ->).
set(s3:=set_var(strlit "parent_cont")v2(set_var(strlit "parent")v1 s))in E4.
assert(R3:reached_av W root start(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)s3)
by(eapply(av_child W);[eapply(av_child W);[exact R2|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
assert(Hm3:has_word s3(strlit "msg")msg)by(unfold s3;apply has_word_other;[apply has_word_other;[exact Hm|discriminate]|discriminate]).
assert(Aa:extra.OPT_MMAP(eval s3)[Var Local(strlit "msg");panLang.Const(n2w 0)]=Some[ValWord msg;ValWord(n2w 0)])
by(cbn [extra.OPT_MMAP eval];unfold has_word in Hm3;rewrite Hm3;reflexivity).
rewrite evaluate_eqn in E4;cbn [evaluate_body] in E4;rewrite Aa in E4.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ R3))as C3.
destruct(lookup_code(code s3)(strlit "frame_open")[ValWord msg;ValWord(n2w 0)])as[[b[ls rt]]|]eqn:L;[|discriminate E4].
destruct(clock s3=?0)eqn:Ck;[discriminate E4|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E4.
assert(Entry:entry_call s3(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]b ls rt)
by(exists[ValWord msg;ValWord(n2w 0)];split;[exact Aa|split;assumption]).
unfold lookup_code in L;rewrite C3,frame_open_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of E4 with context[evaluate(?pb,?st)]=>set(fe:=st)in E4;set(fb:=pb)in E4 end.
destruct(evaluate(fb,fe))as[o1 z1]eqn:Bo.
change(evaluate(function_body guestFn_frame_open,fe)=(o1,z1))in Bo.
destruct o1 as[[| | | |cv| |]|];try discriminate E4.
destruct(_ && _)%bool eqn:Shp in E4;[|discriminate E4];apply Bool.andb_true_iff in Shp as[Sa Sb];apply bool_decide_spec in Sa,Sb.
destruct(evaluate(pm_after_open,_))as[o z]eqn:Ea;injection E4 as -> <-.
assert(Kf:has_word fe(strlit "kind")(n2w 0) /\has_word fe(strlit "msg")msg).
{ split;unfold has_word,fe;cbn [set_locals locals].
- change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 0)));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mf:mapped fe)by exact(path_mapped _ _ _ _ Ms(call_lift root start s3 _ _ _ _ _ _ (av_reached _ _ _ _ _ R3)(conj eq_refl eq_refl)Entry _ _(reached_root _ _))).
destruct Ap as(Hh & Hf & Hs).
pose proof(returned_frame_open_length fe z1 oev msg fp sp len _ Mf Ev (proj2 Kf) Hf Hs ltac:(unfold ordered_arenas in Oa;lia) Place Room Len Bo)as Fit.
destruct(stack_base_push fe z1 oev ocont msg fp sp len gas bank _ Mf Ev Cc(proj1 Kf)(proj2 Kf)Hf Hs
ltac:(unfold ordered_arenas in Oa;lia)ltac:(unfold ordered_arenas in Oa;lia)ltac:(unfold ordered_arenas in Oa;lia)Place Room Len Fit Gas Bank Ew Bo)
as(child & rec & Ecv & _ & Pz).
pose proof(opening_heap_frame fe z1 oev(n2w 0)msg hp fp sp _ Mf Ew(conj Hh(conj Hf Hs))Oa Place Room
ltac:(unfold load_table;change(memory fe(msg+n2w 120)%w)with(gas_cell s msg 120);rewrite Len;exact Fit)
Ev(ex_intro _ ocont Cc)(proj1 Kf)(proj2 Kf)Bo)as Hop.
destruct Hop as(_ & Lop & _).
destruct(frame_open_record_order fe z1 _(proj1 Mf)Bo)as(_ & (rec' & Rc & So)).
pose proof Pz as(Evz & Ccz & Chz & O0z & O8z).
rewrite Ccz in Rc;injection Rc as <-.
set(c0:=set_var(strlit "child")cv(set_locals(locals s3)z1))in Ea.
assert(I0:frame_inv rec oev ocont c0).
{ exists rec,child;split;[|exact So].
exact(placement_same_marked z1 c0 _ _ _ _ _ eq_refl eq_refl(conj Evz(conj Ccz(conj(base_marked z1 rec child Chz)(conj O0z O8z))))). }
assert(L0:low_kept low c0 s).
{ intros a La;change(memory z1 a=memory s a);exact(Lop a(LowH a La)). }
assert(Rc0:reached_av W root start pm_after_open c0)by(eapply(av_child W);[exact R3|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bo Sa Sb)|wstep Wl]).
rewrite Ha in Ea,Rc0.
destruct(seq_cases _ _ _ _ _ Ea)as[(r' & Er & Sk)|(c1 & Sk & Ea1)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Rd:reached_av W root start pm_depth c0)
by(eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|apply seq_left_run|wstep Wl]).
assert(Lz:low_kept low z c0).
{ destruct(seq_cases _ _ _ _ _ Ea1)as[(r' & Er & D)|(d & D & Ea2)].
- injection Er as <-;exact(proj2(depth_low rec oev ocont c0 z _ Rd I0 D)v eq_refl).
- destruct(proj1(depth_low rec oev ocont c0 d None Rd I0 D)eq_refl)as(Id & Ld).
destruct(seq_cases _ _ _ _ _ Ea2)as[(r' & Er & Sk)|(d1 & Sk & Ea3)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Rr:reached_av W root start pm_rest d)
by(eapply(av_child W);[eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|exact(seq_right_run _ _ _ _ D)|wstep Wl]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
intros a La;rewrite(rest_low rec oev ocont d z v Rr Id Ea3 a La);exact(Ld a La). }
intros a La;cbn [memory set_locals];rewrite(Lz a La);exact(L0 a La).
Qed.
End PM.
End Qz1019.

Module Qz101a.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8 Qz1019 Qz1008 Qz348.
Import Parameters.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1011 Qz248.
(* The writer family at the process level: the 16 names of w_names. *)
Lemma in_wn_neutral g:in_wn g=true ->neutral g=true.
Proof.
unfold in_wn;intro H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst h.
unfold w_names in I;cbn [List.map List.In] in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Lemma in_wn_disp g:disp_fn g=true ->in_wn g=false.
Proof.
unfold disp_fn;intro H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst h.
unfold disp_names in I;cbn [List.map List.In] in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Example in_wn_facts:in_wn(strlit "frame_start")=false /\in_wn(strlit "start_child")=false /\
forallb(excluded_entry(w_call in_wn)arena_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Marked obligations: residual outside the family and family summaries under scratch_order.
   Low obligations: residual outside the family and summaries at non-child_message family calls. *)
Definition marked_w {F}(pc:prog 64)(e:state 64 F):=residual_marked_av in_wn pc e /\marked_sum in_wn pc e.
Definition low_w {F}(pc:prog 64)(e:state 64 F)(a:word 64):=residual_low_av in_wn(fun x=>x=a)pc e /\
(forall p s g args q ls rt,reached_av in_wn pc e p s ->in_wn g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->table_writes_separate q(set_locals ls(dec_clock s))a).
(* The receipt record word: low := {a} for the protected a = bo+off. A process_message call kept
   by pm_low leaves a unchanged; its obligations are stated for the callee run itself, rooted at
   the callee body and its entry state. *)
Definition process_run_ready {F}(pc:prog 64)(e:state 64 F)(a:word 64):=
mapped e /\empty_shaped e /\w2n a+8<=scratchStart /\
marked_w pc e /\low_w pc e a /\
(forall q u,reached pc e(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp) /\
(forall p s args,reached_av in_wn pc e p s ->calls_here p(strlit "child_message")args ->exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp) /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc' ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v) /\
pm_open_ready e.
Lemma process_message_lookup:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(function_body guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem process_message_word {F}(st u:state 64 F) args pc ls sh v(a:word 64):code st=guest_table ->
entry_call st(strlit "process_message")args pc ls sh ->process_run_ready pc(set_locals ls(dec_clock st))a ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a.
Proof.
intros C Entry(Me & Ee & Low & (Res & MS) & (ResL & LS) & Arena & ArenaCM & Sites & Ready)Run.
destruct in_wn_facts as(Wfs & Wsc & Tab).
pose proof Entry as(vs & _ & L & _).
pose proof(entry_good_locals size_good guest_sizes_good st _ vs pc ls sh C L)as(Gl & Dg).
pose proof(checked_callee st _ args pc ls sh C Entry)as Qc.
assert(Pc:pc=function_body guestFn_process_message).
{ unfold lookup_code in L;rewrite C,process_message_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst pc.
assert(LowH:forall x,x=a ->w2n x<scratchStart)by(intros x ->;lia).
assert(LowH8:forall x,x=a ->w2n x+8<=scratchStart)by(intros x ->;exact Low).
exact(pm_low _(set_locals ls(dec_clock st))(fun x=>x=a)LowH C Me Qc Dg Gl Ee LowH8 in_wn in_wn_neutral in_wn_disp Wfs Wsc(fun g H=>H)Tab Res MS ResL
ltac:(intros ? ? ? ? ? ? ? A Wg Nc H En x ->;exact(LS _ _ _ _ _ _ _ A Wg Nc H En))ArenaCM Arena Sites _ u v(av_root _ _ _)Ready Run a eq_refl).
Qed.
(* top_message_run_frames_at for a matched wrapper entry: the process_message calls are
   discharged by process_message_word from their per-call readiness; the
   process_create_message calls stay an explicit premise. *)
End Qz101a.

Module Qz101b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qzc4 Qz9c Qz9d Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6 Qzb4 Qz12c.

Import Qzb0 Qzc7 Qz1db Qz1d5.
Import Qz345 Qz25e.
Import Qz137 Qz346 Qz344 Qz8e.
Import Qz347 Qz1e2 Qza1 Qza2.
Import Qz348 Qz349 Qz311 Qz1e3 Qz1d1 Qz1e Qz2c4 Qz1d0 Qz112.
Import Qz34a Qz2d0 Qz171.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c Qz9b.
Import Qz86e Qz3c6 Qz7d6 Qz15 Qz5ed Qz377 Qz26 Qz7da Qz7d9.
Import SourceSemantics Parameters.
Import alignment.
Import Qz34d Qza0 Qz1dd Qz1a0 Qz5ec Qz45f Qz3c6.
Import ffi.
Import Qz353 Qz351 Qz350 Qz9e8 Qzd9c Qz4b2 Qz4b1 Qz4b6.
Import Qzd9d Qz33b Qz1008 Qz30f.
Open Scope N_scope.
(* In the message wrapper the only lexical path to a process_create_message call is to_create,
   through the routing If. When the message's target cell msg+24 holds a word >= sourceBase at
   entry, the guard is 0 there, so no top-level reached state calls process_create_message. *)
Fixpoint lex(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with
|[]=>Some p|d::r=>match descend d p with Some q=>lex r q|None=>None end end.
Fixpoint mark_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then [[]] else [])++match p with
|Seq a b=>map(cons seq_first)(mark_paths mark a)++map(cons seq_second)(mark_paths mark b)
|If _ a b=>map(cons conditional_yes)(mark_paths mark a)++map(cons conditional_no)(mark_paths mark b)
|Dec _ _ _ a=>map(cons declaration_tail)(mark_paths mark a)
|DecCall _ _ _ _ a=>map(cons binding_tail)(mark_paths mark a)
|_=>[] end.
Lemma mark_paths_sound mark ds:forall p q,lex ds p=Some q ->mark q=true ->List.In ds(mark_paths mark p).
Proof.
induction ds as[|d r IH];intros p q L M.
- injection L as E;subst q;destruct p;cbn [mark_paths];rewrite M;left;reflexivity.
- cbn [lex] in L;destruct(descend d p)as[b|]eqn:D;[|discriminate L].
destruct d,p;cbn [descend] in D;try discriminate D;injection D as <-;cbn [mark_paths];apply in_or_app;right;
first[apply in_map;exact(IH _ _ L M)
|apply in_or_app;left;apply in_map;exact(IH _ _ L M)
|apply in_or_app;right;apply in_map;exact(IH _ _ L M)].
Qed.
Section Follow.
Context {F:Type}.
Lemma follows_lex ds:forall p(s:state 64 F) q t,follows_route ds p s q t ->lex ds p=Some q.
Proof.
induction ds as[|d r IH];intros p s q t Fo;[destruct Fo as[-> _];reflexivity|].
destruct Fo as(b & u & D & _ & Rest);cbn [lex];rewrite D;exact(IH _ _ _ _ Rest).
Qed.
Lemma follows_snoc ds:forall p(s:state 64 F) q t d b u,follows_route ds p s q t ->descend d q=Some b ->child_run q t b u ->
follows_route(ds++[d])p s b u.
Proof.
induction ds as[|e r IH];intros p s q t d b u Fo D C.
- destruct Fo as[-> ->];exists b,u;split;[exact D|split;[exact C|split;reflexivity]].
- destruct Fo as(c & v & E & Cv & Rest);exists c,v;split;[exact E|split;[exact Cv|exact(IH _ _ _ _ _ _ _ Rest D C)]].
Qed.
Lemma top_follows root(s:state 64 F) p st:top_reached root s p st ->exists ds,follows_route ds root s p st.
Proof.
induction 1 as[|p q s0 _ IH|p q s0 u _ IH E|g p q s0 w _ IH E|x sh e p s0 val _ IH E Sh|key sh f args q s0 body ls rt val u _ IH En Run S1 S2].
- exists [];split;reflexivity.
- destruct IH as(ds & Fo);exists(ds++[seq_first]);exact(follows_snoc _ _ _ _ _ seq_first _ _ Fo eq_refl(seq_left_run _ _ _)).
- destruct IH as(ds & Fo);exists(ds++[seq_second]);exact(follows_snoc _ _ _ _ _ seq_second _ _ Fo eq_refl(seq_right_run _ _ _ _ E)).
- destruct IH as(ds & Fo);pose proof(branch_run g p q s0 w E)as Br.
destruct(negb(bool_decide(w=n2w 0)));[exists(ds++[conditional_yes]);exact(follows_snoc _ _ _ _ _ conditional_yes _ _ Fo eq_refl Br)|exists(ds++[conditional_no]);exact(follows_snoc _ _ _ _ _ conditional_no _ _ Fo eq_refl Br)].
- destruct IH as(ds & Fo);exists(ds++[declaration_tail]);exact(follows_snoc _ _ _ _ _ declaration_tail _ _ Fo eq_refl(dec_run _ _ _ _ _ _ E Sh)).
- destruct IH as(ds & Fo);exists(ds++[binding_tail]);exact(follows_snoc _ _ _ _ _ binding_tail _ _ Fo eq_refl(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)).
Qed.
Lemma seq_child(a b c:prog 64)(s u:state 64 F):child_run(Seq a b)s c u ->(c=a /\u=s) \/(c=b /\evaluate(a,s)=(None,u)).
Proof. inversion 1;subst;auto. Qed.
Lemma if_child g(a b c:prog 64)(s u:state 64 F):child_run(If g a b)s c u ->
exists w,eval s g=Some(ValWord w) /\c=(if negb(bool_decide(w=n2w 0))then a else b) /\u=s.
Proof. inversion 1;subst;eauto. Qed.
End Follow.
Definition selects_create(p:prog 64):bool:=match p with
|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_create_message")|_=>false end.
Example create_paths:mark_paths selects_create message_wrapper=[to_create].
Proof. vm_compute;reflexivity. Qed.
Example route_parts:create_branch<>process_call /\If route_guard create_branch process_call<>frame_results.
Proof. split;vm_compute;discriminate. Qed.
Theorem wrapper_create_unreached {F}(en st:state 64 F) msg ptr p args:
code en=guest_table ->has_word en(strlit "msg")msg ->allocated_region en msg ->
gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_create_message")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:selects_create p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [selects_create];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite create_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_yes;binding_tail;seq_second])route_body en p st)in Fo.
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
End Qz101b.

Module Qz101c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qz4b2 Qz4b6 Qz137 Qz311.
Import Qzd9c.
Import Qzde4 Qz957 Qz257 Qz101b Qz1008 Qz30f.
Open Scope N_scope.
(* The process_message call of the message wrapper: its only lexical path is to_ordinary, through
   the allocated prefix (alloc, clear, frame := 0) and the routing If. The callee entry keeps the
   msg word, the transported arena pointers, the memory below hp, and every global key that
   alloc and trap_with never assign (ev, cur_cont, evm_empty). *)
Definition alloc_closure:=call_closure 5000 [] [strlit "alloc"].
Definition in_alloc f:=existsb(fun g=>bool_decide(g=f))alloc_closure.
Definition alloc_key key:=List.forallb(Qz257.entry_ok key in_alloc)(functions guestAst)=true.
Example alloc_keys:alloc_key(strlit "evm_empty") /\alloc_key(strlit "ev") /\alloc_key(strlit "cur_cont") /\in_alloc(strlit "alloc")=true.
Proof. unfold alloc_key;vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_keeps_key {F} key(Ok:alloc_key key)(s t:state 64 F)q hp fp sp:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->follows_route out_path route_body s q t ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C P O H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz1d0.entry_call _ _ _ _ _ _,Body:evaluate(?pb,?sb)=(Some(panSem.Return _),_) |- _=>
pose proof(run_keeps_key key in_alloc Ok(pb,sb)C(allowed_callee key in_alloc Ok _ _ _ _ _ _ C Enter(proj2(proj2(proj2 alloc_keys))))_ _ Body)as KA;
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
unfold frame_local in Decl;inversion Decl;subst;cbn[set_var set_locals globals];rewrite Glob;exact KA.
Qed.
Definition process_mark(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_message")|_=>false end.
Example ordinary_paths:mark_paths process_mark message_wrapper=[to_ordinary].
Proof. vm_compute;reflexivity. Qed.
Lemma process_message_table:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(function_body guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem process_call_entry {F}(en st:state 64 F) m ptr hp fp sp p args pc ls sh:
code en=guest_table ->has_word en(strlit "msg")m ->arena_pointers en hp fp sp ->ordered_arenas hp fp sp ->w2n m+176<=w2n hp ->
gas_cell en m 24=panSem.Word ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->Qz1d0.entry_call st(strlit "process_message")args pc ls sh ->
let e:=set_locals ls(dec_clock st) in
pc=function_body guestFn_process_message /\has_word e(strlit "msg")m /\
arena_pointers e(heap_next hp(n2w 96))fp sp /\ordered_arenas(heap_next hp(n2w 96))fp sp /\
(forall a,w2n a+8<=w2n hp ->memory e a=memory en a) /\
(forall key,alloc_key key ->FLOOKUP(globals e)key=FLOOKUP(globals en)key).
Proof.
intros C Msg P O Fit Cell R Here Entry e.
pose proof(path_code _ _ C _ _(top_reached_reached R))as Cs.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:process_mark p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [process_mark];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite ordinary_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_no])route_body en p st)in Fo.
destruct(follows_app _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
assert(Region:allocated_region en m)by(exists hp,fp,sp;auto).
destruct(output_prefix_target en u b m ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct(output_prefix_heap en u route_site hp fp sp C P O Pre)as(Pu & Ou & _ & Keep).
pose proof(fun key Ok=>prefix_keeps_key key Ok en u route_site hp fp sp C P O Pre)as Gk.
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & <- & <-).
rewrite(proj2 wrapper_route)in D1,C1;cbn [descend] in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exfalso;exact(proj2 route_parts E)].
cbn [descend] in D2;injection D2 as <-.
destruct(if_child _ _ _ _ _ _ C2)as(w & _ & _ & ->).
cbn [process_call calls_here] in Here;destruct Here as[_ <-].
pose proof Entry as(vs & Args & L & _).
cbn [extra.OPT_MMAP eval]in Args;unfold has_word in Mu;rewrite Mu in Args;injection Args as <-.
unfold lookup_code in L;rewrite Cs,process_message_table in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as Pc Ls _;subst pc ls.
split;[reflexivity|split].
- unfold e,has_word;cbn [locals set_locals].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- split;[exact Pu|split;[exact Ou|split]];[intros a Lo;exact(Keep a Lo)|intros key Ok;exact(Gk key Ok)].
Qed.
Import Qz1019 Qzefa Qz2d0 Qz12c Qz2ef.
Import Parameters.
(* The message fields the open path reads, stated at the wrapper entry. *)
Definition entry_message_fields {F}(en:state 64 F)(m:word 64):=exists len gas bank oev ocont,
FLOOKUP(globals en)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ocont) /\empty_word en /\
gas_cell en m 120=panSem.Word len /\gas_cell en m 40=panSem.Word gas /\gas_cell en m 48=panSem.Word bank.
Theorem process_entry_ready {F}(en st:state 64 F) m ptr p args pc ls sh:
mapped en ->has_word en(strlit "msg")m ->allocated_region en m ->gas_cell en m 24=panSem.Word ptr ->entry_message_fields en m ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->Qz1d0.entry_call st(strlit "process_message")args pc ls sh ->
pc=function_body guestFn_process_message /\pm_open_ready(set_locals ls(dec_clock st)) /\empty_shaped(set_locals ls(dec_clock st)).
Proof.
intros M Msg(hp & fp & sp & P & O & Fit)Cell(len & gas & bank & oev & ocont & Ev & Cc & (w & Em) & Len & Gas & Bank)R Here Entry.
destruct(process_call_entry en st m ptr hp fp sp p args pc ls sh(proj1 M)Msg P O Fit Cell R Here Entry)as(Pc & Me & Pe & Oe & Keep & Gk).
destruct alloc_keys as(Ke & Kv & Kc & _).
pose proof(w2n_lt hp)as Hl.
assert(Field:forall k,k<=168 ->gas_cell(set_locals ls(dec_clock st))m k=gas_cell en m k).
{ intros k Kb;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
pose proof(path_mapped _ _ _ _ M(top_reached_reached R))as Ms.
split;[exact Pc|split].
- split;[exact Ms|].
exists m,(heap_next hp(n2w 96)),fp,sp,len,gas,bank,oev,ocont.
split;[exact Me|split;[exact Pe|split;[|split;[rewrite(Gk _ Kv);exact Ev|split;[rewrite(Gk _ Kc);exact Cc|]]]]].
+ exact Oe.
+ pose proof Oe as(_ & _ & Sf & _);destruct O as(_ & Hs & _);split;[left;lia|split;[lia|]].
rewrite !Field by lia;split;[exact Len|split;[exact Gas|split;[exact Bank|]]].
exists w;rewrite(Gk _ Ke);exact Em.
- exists(ValWord w);split;[rewrite(Gk _ Ke);exact Em|reflexivity].
Qed.
End Qz101c.

Module Qz101d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa.
Import Qz7cd Qz2d4 Qz248 Qz7ad Qz337 Qz9e8 Qz1008 Qz30f Qz348 Qz1e Qz2ef Qzaf.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached open sites Seq q after_open of a run nested in the source run.
   Every such q is the frame_open call (no other node has after_open as its tail), and the
   paired source traversal gives ordered arenas at any frame_open site whose clock is at least
   the level L of the release facts. *)
Definition open_call(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition other_open(p:prog 64):bool:=match p with
|Seq q(Seq panLang.Skip(Seq panLang.Skip(DecCall k _ f [] _)))=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&negb(open_call(Seq q panLang.Skip))|_=>false end.
Example open_tables:forallb(excluded_entry open_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry open_call init_only)(functions guestAst)=true /\excludes_site open_call init_only first_initializer=true /\
forallb(excluded_entry other_open(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma other_open_site q:other_open(Seq q after_open)=negb(open_call(Seq q after_open)).
Proof.
unfold other_open,after_open,resume_setup.
replace(bool_decide(strlit "snapshot"=strlit "snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
replace(bool_decide(strlit "state_snapshot"=strlit "state_snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
destruct q;reflexivity.
Qed.
Theorem nested_open_arenas {F}(start e:state 64 F) pc L:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start L ->saved_pair_words Qz15.entry_call start L ->
reached Qz15.entry_call start pc e ->excludes_site other_open(fun _=>true)pc=true ->
forall q u,reached pc e(Seq q after_open)u ->L<=clock u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root X q u Path Low.
destruct open_tables as(T1 & T2 & T3 & T4).
pose proof(path_code _ _(proj1 M)_ _ Root)as Ce.
pose proof(excluded_reach other_open(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite other_open_site in Off;apply Bool.negb_false_iff in Off.
exact(paired_source_arena open_call start u(Seq q after_open)L T1 T2 eq_refl eq_refl T3
ltac:(intro tag;destruct tag;reflexivity) ltac:(intros tag tail;destruct tag;vm_compute;reflexivity)
M B U P Off(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
Example process_open_excluded:excludes_site other_open(fun _=>true)(function_body guestFn_process_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma open_site_call {F}(e u:state 64 F) pc q:code e=guest_table ->excludes_site other_open(fun _=>true)pc=true ->
reached pc e(Seq q after_open)u ->exists kind args,q=panLang.Call kind(strlit "frame_open")args.
Proof.
intros Ce X Path;destruct open_tables as(_ & _ & _ & T4).
pose proof(excluded_reach other_open(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite other_open_site in Off;apply Bool.negb_false_iff in Off.
destruct q;try discriminate Off;cbn [open_call] in Off;apply bool_decide_spec in Off;subst;eauto.
Qed.
End Qz101d.

Module Qz101e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa.
Import Qz7cd Qz2d4 Qz248 Qz7ad Qz337 Qz9e8 Qz1008 Qz30f Qz348 Qz1e Qz2ef Qzaf.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached child_message call nodes of a run nested in the source run, from
   the paired source traversal, for states whose clock is at least the release level L. *)
Definition cm_call(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example cm_call_tables:forallb(excluded_entry cm_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry cm_call init_only)(functions guestAst)=true /\excludes_site cm_call init_only first_initializer=true /\
cm_call Qz15.entry_call=false /\cm_call(Seq first_initializer after_mem_init)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem cm_call_arenas {F}(start e:state 64 F) pc L p s args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start L ->saved_pair_words Qz15.entry_call start L ->
reached Qz15.entry_call start pc e ->reached pc e p s ->calls_here p(strlit "child_message")args ->L<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct cm_call_tables as(T1 & T2 & T3 & T4 & T5).
assert(Obs:cm_call p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [cm_call];apply bool_decide_spec;reflexivity. }
exact(paired_source_arena cm_call start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity) ltac:(intros tag tail;destruct tag;reflexivity)
M B U P Obs(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
End Qz101e.

Module Qz101f.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1d0 Qz7d9.
Open Scope N_scope.
Local Opaque evaluate.
(* A TimeOut at a reached child is the root's result. *)
Local Ltac resume_entry H :=
destruct H as (vs & Args & Lookup & Nonzero);
rewrite Args, Lookup, (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
Lemma child_abort {F} x p (s:state 64 F) q u:x=TimeOut \/x=Error ->
child_run p s q u ->fst(evaluate(q,u))=Some x ->fst(evaluate(p,s))=Some x.
Proof.
intros X Edge T;destruct X as[->| ->];(
destruct Edge;rewrite(evaluate_eqn _);cbn [evaluate_body];try rewrite fix_clock_evaluate;
[rewrite H,(proj2(bool_decide_spec _)H0);
change(set_var x val s)with(set_locals(locals s |+ (x,val))s) in T;
destruct(evaluate(p,set_locals(locals s |+ (x,val))s));exact T
|destruct(evaluate(p,s))as[[res|]next];cbn [fst] in T|-*;[exact T|discriminate T]
|rewrite H;exact T
|rewrite H;cbn [ValWord];destruct(negb _);exact T
|resume_entry H;
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn [fst] in T;[|discriminate T];
injection T as ->;destruct kind as[[[[k name]|]handler]|];reflexivity
|resume_entry H;
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn [fst] in T;[|discriminate T];
injection T as ->;reflexivity
|rewrite H;cbn [ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];
rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn [negb];
destruct(evaluate(p,dec_clock s))as[[res|]next];cbn [fst] in T;[|discriminate T];injection T as ->;reflexivity
|rewrite H;cbn [ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];
rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn [negb];rewrite H2;destruct H3 as[->| ->];exact T
|resume_entry H;rewrite H0;
rewrite(proj2(bool_decide_spec _)eq_refl),H1;
rewrite(proj2(bool_decide_spec _)H2),H3;exact T
|resume_entry H;rewrite H0;
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);
destruct(evaluate(q,_))eqn:E;cbn [fst] in T|-*;exact T]).
Qed.
Theorem reached_abort {F} x root(start:state 64 F) p s:x=TimeOut \/x=Error ->
reached root start p s ->fst(evaluate(p,s))=Some x ->fst(evaluate(root,start))=Some x.
Proof. intros X;induction 1;intro T;[exact T|exact(IHreached(child_abort _ _ _ _ _ X H0 T))]. Qed.
(* A reached call site of a returning run has a nonzero clock and consumes a tick. *)
Theorem reached_call_slack {F} root(start t:state 64 F) v p s kind f args:
evaluate(root,start)=(Some(Return v),t) ->reached root start(Seq(panLang.Call kind f args)p)s ->clock t<clock s.
Proof.
intros Run R.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(Seq(panLang.Call kind f args)p,s))<>Some x).
{ intros x X Tc;pose proof(reached_abort _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn [fst] in Root;destruct X as[->| ->];discriminate Root. }
assert(Unf:forall w,evaluate(panLang.Call kind f args,s)=w ->fst(evaluate(Seq(panLang.Call kind f args)p,s))=
match w with(None,s1)=>fst(evaluate(p,s1))|(r,_)=>r end).
{ intros w Ew;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Ew;destruct w as[[r|]x];reflexivity. }
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
- exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite(Unf(Some TimeOut,empty_locals s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
- assert(E:Qz1d0.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
Import Qz30f.
(* Any reached call node (Call or DecCall) of a returning run consumes a tick. *)
Theorem reached_calls_slack {F} root(start t:state 64 F) v p s f args:
evaluate(root,start)=(Some(Return v),t) ->reached root start p s ->calls_here p f args ->clock t<clock s.
Proof.
intros Run R Here.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(p,s))<>Some x).
{ intros x X Tc;pose proof(reached_abort _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn [fst] in Root;destruct X as[->| ->];discriminate Root. }
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->].
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+ exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
+ assert(E:Qz1d0.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+ exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
+ assert(E:Qz1d0.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
End Qz101f.

Module Qz1020.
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
Import Qz852 Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qz5d7 Qz257 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz248 Qz45e Qz96 Qz256 Qz342 Qz26 Qz30a Qz5d6 Qz5d4 Qz5d5 Qz30c Qz3c6 Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz11 Qz422 Qz424 Qz428 Qz1e Qz7f3 Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd5 Qzd28 Qz348 Qz7b4 Qz5d8 Qzff9 Qz2ef Qz7ca Qz5d1 Qz795 Qz1dd Qz7d9 Qz30f Qz7ce Qz1d0 Qz9c8 Qz7d0 Qza0 Qza1 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qz1e3 Qzd81 Qz7d6 Qz969 Qz15 Qz850 Qz7ae Qz7d2 Qz7b0 Qz7f0 Qz1a0 Qz1009 Qz1008 Qz100a Qz1e2 Qz1de Qz255 Qz5cb Qz9b Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa. Import Qzf09 Qz100d Qz101e Qz101f.
Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz1d7. Import Qz98 Qz8e. Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1. Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5. Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8 Qz1019 Qz1008 Qz348.
Import Qz101a.
Import Parameters.
Import Qz101b Qz4b2 Qz101c.
Import Qz101d Qz9e8.
Open Scope N_scope.
(* The Arena obligation from the paired source traversal. Clients supply either a strict clock
   slack at the open sites inside the process_message call, or lower+1 <= clock ret. *)
Definition process_core_obligations {F}(pc:prog 64)(e:state 64 F)(a:word 64):=
marked_w pc e /\low_w pc e a /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc' ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v).
Lemma wrapper_callee_reached {F}(en st:state 64 F) p f args pc ls sh:
top_reached message_wrapper en p st ->calls_here p f args ->Qz1d0.entry_call st f args pc ls sh ->
reached message_wrapper en pc(set_locals ls(dec_clock st)).
Proof.
intros R Here Entry;eapply reached_child;[exact(top_reached_reached R)|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)].
Qed.




(* General wrapper: every open site inside the process_message call is a reached frame_open call
   of the returning wrapper run, so the run's final clock is strictly below the site's. *)
End Qz1020.

Module Qz1021.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa.
Import Qz7cd Qz2d4 Qz248 Qz7ad Qz337 Qz9e8 Qz1008 Qz30f Qz348 Qz1e Qz2ef Qzaf.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached start_child call nodes of a run nested in the source run, from
   the paired source traversal, for states whose clock is at least the release level L. *)
Definition start_call(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "start_child")|_=>false end.
Example start_call_tables:forallb(excluded_entry start_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry start_call init_only)(functions guestAst)=true /\excludes_site start_call init_only first_initializer=true /\
start_call Qz15.entry_call=false /\start_call(Seq first_initializer after_mem_init)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem start_call_arenas {F}(start e:state 64 F) pc L p s args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start L ->saved_pair_words Qz15.entry_call start L ->
reached Qz15.entry_call start pc e ->reached pc e p s ->calls_here p(strlit "start_child")args ->L<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct start_call_tables as(T1 & T2 & T3 & T4 & T5).
assert(Obs:start_call p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [start_call];apply bool_decide_spec;reflexivity. }
exact(paired_source_arena start_call start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity) ltac:(intros tag tail;destruct tag;reflexivity)
M B U P Obs(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
End Qz1021.

Module Qz1022.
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
Import Qz852 Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qz5d7 Qz257 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz248 Qz45e Qz96 Qz256 Qz342 Qz26 Qz30a Qz5d6 Qz5d4 Qz5d5 Qz30c Qz3c6 Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz11 Qz422 Qz424 Qz428 Qz1e Qz7f3 Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd5 Qzd28 Qz348 Qz7b4 Qz5d8 Qzff9 Qz2ef Qz7ca Qz5d1 Qz795 Qz1dd Qz7d9 Qz30f Qz7ce Qz1d0 Qz9c8 Qz7d0 Qza0 Qza1 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qz1e3 Qzd81 Qz7d6 Qz969 Qz15 Qz850 Qz7ae Qz7d2 Qz7b0 Qz7f0 Qz1a0 Qz1009 Qz1008 Qz100a Qz1e2 Qz1de Qz255 Qz5cb Qz9b Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa. Import Qzf09 Qz100d.
Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz1d7. Import Qz98 Qz8e. Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1. Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5. Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8 Qz1019 Qz1008 Qz348.
Import Qz101a.
Import Parameters.
Import Qz101b Qz4b2.

Import Qz1020 Qz101c Qz101d Qz101f Qz1021 Qz257 Qz9e8.
Open Scope N_scope.
(* The start_child site readiness inside the process_message call, discharged:
   mapped by path_mapped, evm_empty kept (only evm_init and main can assign it), and
   scratchStart <= child_mem_mark from the arenas at the call (paired source traversal plus the
   call's clock slack in the returning wrapper run). Only the residual store obligations remain. *)
Definition empty_keep_allow(f:funname):bool:=negb(bool_decide(f=strlit "evm_init")) && negb(bool_decide(f=strlit "main")).
Example empty_kept:List.forallb(Qz257.entry_ok(strlit "evm_empty")empty_keep_allow)(functions guestAst)=true /\
Qz257.keeps_key(strlit "evm_empty")empty_keep_allow(function_body guestFn_process_message)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition process_residuals {F}(pc:prog 64)(e:state 64 F)(a:word 64):=marked_w pc e /\low_w pc e a.
Lemma wrapper_process_residual_core {F}(start en ret:state 64 F) out lower mw ptr p st args pc ls sh cell:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start message_wrapper en ->lower<=clock ret ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
has_word en(strlit "msg")mw ->allocated_region en mw ->gas_cell en mw 24=panSem.Word ptr ->
entry_message_fields en mw ->top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz1d0.entry_call st(strlit "process_message")args pc ls sh ->
process_residuals pc(set_locals ls(dec_clock st))cell ->process_core_obligations pc(set_locals ls(dec_clock st))cell.
Proof.
intros M B Prior Saved Enter Time Run Msg Region Cell Fields R Here Entry (Rm & Rl).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split;[exact Rm|split;[exact Rl|]].
intros base oev ocont p' s args' pc' ls' sh' rec ev Path Here' Entry' Placed Order c v m La.
destruct(process_entry_ready en st mw ptr p args pc ls sh Me Msg Region Cell Fields R Here Entry)as(Pc & Ready & _).
destruct Ready as(Map & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ew).
assert(Ce:code(set_locals ls(dec_clock st))=guest_table)by exact(proj1 Map).
pose proof(reached_trans _ _ _ _ _ _(wrapper_callee_reached en st p _ args pc ls sh R Here Entry)Path)as Rw.
split;[exact(path_mapped _ _ _ _ Map Path)|split].
- destruct Ew as(w & Gw);exists w.
destruct empty_kept as(Ek & Kp).
rewrite <-Pc in Kp.
pose proof(proj2(reached_keeps_key(strlit "evm_empty")empty_keep_allow Ek pc _ p' s Ce Kp Path))as G.
change(FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w));rewrite G;exact Gw.
- pose proof(reached_calls_slack _ _ _ _ _ _ _ _ Run Rw Here')as Strict.
destruct(start_call_arenas start(set_locals ls(dec_clock st))pc(lower+1)p' s args' M B Prior Saved
(reached_trans _ _ _ _ _ _ Enter(wrapper_callee_reached en st p _ args pc ls sh R Here Entry))Path Here' ltac:(lia))
as(hp & fp & sp & (_ & Fp & _) & Ord).
destruct La as(_ & _ & _ & _ & _ & Fv & _);rewrite Fp in Fv;injection Fv as ->.
unfold ordered_arenas in Ord;lia.
Qed.
End Qz1022.

Module Qz1023.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 Qz30f.
Import Parameters.
Import alignment.
Import LowCells Qz255 Qzf08 Qz79f Qz248.
Import list.
Import alist.
Import Qzf09.
Open Scope N_scope.
(* Layered families: stores outside W0 calls split into those outside W0 and W calls, and those
   inside a W call reached outside both. Summaries for the W calls then reduce the residual
   obligations relative to W0 u W to those relative to W0. *)
Section Layer.
Context {F:Type}(W0 W:funname->bool).








End Layer.
End Qz1023.

Module Qz1024.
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
Import Qz852 Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qz5d7 Qz257 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz248 Qz45e Qz96 Qz256 Qz342 Qz26 Qz30a Qz5d6 Qz5d4 Qz5d5 Qz30c Qz3c6 Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz11 Qz422 Qz424 Qz428 Qz1e Qz7f3 Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd5 Qzd28 Qz348 Qz7b4 Qz5d8 Qzff9 Qz2ef Qz7ca Qz5d1 Qz795 Qz1dd Qz7d9 Qz30f Qz7ce Qz1d0 Qz9c8 Qz7d0 Qza0 Qza1 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qz1e3 Qzd81 Qz7d6 Qz969 Qz15 Qz850 Qz7ae Qz7d2 Qz7b0 Qz7f0 Qz1a0 Qz1009 Qz1008 Qz100a Qz1e2 Qz1de Qz255 Qz5cb Qz9b Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz1d7. Import Qz98 Qz8e. Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1. Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5. Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8 Qz1019 Qz1008 Qz348.
Import Qz101a.
Import Parameters.
Import Qz101b Qz4b2.

Import Qz1020 Qz101c Qz101d Qz101f Qz1021 Qz257 Qz9e8.
Import Qz1022 Qzf09 Qz100e.
Import Qz100f Qz1023 Qz100d.
Open Scope N_scope.
(* The writer family {memzero, msg_new_scratch}. *)
Definition w2(f:funname):bool:=memzero_w f || msg_scratch_w f.












(* process_residuals_w2 was replaced by process_residuals_w4 (option (b): the marked summaries take scratch_order at the call). *)
End Qz1024.

Module Qz1025.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz255 Qz256 Qz13b Qz1d0 Qz459.

Import Qz79f Qz7a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* memcpy with the destination range on either side of the protected word. *)
Theorem separate_copy_block {F} d p:copy_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [copy_store single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
cbn [eval] in Read;destruct(eval s src) as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn [mem_load_f] in Read;destruct(classical_dec _) in Read;try discriminate Read.
destruct(is_wf_shape (structs s) One) in Read;try discriminate Read;injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.
Definition sep_write_prefix {F} dst size addr p := @copy_prefix F dst size p /\
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr p s.
Lemma sep_copy_loop {F} dst size addr full d p:
copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->
@sep_write_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply copy_loop_no_return,Ordinary|exact(copy_loop_segment dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(separate_copy_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.
Lemma sep_write_seq {F} dst size addr p q:@sep_write_prefix F dst size addr p -> @sep_write_prefix F dst size addr q ->
@sep_write_prefix F dst size addr(Seq p q).
Proof.
intros(P & L)(Q & R);split;[exact(copy_prefix_seq _ _ _ _ P Q)|].
intros s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma sep_write_if {F} dst size addr g p:@sep_write_prefix F dst size addr p -> @sep_write_prefix F dst size addr(If g p Skip).
Proof.
intros(P & S);split;[exact(copy_prefix_if _ _ _ _ P)|].
intros s Cur;apply safe_write_if;[exact(S s Cur)|apply safe_simple_write;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma sep_write_tail {F} dst size addr p q:@sep_write_prefix F dst size addr p ->
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr q s) ->
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr(Seq p q)s.
Proof. intros(P & L) R s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem memcpy_separate_range {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->table_writes_separate(function_body guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") memcpy_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(sep_write_tail dst size addr).
2:{ apply sep_write_tail;[|apply sep_write_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(sep_copy_loop dst size addr true 8)|apply(sep_copy_loop dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply sep_write_if,sep_write_seq.
all:first [apply(sep_copy_loop dst size addr true 32)|apply(sep_copy_loop dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qz1025.

Module Qz1026.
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
Import Qz852 Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qz5d7 Qz257 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz248 Qz45e Qz96 Qz256 Qz342 Qz26 Qz30a Qz5d6 Qz5d4 Qz5d5 Qz30c Qz3c6 Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz11 Qz422 Qz424 Qz428 Qz1e Qz7f3 Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd5 Qzd28 Qz348 Qz7b4 Qz5d8 Qzff9 Qz2ef Qz7ca Qz5d1 Qz795 Qz1dd Qz7d9 Qz30f Qz7ce Qz1d0 Qz9c8 Qz7d0 Qza0 Qza1 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qz1e3 Qzd81 Qz7d6 Qz969 Qz15 Qz850 Qz7ae Qz7d2 Qz7b0 Qz7f0 Qz1a0 Qz1009 Qz1008 Qz100a Qz1e2 Qz1de Qz255 Qz5cb Qz9b Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz1d7. Import Qz98 Qz8e. Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1. Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5. Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8 Qz1019 Qz1008 Qz348.
Import Qz101a.
Import Parameters.
Import Qz101b Qz4b2.

Import Qz1020 Qz101c Qz101d Qz101f Qz1021 Qz257 Qz9e8.
Import Qz1022 Qzf09 Qz100e.
Import Qz100f Qz1023 Qz100d.
Import Qz1024 Qz1025 Qz100c Qz1d6.
Import list.
Import alist.
Open Scope N_scope.
(* The memcpy family member and the family {memzero, msg_new_scratch, memcpy}. *)
Definition memcpy_w(f:funname):bool:=bool_decide(f=strlit "memcpy").
Lemma memcpy_table:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Definition memcpy_avoids {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d src n,
extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma memcpy_summary {F}(s:state 64 F) args q ls rt a:code s=guest_table ->entry_call s(strlit "memcpy")args q ls rt ->
memcpy_avoids s args a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Proof.
intros C(vs & A & L & _)Ok.
unfold lookup_code in L;rewrite C,memcpy_table in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn [List.map] in B.
destruct(rel_cons _ _ _ _ B)as(y0 & r0 & -> & S0 & B0);destruct(rel_cons _ _ _ _ B0)as(y1 & r1 & -> & S1 & B1).
destruct(rel_cons _ _ _ _ B1)as(y2 & r2 & -> & S2 & B2);rewrite(rel_nil _ _ B2)in A.
cbn [snd] in S0,S1,S2;destruct(shaped_one y0(eq_sym S0))as(d & ->);destruct(shaped_one y1(eq_sym S1))as(sr & ->);
destruct(shaped_one y2(eq_sym S2))as(n & ->).
destruct(Ok d sr n A)as(Fit & Room & Sep).
apply(memcpy_separate_range _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];
unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
Definition w3(f:funname):bool:=w2 f || memcpy_w f.












(* process_residuals_w3 was replaced by process_residuals_w4 (option (b): the marked summaries take scratch_order at the call). *)
End Qz1026.

Module Qz1027.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzfe0 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe5 Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfd5 Qzfb3.
Import Qzfe8 SiteEm Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qzfc9 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Reusable heap-writer rule in run-level form (a helper keeping the protected globals keeps pcore
   when its run keeps the protected cells), and the actual footprints of memcpy, st_be32 and st_be64
   under a destination-below-cur_cont site premise (as W4's bulk_below). *)


Lemma hcell_above(ev rec a:word 64):frame_record ev ->w2n rec+104<=w2n ev ->hcell ev a ->w2n rec+8<=w2n a.
Proof.
intros Fr B Ha;destruct(hcell_offsets ev a Ha)as(j & -> & J);pose proof(off_le ev Fr j ltac:(lia))as L.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Lemma two_word_entry {F}(x:state 64 F) f args p ls rt b(pv v:panSem.v 64):code x=guest_table ->
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(b,One)) ->entry_call x f args p ls rt ->
extra.OPT_MMAP(eval x)args=Some[pv;v] ->p=b /\FLOOKUP ls(strlit "p")=Some pv.
Proof.
intros C D(vs & A' & L & _)A;rewrite A in A';injection A' as <-.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
split;[reflexivity|cbn[ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.






(* The handler-step site theorem with the run-level heap rule. *)
Section CoreSites5.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Dd:decls_good dest_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Gd:good_locals dest_good start.
Hypothesis Es:empty_shaped start.
Hypothesis Fr:frame_record ev.
Hypothesis RawRes:forall de dv(s:state 64 F) dst v,reached root start(panLang.Store de dv)s ->ev_offset de=None ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F) dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapKeep:forall site f args(x:state 64 F) p ls rt o z,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
forall a,hcell ev a ->memory z a=memory x a.




End CoreSites5.
End Qz1027.

Module Qz1028.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzfe0 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe5 Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfd5 Qzfb3.
Import Qzfe8 SiteEm Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qzfc9 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz1027 Qz9b Qzaf Qzb0 Qz2e9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Destination bounds for the heap-helper footprints. An alloc result of size n ends at or below
   scratchStart (alloc's own limit check) when heap_ptr <= scratchStart at the call; an EVM-memory
   window [mem+off, mem+off+n) with off+n <= len ends at or below frame_mem_ptr. Both lie at or below
   cur_cont under the scratch order, which is the site premise of memcpy_hkeep/st_be*_hkeep. *)
Theorem alloc_dest {F}(x z:state 64 F) args b ls rt(nv:word 64) v:code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|].
change(w2n heap_limit)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.




(* The composed site facts: memcpy into an alloc block of the same size, and memcpy into the EVM window. *)
End Qz1028.

Module Qz1029.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzfe0 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe5 Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfd5 Qzfb3.
Import Qzfe8 SiteEm Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qzfc9 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1e4 Qzd5 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz1027 Qz9b Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1026.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Intra-procedural reach: child steps that stay in the current activation (no callee entry). *)
Inductive lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->lchild(Dec x sh e p)s p(set_var x val s)
| l_seql p q s:lchild(Seq p q)s p s
| l_seqr p q s u:evaluate(p,s)=(None,u) ->lchild(Seq p q)s q u
| l_branch g p q s w:eval s g=Some(ValWord w) ->lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s
| l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->lchild(While g p)s p(dec_clock s)
| l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
lchild(While g p)s(While g p)u
| l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->
is_valid_value s Local key exn=true ->lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
| l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->
lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Lemma lchild_child {F} p(s:state 64 F) q u:lchild p s q u ->child_run p s q u.
Proof. destruct 1;econstructor;eassumption. Qed.
Lemma child_cases {F} p(s:state 64 F) q u:child_run p s q u ->
lchild p s q u \/exists f args ls rt,calls_here p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
| lr0:lreach root start root start
| lrs p s q u:lreach root start p s ->lchild p s q u ->lreach root start q u.
Lemma lreach_reached {F} root(start:state 64 F) q u:lreach root start q u ->reached root start q u.
Proof. induction 1 as[|p s q u R IH L];[apply reached_root|exact(reached_child _ _ _ _ _ _ IH(lchild_child _ _ _ _ L))]. Qed.
(* Every reached node lies in the root activation or in the activation of some reached call. *)
Theorem activation_split {F} root(start:state 64 F) q u:reached root start q u ->
lreach root start q u \/exists p s f args b ls rt,reached root start p s /\calls_here p f args /\entry_call s f args b ls rt /\
lreach b(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply lr0.
- destruct(child_cases p s q u Edge)as[L|(f & args & ls & rt & Here & En & ->)].
+ destruct IH as[A|(p0 & s0 & f & args & b & ls & rt & R0 & H0 & E0 & A)];[left;exact(lrs _ _ _ _ _ _ A L)|].
right;exists p0,s0,f,args,b,ls,rt;repeat split;try assumption;exact(lrs _ _ _ _ _ _ A L).
+ right;exists p,s,f,args,q,ls,rt;repeat split;try assumption;apply lr0.
Qed.
Lemma lreach_code {F} root(start:state 64 F) q u:code start=guest_table ->lreach root start q u ->code u=guest_table.
Proof. intros C R;exact(path_code _ _ C _ _(lreach_reached _ _ _ _ R)). Qed.
(* The alloc tracker: env pairs (x,n) such that local x holds an alloc block of the size held in n. *)


Definition kl(pr:varname->bool)(env:list(varname*varname)):=filter(fun e=>pr(fst e)&&pr(snd e))env.
Definition neqv(y:varname)(k:varname):bool:=negb(bool_decide(k=y)).
Definition pmem(x n:varname)(env:list(varname*varname)):bool:=existsb(fun e=>bool_decide(fst e=x)&&bool_decide(snd e=n))env.
Definition ab_site(env:list(varname*varname))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "memcpy") then match args with [Var Local x;_;Var Local n]=>pmem x n env |_=>true end else true.
Definition envdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*varname)):=
let e':=kl(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [Var Local n]=>if bool_decide(n=y) then e' else(y,n)::e' |_=>e' end else e'.
Fixpoint ab(env:list(varname*varname))(p:prog 64):bool:=match p with
| Seq a b=>ab env a && ab(kl(fun k=>keeps_local k a)env)b
| If _ a b=>ab env a && ab env b
| While _ b=>ab(kl(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>ab(kl(neqv y)env)b
| DecCall y _ f args b=>ab_site env f args && ab(envdc y f args env)b
| panLang.Call o f args=>ab_site env f args && match o with Some(_,Some(_,(key,h)))=>ab(kl(neqv key)env)h |_=>true end
| _=>true end.








Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma neqv_true y k:neqv y k=true ->y<>k.
Proof. unfold neqv;intros H E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. Qed.








End Tracker.
End Qz1029.

Module Qz102a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import Qzfe8 SiteEm Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 CoreSites3 Qz1e4 Qzd5 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz1027 Qz9b Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1026 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* First-step decompositions of the intra-procedural reach. *)
Lemma lreach_first {F} p(s:state 64 F) q u:lreach p s q u ->(q=p /\u=s) \/exists r w,lchild p s r w /\lreach r w q u.
Proof.
induction 1 as[|p0 s0 q u R IH L];[left;auto|].
destruct IH as[(-> & ->)|(r & w & L0 & R0)];right;[exists q,u;split;[exact L|apply lr0]|exists r,w;split;[exact L0|exact(lrs _ _ _ _ _ _ R0 L)]].
Qed.
Lemma lreach_deccall {F} k sh f args tl(s:state 64 F) q u:lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl /\u=s) \/exists body ls rt val z,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|eassumption]]].
Qed.
Lemma lreach_seq {F} a b(s:state 64 F) q u:lreach(Seq a b)s q u ->
(q=Seq a b /\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach b w q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;assumption].
Qed.
Lemma lreach_if {F} g a b(s:state 64 F) q u:lreach(If g a b)s q u ->
(q=If g a b /\u=s) \/exists w,eval s g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)s q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists w0;split;assumption.
Qed.
Lemma lreach_plain {F} o f args(s:state 64 F) q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[(E & _)|(r & w & L & _)];[exact E|inversion L]. Qed.
Lemma lreach_plain2 {F} o f args(s:state 64 F) q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args /\u=s.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|inversion L]. Qed.
Lemma lreach_leaf {F} p(s:state 64 F) q u:(forall r w,~lchild p s r w) ->lreach p s q u ->q=p.
Proof. intros N R;destruct(lreach_first _ _ _ _ R)as[(E & _)|(r & w & L & _)];[exact E|destruct(N r w L)]. Qed.
(* State-keeping callees. *)
Lemma reader_keep {F}(s z:state 64 F) f args body ls rt r:arithmetic_reader 5 f=true ->code s=guest_table ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s /\globals z=globals s.
Proof.
intros Rd C(vs & _ & L & _)E;rewrite C in L.
pose proof(arithmetic_reader_sound 5 f Rd vs body ls rt L(set_locals ls(dec_clock s))z r C E)as MG.
exact(conj(f_equal fst MG)(f_equal snd MG)).
Qed.
Lemma pop_keep {F}(s z:state 64 F)(ev sp:word 64) body ls rt v:mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->entry_call s(strlit "stack_pop")[]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\(forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a) /\gas_cell z ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros M Fr Ev S En E.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Read:eval(set_locals ls(dec_clock s))(gas_load(strlit "ev")16)=Some(ValWord sp)).
{ apply(frame_slot_read _ ev 16 sp Ev);[apply(scalar_frame_access _ ev 16 Me Fr);[lia|reflexivity]|exact S]. }
destruct(stack_pop_frame(set_locals ls(dec_clock s))z ev sp v Ev Read E)as(G & S16 & Rest);exact(conj G(conj Rest S16)).
Qed.
Lemma cont_key {F}(s z:state 64 F) k v x:x<>k ->FLOOKUP(locals(set_var k v(set_locals(locals s)z)))x=FLOOKUP(locals s)x.
Proof. intro N;rewrite set_var_key by(intro E;exact(N(eq_sym E)));reflexivity. Qed.
Lemma cont_here {F}(s z:state 64 F) k v:FLOOKUP(locals(set_var k v(set_locals(locals s)z)))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma entry_locals {F}(s:state 64 F) f args body ls rt params b0 r0 vs:code s=guest_table ->
FLOOKUP guest_table f=Some(params,(b0,r0)) ->entry_call s f args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->
body=b0 /\ls=FEMPTY |++ ZIP(List.map fst params,vs).
Proof.
intros C D(vs' & A & L & _)A';rewrite A' in A;injection A as <-.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L;intros;subst;auto|discriminate L].
Qed.
Lemma if_raise_none {F} g x e(s t:state 64 F):evaluate(If g(Raise x e)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try(intro E;injection E as E _;discriminate E).
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[|intro E;injection E;intros;subst;reflexivity].
destruct(FLOOKUP _ _),(eval s e);try(intro E;injection E as E _;discriminate E);destruct(_ && _)%bool;intro E;injection E as E _;discriminate E.
Qed.
Ltac notsite Here:=cbn[calls_here]in Here;first[(let Hf:=fresh in destruct Here as[Hf _];discriminate Hf)|exact(False_ind _ Here)].
Section RdcWalk.
Context {F:Type}(e:state 64 F)(ev mem cur cap:word 64).
Definition Wst(g:fmap mlstring(panSem.v 64))(s:state 64 F):=code s=guest_table /\mapped s /\globals s=g /\
gas_cell s ev 24=panSem.Word mem /\gas_cell s ev 32=panSem.Word cur /\gas_cell s ev 40=panSem.Word cap.
Lemma W_reader g(s:state 64 F) f args b ls rt k v z:Wst g s ->arithmetic_reader 5 f=true ->entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Wst g(set_var k v(set_locals(locals s)z)) /\memory z=memory s.
Proof.
intros(C & M & G & C24 & C32 & C40)Rd En E;destruct(reader_keep s z f args b ls rt _ Rd C En E)as(Mz & Gz).
split;[|exact Mz].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(mapped_preserved _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold gas_cell;cbn[memory set_var set_locals];rewrite Mz;repeat split;assumption.
Qed.
Lemma W_pop g(s:state 64 F) b ls rt k v z sp0:Wst g s ->frame_record ev ->FLOOKUP g(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp0 ->entry_call s(strlit "stack_pop")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Wst g(set_var k v(set_locals(locals s)z)) /\gas_cell(set_var k v(set_locals(locals s)z))ev 16=panSem.Word(sp0-n2w 1)%w /\
memory z(ev+n2w 64)%w=memory s(ev+n2w 64)%w.
Proof.
intros(C & M & G & C24 & C32 & C40)Fr Ev S16 En E.
destruct(pop_keep s z ev sp0 b ls rt v M Fr ltac:(rewrite G;exact Ev)S16 En E)as(Gz & Rest & N16).
pose proof(off_ne ev Fr)as NO.
split;[|split;[exact N16|apply Rest;apply NO;lia]].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(mapped_preserved _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold gas_cell in *;cbn[memory set_var set_locals];rewrite !Rest by(apply NO;lia);repeat split;assumption.
Qed.
End RdcWalk.
Lemma mmap3 {A B}(f:A->option B) x0 x1 x2 y0 y1 y2:extra.OPT_MMAP f[x0;x1;x2]=Some[y0;y1;y2] ->f x0=Some y0 /\f x1=Some y1 /\f x2=Some y2.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2);intro H;try discriminate H;injection H as -> -> ->;auto. Qed.
Lemma no_lchild_leaf {F} p(s:state 64 F):match p with Raise _ _|panLang.Skip|panLang.Return _=>True|_=>False end ->forall r w,~lchild p s r w.
Proof. intros H r w L;destruct L;contradiction. Qed.


(* The memcpy footprint at op_returndatacopy's copy site. *)
End Qz102a.

Module Qz102b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Import Qz3e3 Qz3f2 Qz2c0.
Import Qz778 Qz1dd Qz77b Qz77a Qz1d1.
Import Qz77c Qz3e0 Qz3e7 Qz3e5.

Import Parameters.
Import Qz163 Qz2e3 Qz24e Qz3cd Qz2ef.
Import Qz779.
Import Qz96 Qz1e3.

Import Qz309.
Import Qz72a Qz44f Qz3e0 Qzb Qz102a Qz43a Qz439 Qzaf Qz1d0.
Import Qz310 Qz342 Qz248 Qz41a Qz15 Qz30f.
(* Branch case of remaining_finish_entries, call-site bridge: a _node_rlp_finish(top,nd) call made from a state where the
   ready_node branch facts hold (branch_input at nd with the heap pointer hp, and the frame's payload word [top+40]=0)
   enters _node_rlp_finish in a state satisfying branch_frame_fields. The tag load at entry needs nd in memaddrs. *)




(* Every reached _node_rlp_finish entry is entered from its single call site fill_finish_call ([top;nd]). The finish body is
   recognised by a syntactic fingerprint (computable, unlike prog equality). *)


Definition fin_call(f:funname):bool:=bool_decide(f=strlit "_node_rlp_finish").
Definition calls_fin(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>fin_call f|_=>false end.




(* Branch finish entries from the call-site readiness of branch frames. The premise is the branch part of
   ReadyWalkCertificate.ready_finish_sites read at the finish call (the pop arm of walk_choice runs in the same state),
   together with nd in memaddrs. *)




(* Case-split form: at each reached finish call the frame is either branch-ready or its node is not a branch. *)
End Qz102b.

Module Qz102c.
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
Import Qzd Qzf Qzb Qz8e Qza1 Qz163 Qz640 Qz1e Qzcc3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcc4.
Import Qzcc5.
Lemma point_while_frame {F} key limit test body:
framed key body=true -> @lower_frame F key limit body ->
@lower_frame F key limit (While test body).
Proof.
intros Fr Run s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s test) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[|injection E as <- <-;reflexivity].
destruct(clock s=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(body,dec_clock s)) as [o u] eqn:H.
pose proof(Run (dec_clock s) u base o M K Room H a Low) as Mem.
pose proof(evaluate_clock _ _ _ _ H) as Spent;cbn [clock set_clock dec_clock] in Spent.
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
all: assert(Ku:has_word u key base) by (unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ H Logic.I);exact K);
rewrite(IH (clock u) ltac:(lia) u eq_refl t base r (mapped_preserved _ _ _ _ H M) Ku Room E a Low);exact Mem.
Qed.

Definition multiplication_target:=strlit "out".
Definition multiplication_step (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::_)=>
bool_decide(k=multiplication_target) &&
(bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_add_affine"))
|_=>false end.
Lemma addition_contract {F}:@point_call_contract F (strlit "ec_add_affine").
Proof.
intros base vs body ls sh L;set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP guest_table(strlit "ec_add_affine")=Some([(pt,One);(strlit "ax",wide);(strlit "ay",wide)],(function_body guestFn_ec_add_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split;[|apply ec_add_affine_frame].
destruct vs as [|v [|w rest]];cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma multiplication_step_frame {F} p:multiplication_step p=true ->@lower_frame F multiplication_target 95 p.
Proof.
destruct p;cbn [multiplication_step];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point.
apply Bool.orb_true_iff in Ok as [D|A];[apply bool_decide_spec in D;subst;apply second_stage_contract;reflexivity|apply bool_decide_spec in A;subst;apply addition_contract].
Qed.
Definition multiplication_leaf p:=multiplication_step p || arithmetic_body(arithmetic_function 4)p.
Lemma multiplication_leaf_sound {F} p:multiplication_leaf p=true ->@lower_frame F multiplication_target 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply multiplication_step_frame,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F 4) _ B _ _ _ (proj1 M) E)).
Qed.
Fixpoint first_while (p:prog 64):option(prog 64):=match p with
|While _ _=>Some p
|Seq h t|If _ h t=>match first_while h with Some loop=>Some loop|None=>first_while t end
|Dec _ _ _ t|DecCall _ _ _ _ t=>first_while t
|_=>None end.
Definition multiplication_loop:=match first_while(function_body guestFn_ec_mul2) with Some p=>p|None=>Skip end.
Theorem multiplication_loop_frame {F}:@lower_frame F multiplication_target 95 multiplication_loop.
Proof.
apply point_while_frame;[vm_compute;reflexivity|].
apply(lower_check_sound multiplication_target 95 multiplication_leaf (arithmetic_function 4) (@multiplication_leaf_sound F) (@arithmetic_functions_sound F 4)).
vm_compute;reflexivity.
Qed.
End Qz102c.

Module Qz102d.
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
Import Qzd Qzf Qzb Qz8e Qza1 Qz163 Qz640 Qz1e Qzcc3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcc4.
Import Qzcc5.
Import Qz102c.
Definition point_operation f:=
second_stage_point f || (bool_decide(f=strlit "ec_add_affine") ||
(bool_decide(f=strlit "ec_to_affine") || bool_decide(f=strlit "ec_set_infinity"))).
Theorem point_operation_contract {F} f:point_operation f=true ->@point_call_contract F f.
Proof.
intro H;apply Bool.orb_true_iff in H as [S|H];[apply second_stage_contract,S|].
apply Bool.orb_true_iff in H as [A|H];[apply bool_decide_spec in A;subst;apply addition_contract|].
apply Bool.orb_true_iff in H as [A|I].
- apply bool_decide_spec in A;subst;intros base vs b ls sh L.
assert(D:FLOOKUP guest_table(strlit "ec_to_affine")=Some([(pt,One)],(function_body guestFn_ec_to_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split;[|apply ec_to_affine_frame].
destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- apply bool_decide_spec in I;subst;intros base vs b ls sh L.
assert(D:FLOOKUP guest_table(strlit "ec_set_infinity")=Some([(pt,One)],(function_body guestFn_ec_set_infinity,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split.
+ destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply (point_initialiser_frame _ _ _ _ _ (or_introl eq_refl));eassumption || lia.
Qed.

Definition point_at key (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::_ )=>bool_decide(k=key) && point_operation f
|_=>false end.
Lemma point_at_sound {F} key p:point_at key p=true ->@lower_frame F key 95 p.
Proof.
destruct p;cbn [point_at];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point,point_operation_contract,Ok.
Qed.
Definition point_or_pure key depth p:=point_at key p || arithmetic_body(arithmetic_function depth)p.
Lemma point_or_pure_sound {F} key depth p:point_or_pure key depth p=true ->@lower_frame F key 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply point_at_sound,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F depth) _ B _ _ _ (proj1 M) E)).
Qed.
Theorem decompress_frame {F}:@lower_frame F (strlit "out") 95 (function_body guestFn_secp256k1_decompress_r).
Proof.
apply(lower_check_sound _ 95 (point_or_pure (strlit "out") 7) (arithmetic_function 7)
(@point_or_pure_sound F _ 7) (@arithmetic_functions_sound F 7)).
vm_compute;reflexivity.
Qed.
End Qz102d.

Module Qz102e.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz202 Qz3d5.
Import Qzbfd Qz163 Qz3ce.
Fixpoint arithmetic_prefix (mark:prog 64->bool) (p:prog 64):bool :=
if mark p then true else match p with
|Seq a b=>arithmetic_body (arithmetic_function 4) a && arithmetic_prefix mark b
|Dec _ _ _ b=>arithmetic_prefix mark b
|DecCall _ _ f _ b=>arithmetic_function 4 f && arithmetic_prefix mark b
|_=>false end.
Lemma arithmetic_prefix_data {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->arithmetic_prefix mark p=true ->code s=guest_table ->
memory_globals u=memory_globals s.
Proof.
induction 1;intros Check C;[reflexivity| | |].
- cbn [arithmetic_prefix] in Check;rewrite H in Check;exact(IHcaller_path Check C).
- cbn [arithmetic_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (A & B).
exact(eq_trans(IHcaller_path B (eq_trans(evaluate_code_invariant _ _ _ _ H0) C))
(arithmetic_body_sound _ (@arithmetic_functions_sound F 4) _ A _ _ _ C H0)).
- cbn [arithmetic_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (A & B).
destruct H0 as (vs & Args & L & Clock);rewrite C in L.
exact(eq_trans(IHcaller_path B (eq_trans(evaluate_code_invariant _ _ _ _ H1) C))
(arithmetic_functions_sound 4 _ A _ _ _ _ L (set_locals ls(dec_clock s)) mid _ C H1)).
Qed.
Definition sender_body:=match descriptor_tail with Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition sender_allocation:=DecCall (strlit "sender") One (strlit "alloc") [Const(n2w 24)] sender_body.
Example sender_path:prefix_target(binding_name "sender")[tx_key] descriptor_tail=Some sender_allocation.
Proof. reflexivity. Qed.
Example chain_id_prefix_read_only:arithmetic_prefix(binding_name "sender")descriptor_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qz102e.

Module Qz102f.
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
Import Qzd Qzf Qzb Qz8e Qza1 Qz163 Qz640 Qz1e Qzcc3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcc4.
Import Qzcc5.
Import Qz102c.
Import Qz102d Qz1d1 Qz1d0 Qz311 Qz102e.
Fixpoint lower_prefix (mark:prog 64->bool) key depth (p:prog 64):=if mark p then true else
match p with
|Dec k _ _ t=>negb(bool_decide(key=k)) && lower_prefix mark key depth t
|Seq h t=>framed key h && lower_check key (point_or_pure key depth) (arithmetic_function depth) h && lower_prefix mark key depth t
|DecCall k _ f _ t=>negb(bool_decide(key=k)) && arithmetic_function depth f && lower_prefix mark key depth t
|_=>false end.
Theorem lower_prefix_sound {F} mark key depth q (u:state 64 F) p s:
caller_path mark q u p s -> lower_prefix mark key depth p=true ->forall base,
mapped s ->has_word s key base ->w2n base+95<dimword 64 ->
forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
induction 1;intros Check base M K Room cell Low;[reflexivity| | |];
cbn [lower_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (Front & Rest).
- assert(Ne:key<>k) by (intro Eq;assert(Q:bool_decide(key=k)=true) by (apply bool_decide_spec;exact Eq);rewrite Q in Front;discriminate).
assert(Ku:has_word(set_var k v s)key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
exact(IHcaller_path Rest base M Ku Room cell Low).
- apply andb_true_iff in Front as (Fr & Run).
pose proof(lower_check_sound key 95 _ _ (@point_or_pure_sound F key depth) (@arithmetic_functions_sound F depth) _ Run s mid base None M K Room H0 cell Low) as Mem.
assert(Ku:has_word mid key base) by (unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ H0 Logic.I);exact K).
rewrite(IHcaller_path Rest base (mapped_preserved _ _ _ _ H0 M) Ku Room cell Low);exact Mem.
- apply andb_true_iff in Front as (Fresh & Pure).
assert(Ne:key<>k) by (intro Eq;assert(Q:bool_decide(key=k)=true) by (apply bool_decide_spec;exact Eq);rewrite Q in Fresh;discriminate).
destruct H0 as (vs & Args & L & _);rewrite(proj1 M) in L.
pose proof(arithmetic_functions_sound depth _ Pure _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 M) H1) as Data.
assert(Ku:has_word(set_var k v(set_locals(locals s)mid))key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
rewrite(IHcaller_path Rest base (mapped_preserved _ _ _ _ H1 M) Ku Room cell Low);exact(f_equal(fun x=>fst x cell)Data).
Qed.
End Qz102f.

Module Qz1030.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz257 Qz428 Qz45c Qz45a Qzed Qzaf Qz9b Qz1e Qzd Qz1d1 Qz2c1 Qz1e2 Qz11 Qzc7.
Import Qzb Qz45d Qzb0 Qz3d7 Qz3d4 Qz429 Qz3c6 Qzd5 Qz422.
Local Opaque evaluate guest_table.
Import Qz427 Qz1ee Qz3da Qz343 Qz171 Qzd7 Qz1e3.
Lemma marked_scope_domain {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last /\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w size)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)|]].
unfold has_word,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8 (split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
Lemma marked_scope {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last.
Proof.
intros C Hp Hi Ne Fit Run.
destruct(marked_scope_domain s t key size tail hp ret C Hp Hi Ne Fit Run) as
(u & last & E & Cu & Mark & Buffer & Mem & G & Room & Top & Local & Gt & Mt & _).
exists u,last;repeat first [assumption|split].
Qed.
Lemma release_mark_call {F} (s t:state 64 F) hp:
code s=guest_table ->has_word s(strlit "mark")hp ->evaluate(address_release,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t=memory s.
Proof.
intros C Mark E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
cbn [extra.OPT_MMAP eval local_arg] in Args;rewrite Mark in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,heap_release_entry in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(A:has_word entry(strlit "m")hp) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(release_heap_state entry z hp rv A B) as (G & W);split;[change(globals(set_locals(locals s)z)) with (globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|exact W].
Qed.

Definition signature_finish:=match public_key_hash_tail with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ after))=>after|_=>Skip end.
Theorem public_key_restores_heap {F} (s t:state 64 F) hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(public_key_routine,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros C Hp Hi E;destruct(marked_scope s t (strlit "h") 32 public_key_hash_tail hp ret C Hp Hi ltac:(discriminate) eq_refl E)
as (u & last & Tail & Cu & Mark & _ & _ & _ & _ & _ & _ & G & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & recid & mid & finish & Args & Look & Sign & T1 & ->).
lazymatch type of T1 with evaluate(_,?a)=_=>set(u1:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ T1) as (vs2 & pc2 & ls2 & sh2 & ok & mid2 & fin2 & Args2 & Look2 & Secp & T2 & ->).
lazymatch type of T2 with evaluate(_,?a)=_=>set(u2:=a) in * end.
destruct(returning_sequence address_release signature_finish u2 fin2 ret eq_refl T2) as (v & Release & End).
assert(C1:code u1=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sign) Cu).
assert(C2:code u2=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Secp) C1).
assert(M2:has_word u2(strlit "mark")hp) by (unfold u2,u1,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Mark).
destruct(release_mark_call u2 v hp C2 M2 Release) as (Restored & _).
pose proof(Qz258.full_globals_sound (strlit "heap_ptr") _ (@Qz258.preserves_key_sound F _ 1) signature_finish eq_refl v fin2 _
(eq_trans(evaluate_code_invariant _ _ _ _ Release) C2) End) as Effect.
rewrite G;exact(eq_trans Effect Restored).
Qed.
End Qz1030.

Module Qz1031.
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
Import Qzd Qzf Qzb Qz8e Qza1 Qz163 Qz640 Qz1e Qzcc3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcc4.
Import Qzcc5.
Import Qz102c.
Import Qz102d Qz1d1 Qz1d0 Qz311 Qz102e.
Import Qz102f Qz427 Qz1030 Qz429 Qz2c1 Qz3da Qzc7 Qz137 Qz1db Qz3d4 Qz209 Qz1e3 Qz171 Qz9b.
Import Qz1e4 Qz1df Qzc0 Qz96 Qzd5.
Definition output_key:=strlit "out".
Definition output_store (p:prog 64):=match p with
|Store addr _=>match fixed_offset output_key addr with Some d=>d<=?31|None=>false end
|_=>false end.
Lemma output_store_sound {F} p:output_store p=true ->@lower_frame F output_key 31 p.
Proof.
destruct p;try discriminate;cbn [output_store].
destruct(fixed_offset output_key e) as [off|] eqn:A;[|discriminate].
intros Le s t base r M Ptr Fit E cell Low;apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(fixed_address _ _ _ _ _ A Ptr) in E.
destruct(eval s e0);[|injection E as <- <-;reflexivity].
cbn [ValWord] in E;rewrite(proj2 M) in E;destruct(mem_stores _ _ _ _) as [m|] eqn:W;[|injection E as <- <-;reflexivity].
injection E as <- <-;assert(B:w2n base<=w2n(base+n2w off)%w) by (rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W cell Low).
Qed.
Definition swap_or_store p:=output_store p || arithmetic_body(arithmetic_function 2)p.
Lemma swap_or_store_sound {F} p:swap_or_store p=true ->@lower_frame F output_key 31 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply output_store_sound,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F 2) _ B _ _ _ (proj1 M) E)).
Qed.
Definition be32_emitter:=function_body guestFn_u256_to_be32.
Definition fast_output:=match be32_emitter with Seq p _=>p|_=>Skip end.
Definition slow_output:=match be32_emitter with Seq _ p=>p|_=>Skip end.
Lemma fast_output_frame {F}:@lower_frame F output_key 31 fast_output.
Proof.
apply(lower_check_sound _ 31 swap_or_store (arithmetic_function 2) (@swap_or_store_sound F) (@arithmetic_functions_sound F 2)).
vm_compute;reflexivity.
Qed.
Lemma output_limb {F} (s t:state 64 F) base off value tail ret:
off<=24 ->code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(Seq(Call(Some(None,None))(strlit "st_be64")[local_offset_expr output_key off;value])tail,s)=(Some(panSem.Return ret),t) ->
exists u,code u=guest_table /\has_word u output_key base /\ writes_in s u (w2n base) 32 /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Bound C P Fit E.
assert(D:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One))) by (vm_compute;reflexivity).
pose proof(local_offset_value s output_key off base P) as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off) by (apply frame_slot_offset;lia).
destruct(call_store_range _ _ _ _ _ _ _ _ _ _ _ D C Ptr ltac:(intros st z rv Cst Arg H;apply(st_be64_writes st z (base+n2w off)%w rv (w2n base) 32);assumption || (rewrite Loc;lia)) E)
as (u & L & Cu & W & Run).
exists u;split;[exact Cu|split;[unfold has_word;rewrite L;exact P|auto]].
Qed.
Lemma slow_output_frame {F} (s t:state 64 F) base ret:
code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(slow_output,s)=(Some(panSem.Return ret),t) ->writes_in s t (w2n base)32.
Proof.
intros C P Fit E.
Ltac limb off := match goal with H:evaluate(_,?st)=_ , Code:code ?st=guest_table, K:has_word ?st output_key ?base |- _ =>
let u:=fresh "u" in let Cu:=fresh "Code" in let Pu:=fresh "Ptr" in let W:=fresh "Write" in let T:=fresh "Tail" in
destruct(output_limb st _ base off _ _ _ ltac:(lia) Code K ltac:(assumption) H) as (u & Cu & Pu & W & T);clear H;eapply writes_in_trans;[exact W|] end.
limb 0;limb 8;limb 16;limb 24;eapply return_writes_in;eassumption.
Qed.
Theorem emitted_word_frame {F} (s t:state 64 F) base ret:
mapped s ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(be32_emitter,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros M Ptr Fit E cell Low;change(evaluate(Seq fast_output slow_output,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(fast_output,s)) as [o u] eqn:H.
pose proof(fast_output_frame s u base o M Ptr ltac:(lia) H cell ltac:(lia)) as Fast.
destruct o;[injection E as _ <-;exact Fast|].
assert(Pu:has_word u output_key base) by (unfold has_word;rewrite(framed_sound output_key fast_output eq_refl _ _ _ H Logic.I);exact Ptr).
destruct(slow_output_frame _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ H)(proj1 M)) Pu Fit E) as (_ & Rest).
rewrite(Rest cell (or_introl Low));exact Fast.
Qed.
End Qz1031.

Module Qz1032.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzfe0 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe5 Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfd5 Qzfb3.
Import Qzfe8 SiteEm Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qzfc9 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz1027 Qz1031 Qz112 Qzc4 Qz9c Qz9d Qz197 Qz192 Qza0 Qzcc3 Qzb0 Qz8a Qz953 Qz27c.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Footprint of u256_to_be32(a,out): its run writes only within [out,out+32), on both the aligned
   path (four word stores after bswap64) and the unaligned one (four st_be64 calls). *)
Lemma assign_bswap {F} k args q(s t:state 64 F) v:code s=guest_table ->
evaluate(Seq(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args)q,s)=(Some(panSem.Return v),t) ->
exists u x,memory u=memory s /\globals u=globals s /\code u=guest_table /\FLOOKUP(locals u)k=Some(ValWord x) /\
(forall j,j<>k ->FLOOKUP(locals u)j=FLOOKUP(locals s)j) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args,s))as[[r|]u]eqn:Cl in E.
- exfalso;injection E as -> ->.
rewrite evaluate_eqn in Cl;cbn[evaluate_body]in Cl.
destruct(extra.OPT_MMAP _ _);[|discriminate Cl];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate Cl].
destruct(clock s=?0);[discriminate Cl|];rewrite fix_clock_evaluate in Cl.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate Cl.
destruct(negb _);[discriminate Cl|];destruct(is_valid_value _ _ _ _);discriminate Cl.
- destruct(assignment_call _ _ _ _ _ Cl)as(vs & pc & ls & sh & val & z & A & L & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bswap64_word _ _ _ Run)as(x & ->).
pose proof(bswap64_frame(set_locals ls(dec_clock s))_ _ C Run)as Frame.
exists(set_var k(ValWord x)(set_locals(locals s)z)),x.
split;[cbn[memory set_var set_locals];exact(f_equal(@memory 64 F)Frame)|].
split;[cbn[globals set_var set_locals];exact(f_equal(@globals 64 F)Frame)|].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C|].
split;[apply bind_same|].
split;[intros j N;rewrite set_var_key by(intro E0;exact(N(eq_sym E0)));reflexivity|exact E].
Qed.
Lemma limb_store {F}(s t:state 64 F) w q base off x ret:off<=24 ->w2n base+32<=dimword 64 ->
has_word s output_key base ->has_word s w x ->
evaluate(Seq(panLang.Store(local_offset_expr output_key off)(Var Local w))q,s)=(Some(panSem.Return ret),t) ->
exists u,writes_in s u(w2n base)32 /\locals u=locals s /\code u=code s /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Bd Fit P W E.
destruct(return_after_store _ _ _ _ _ _ E)as(u & Write & Tail).
pose proof(local_offset_value s output_key off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;lia).
destruct(stored_word s u _ _ _ x Ptr(W:eval s(Var Local w)=Some(ValWord x))Write)as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Write)as(Lu & Gu).
exists u;split;[|split;[exact Lu|split;[exact(evaluate_code_invariant _ _ _ _ Write)|exact Tail]]].
split;[exact Gu|intros a A;apply Other;intro Eq;subst a;rewrite Loc in A;lia].
Qed.
Lemma deccall_no_fall {F} k sh f args tl(s t:state 64 F):Qz27c.ends_in_return tl=true ->evaluate(DecCall k sh f args tl,s)<>(None,t).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
destruct(evaluate(tl,_))as[[o|]z']eqn:T;[discriminate E|exact(no_fallthrough tl Q _ _ T)].
Qed.
Definition aligned_part:prog 64:=match fast_output with If _ p _=>p |_=>panLang.Skip end.
Lemma wi_same {F}(s u:state 64 F) b n:memory u=memory s ->globals u=globals s ->writes_in s u b n.
Proof. intros M G;split;[exact G|intros a _;rewrite M;reflexivity]. Qed.
Lemma aligned_writes {F}(s t:state 64 F) base ret:code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(aligned_part,s)=(Some(panSem.Return ret),t) ->writes_in s t(w2n base)32.
Proof.
intros C P Fit E;cbv[aligned_part fast_output be32_emitter function_body guestFn_u256_to_be32 body]in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & rv & z & u0 & _ & L & Call & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bswap64_word _ _ _ Call)as(x & ->).
pose proof(bswap64_frame(set_locals ls(dec_clock s))_ _ C Call)as Frame.
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in Run end.
assert(P0:has_word st0 output_key base)by(unfold st0;apply bind_other;[discriminate|exact P]).
assert(W0:has_word st0(strlit "w")x)by apply bind_same.
assert(C0:code st0=guest_table)by(unfold st0;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(Ws:writes_in s st0(w2n base)32)by(apply wi_same;[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@globals 64 F)Frame)]).
clearbody st0.
destruct(limb_store st0 _ _ _ base 0 x ret ltac:(lia)Fit P0 W0 Run)as(u1 & W1 & L1 & C1 & R1).
rewrite C0 in C1.
destruct(assign_bswap _ _ _ u1 _ _ C1 R1)as(u2 & x2 & M2 & G2 & C2 & H2 & K2 & R2).
assert(P2:has_word u2 output_key base)by(unfold has_word;rewrite K2 by discriminate;unfold has_word in P0;rewrite L1;exact P0).
destruct(limb_store u2 _ _ _ base 8 x2 ret ltac:(lia)Fit P2 H2 R2)as(u3 & W3 & L3 & C3 & R3).
rewrite C2 in C3.
destruct(assign_bswap _ _ _ u3 _ _ C3 R3)as(u4 & x4 & M4 & G4 & C4 & H4 & K4 & R4).
assert(P4:has_word u4 output_key base)by(unfold has_word;rewrite K4 by discriminate;rewrite L3;exact P2).
destruct(limb_store u4 _ _ _ base 16 x4 ret ltac:(lia)Fit P4 H4 R4)as(u5 & W5 & L5 & C5 & R5).
rewrite C4 in C5.
destruct(assign_bswap _ _ _ u5 _ _ C5 R5)as(u6 & x6 & M6 & G6 & C6 & H6 & K6 & R6).
assert(P6:has_word u6 output_key base)by(unfold has_word;rewrite K6 by discriminate;rewrite L5;exact P4).
destruct(limb_store u6 _ _ _ base 24 x6 ret ltac:(lia)Fit P6 H6 R6)as(u7 & W7 & L7 & C7 & R7).
pose proof(return_writes_in _ _ _ _(w2n base)32 R7)as W8.
assert(Wt:writes_in s u0(w2n base)32).
{ eapply writes_in_trans;[exact Ws|eapply writes_in_trans;[exact W1|eapply writes_in_trans;[exact(wi_same _ _ _ _ M2 G2)|
eapply writes_in_trans;[exact W3|eapply writes_in_trans;[exact(wi_same _ _ _ _ M4 G4)|eapply writes_in_trans;[exact W5|
eapply writes_in_trans;[exact(wi_same _ _ _ _ M6 G6)|eapply writes_in_trans;[exact W7|exact W8]]]]]]]]. }
destruct Wt as(Gt & Mt);split;[unfold leave_local;cbn[globals set_locals];exact Gt|intros a A;unfold leave_local;cbn[memory set_locals];exact(Mt a A)].
Qed.
Theorem u256_writes {F}(s t:state 64 F) base ret:code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(be32_emitter,s)=(Some(panSem.Return ret),t) ->writes_in s t(w2n base)32.
Proof.
intros C P Fit E;change(evaluate(Seq fast_output slow_output,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(fast_output,s))as[o u]eqn:H.
pose proof H as H0;cbv[fast_output be32_emitter function_body guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;
try(injection H0 as <- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(aligned_part,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(aligned_writes s t base ret C P Fit H0)|].
exfalso;cbv[aligned_part fast_output be32_emitter function_body guestFn_u256_to_be32 body]in H0;refine(deccall_no_fall _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as <- <-.
exact(slow_output_frame s t base ret C P Fit E).
Qed.
(* Callee footprint: u256_to_be32 keeps every protected frame cell outside [out,out+32). *)


(* to_address_masked writes only [ev+240,ev+260), above every protected cell. *)
End Qz1032.

Module Qz1033.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1026 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* No syntactic call to f anywhere in a program (handlers included). *)
Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with
|Dec _ _ _ b|While _ b=>nocall f b
|Seq a b|If _ a b=>nocall f a && nocall f b
|DecCall _ _ g _ b=>negb(bool_decide(g=f)) && nocall f b
|panLang.Call k g _=>negb(bool_decide(g=f)) && match k with Some(_,Some(_,(_,h)))=>nocall f h |_=>true end
|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F) q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F) q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~calls_here q f args.
Proof.
destruct q;cbn[nocall calls_here];intros N H;try exact H;destruct H as[-> _];apply andb_true_iff in N as[N _];
rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F) q u:lreach(Dec x sh e p)s q u ->
(q=Dec x sh e p /\u=s) \/exists v,eval s e=Some v /\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
(* A global key along the prefix: callees that preserve it, and the local continuation state. *)
Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F) k v:code s=guest_table ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->
FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key /\code(set_var k v(set_locals(locals s)z))=guest_table.
Proof.
intros C(vs & _ & L & _)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(preserves_key_sound key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma st_gkeep {F} key d c(s w:state 64 F) r:code s=guest_table ->
evaluate(c,s)=(r,w) ->call_global_check key(preserves_key key d)c=true ->FLOOKUP(globals w)key=FLOOKUP(globals s)key /\code w=guest_table.
Proof.
intros C E P;split;[exact(full_globals_sound key _(preserves_key_sound key d)c P s w r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma key_local {F}(w:state 64 F) v va o kv:FLOOKUP(globals w)(strlit "evm_key_buf")=Some v ->
extra.OPT_MMAP(eval(set_var(strlit "key")v w))[Var Local kv;Var Local(strlit "key")]=Some[va;ValWord o] ->
FLOOKUP(globals w)(strlit "evm_key_buf")=Some(ValWord o).
Proof.
intros G A;cbn[extra.OPT_MMAP]in A.
destruct(eval _(Var Local kv));[|discriminate A].
assert(Lk:eval(set_var(strlit "key")v w)(Var Local(strlit "key"))=Some v).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. }
rewrite Lk in A;injection A as _ ->;exact G.
Qed.


Ltac kb_tail R Here:=apply(nocall_reach(strlit "u256_to_be32"))in R;[exact(False_ind _(nocall_site _ _ _ R Here))|vm_compute;reflexivity].
Ltac kb_dc R Here G C:=
let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & v & z & En & E & _ & R')];[notsite Here|];
let P:=fresh "P" in lazymatch type of R' with lreach _(set_var ?k _ _)_ _=>pose proof(dc_gkeep(strlit "evm_key_buf")8 _ _ _ _ _ _ _ _ k v C En E)as P end;
specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];
rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_call R Here G C:=
let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in
destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Rl|(w & E & R')]];[notsite Here|apply lreach_plain in Rl;rewrite Rl in Here;notsite Here|];
let P:=fresh "P" in pose proof(st_gkeep(strlit "evm_key_buf")8 _ _ _ _ C E)as P;
specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];
rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_finish R Here G:=
let v:=fresh "v" in let Ev:=fresh "Ev" in let R2:=fresh "R" in let Rl:=fresh "Rl" in let w:=fresh "w" in
destruct(lreach_dec _ _ _ _ _ _ _ R)as[(-> & _)|(v & Ev & R2)];[notsite Here|];
destruct(lreach_seq _ _ _ _ _ R2)as[(-> & _)|[Rl|(w & _ & R3)]];[notsite Here| |kb_tail R3 Here];
apply lreach_plain2 in Rl;destruct Rl as(-> & ->);cbn[calls_here]in Here;destruct Here as[_ <-];
cbn[eval]in Ev;intros va o A;pose proof(key_local _ _ va o _ Ev A)as K;rewrite G in K;injection K as ->;reflexivity.
(* At each storage handler's u256_to_be32 site the destination is the entry value of global evm_key_buf. *)
Definition key_handlers:=[guestFn_op_sload;guestFn_op_sstore;guestFn_op_tload;guestFn_op_tstore].
Theorem key_window {F} fn(e u:state 64 F) q args kb:List.In fn key_handlers ->code e=guest_table ->
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->
lreach(function_body fn)e q u ->calls_here q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof.
intros In C G R Here;unfold key_handlers in In;cbn[List.In]in In;unfold function_body in R.
destruct In as[<-|[<-|[<-|[<-|[]]]]];cbn[guestFn_op_sload guestFn_op_sstore guestFn_op_tload guestFn_op_tstore body]in R.
- kb_dc R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_finish R Here G.
- kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
Qed.
(* Caller contract at the four storage handlers: with the explicit premise that the static key buffer's
   32-byte span ends at or below rec, the u256_to_be32 run keeps every protected frame cell. *)
End Qz1033.

Module Qz1034.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1026 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Constant-size alloc tracker: env pairs (x,c) such that local x holds a block with x+c <= scratchStart. *)
Definition cb_ok {F}(env:list(varname*N))(s:state 64 F):=forall x c,In(x,c)env ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\w2n p+c<=scratchStart.
Definition ck(pr:varname->bool)(env:list(varname*N)):=filter(fun e=>pr(fst e))env.
Definition cmem(x:varname)(m:N)(env:list(varname*N)):bool:=existsb(fun e=>bool_decide(fst e=x)&&N.leb m(snd e))env.
Definition cb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "u256_to_be32") then match args with [_;Var Local x]=>cmem x 32 env |_=>false end else true.
Definition cbdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*N)):=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [Const w]=>(y,w2n w)::e' |_=>e' end else e'.
Fixpoint cb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>cb env a && cb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>cb env a && cb env b
| While _ b=>cb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>cb(ck(neqv y)env)b
| DecCall y _ f args b=>cb_site env f args && cb(cbdc y f args env)b
| panLang.Call o f args=>cb_site env f args && match o with Some(_,Some(_,(key,h)))=>cb(ck(neqv key)env)h |_=>true end
| _=>true end.
Lemma ck_sub pr env x c:In(x,c)(ck pr env) ->In(x,c)env /\pr x=true.
Proof. unfold ck;intro H;apply filter_In in H as(I & P);cbn in P;tauto. Qed.
Lemma ck_idem pr env:ck pr(ck pr env)=ck pr env.
Proof. unfold ck;induction env as[|e0 env IH];cbn;[reflexivity|];destruct(pr(fst e0))eqn:H;cbn;[rewrite H,IH|];reflexivity||exact IH. Qed.
Lemma cb_ok_keep {F}(s u:state 64 F) env pr:cb_ok env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->cb_ok(ck pr env)u.
Proof. intros O K x c I;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px);exact(O x c I'). Qed.
Section CTracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.




(* At a tracked u256_to_be32 site the 32-byte destination lies in a constant-size alloc block. *)


End CTracker.


(* Caller contract at tracked roots (op_create2's salt, emit_transfer_log's data): the u256_to_be32 run
   into a constant alloc block keeps every protected frame cell. *)
End Qz1034.

Module Qz1035.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1d0 Qzd Qzf Qz9b Qzb0 Qz2e9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem alloc_dest_region {F}(x z:state 64 F) args b ls rt(nv:word 64) v (floor:N):code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\floor<=w2n p /\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Low & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|split;[exact Low|]].
change(w2n heap_limit)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.
End Qz1035.

Module Qz1036.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1026 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma call_no_cont {F} g args(s w:state 64 F):evaluate(panLang.Call(Some(None,None))g args,s)<>(Some Continue,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;destruct(negb _);discriminate E.
Qed.
Lemma incr_body {F} t sh f g args(s u:state 64 F) r iv:t<>strlit "i" ->keeps_local(strlit "i")(panLang.Call(Some(None,None))g args)=true ->
FLOOKUP(locals s)(strlit "i")=Some(ValWord iv) ->
evaluate(DecCall t sh f [] (Seq(panLang.Call(Some(None,None))g args)(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),s)=(r,u) ->
(r=None \/r=Some Continue) ->FLOOKUP(locals u)(strlit "i")=Some(ValWord(iv+n2w 1)%w).
Proof.
intros Nt Kc Li E R.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;destruct R as[R|R];discriminate R].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;destruct R as[R|R];discriminate R].
destruct(clock s=?0);[injection E as <- _;destruct R as[R|R];discriminate R|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try(injection E as <- _;destruct R as[R|R];discriminate R).
all:try(destruct(negb _);injection E as <- _;destruct R as[R|R];discriminate R).
destruct(_ && _)%bool;[|injection E as <- _;destruct R as[R|R];discriminate R].
lazymatch type of E with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[o z']eqn:T end;injection E as <- <-.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite ?fix_clock_evaluate in T.
lazymatch type of T with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[[res2|]w]eqn:Tc end.
{ injection T as <- _;destruct R as[R|R];[discriminate R|injection R as ->;exfalso;exact(call_no_cont _ _ _ _ Tc)]. }
pose proof(keeps_local_sound(strlit "i")(_,_)Kc None w Tc(or_introl eq_refl))as Lw;cbn[snd]in Lw.
rewrite set_var_key in Lw by(intro Q;exact(Nt Q));cbn[locals set_locals]in Lw;rewrite Li in Lw.
rewrite evaluate_eqn in T;cbn[evaluate_body eval extra.OPT_MMAP]in T;rewrite Lw in T.
cbn in T;destruct(is_valid_value _ _ _ _)in T;[injection T as <- Hz|injection T as <- _;destruct R as[R|R];discriminate R].
assert(Lz:FLOOKUP(locals z')(strlit "i")=Some(ValWord(iv+n2w 1)%w)).
{ rewrite<-Hz;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[|contradiction N0;reflexivity].
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(FLOOKUP(locals s)t);cbn[set_locals locals];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Q|_];[exfalso;exact(Nt Q)|exact Lz]).
Qed.
(* Walk steps that keep the root-relative reach. *)
Lemma rl_first {F} root(e:state 64 F) p s q u:lreach root e p s ->lreach p s q u ->
(q=p /\u=s) \/exists r w,lchild p s r w /\lreach root e r w /\lreach r w q u.
Proof.
intros Rt R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
exists r,w;split;[exact L|split;[exact(lrs _ _ _ _ _ _ Rt L)|exact R']].
Qed.
Lemma rl_deccall {F} root(e:state 64 F) k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl /\u=s) \/exists body ls rt val z,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Lemma rl_seq {F} root(e:state 64 F) a b s q u:lreach root e(Seq a b)s ->lreach(Seq a b)s q u ->
(q=Seq a b /\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach root e b w /\lreach b w q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;[assumption|split;assumption]].
Qed.
Lemma rl_dec {F} root(e:state 64 F) x sh ex p s q u:lreach root e(Dec x sh ex p)s ->lreach(Dec x sh ex p)s q u ->
(q=Dec x sh ex p /\u=s) \/exists v,eval s ex=Some v /\lreach root e p(set_var x v s) /\lreach p(set_var x v s)q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;exists val;split;[assumption|split;assumption].
Qed.
(* A loop invariant along the intra-procedural reach of a While. *)
Lemma lreach_while {F} g p(s:state 64 F)(Inv:state 64 F->Prop) q u:Inv s ->
(forall x y r w,Inv x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y) ->
lreach(While g p)s q u ->(q=While g p /\Inv u) \/exists x w,Inv x /\eval x g=Some(ValWord w) /\w<>n2w 0 /\lreach p(dec_clock x)q u.
Proof.
intros I0 Step R;induction R as[|p0 s0 q u R IH L];[left;split;[reflexivity|exact I0]|].
destruct IH as[(-> & I1)|(x & w & Ix & G & Nz & Rp)].
- inversion L;subst;[right;exists s0,w;split;[exact I1|split;[assumption|split;[assumption|apply lr0]]]|left;split;[reflexivity|eapply Step;eassumption]].
- right;exists x,w;split;[exact Ix|split;[exact G|split;[exact Nz|exact(lrs _ _ _ _ _ _ Rp L)]]].
Qed.
Lemma wmul32(a:word 64):w2n a<=4 ->w2n(a*n2w 32)%w=w2n a*32.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma mul_eval {F}(s:state 64 F) k(iv:word 64):FLOOKUP(locals s)k=Some(ValWord iv) ->
eval s(Panop Mul[Var Local k;Const(n2w 32)])=Some(ValWord(iv*n2w 32)%w).
Proof.
intro L;cbn[eval extra.OPT_MMAP];rewrite L.
reflexivity.
Qed.
Lemma size_eval {F}(s:state 64 F)(nt:word 64):FLOOKUP(locals s)(strlit "ntopics")=Some(ValWord nt) ->
extra.OPT_MMAP(eval s)[Op asm.Add[Panop Mul[Var Local(strlit "ntopics");Const(n2w 32)];Const(n2w 8)]]=Some[ValWord(nt*n2w 32+n2w 8)%w].
Proof.
intro L;cbn[extra.OPT_MMAP eval];rewrite L;cbn.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma less_self {F}(s:state 64 F) a b(w x:word 64):FLOOKUP(locals s)a=Some(ValWord w) ->FLOOKUP(locals s)b=Some(ValWord x) ->
eval s(Cmp asm.Less(Var Local a)(Var Local b))=Some(ValWord(if asm.word_cmp asm.Less w x then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma guard_lt {F}(x:state 64 F)(iv nt w:word 64):FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) ->
FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) ->
eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->w2n iv<=w2n nt ->w2n iv<w2n nt.
Proof.
intros Li Ln G Nz Le;rewrite(less_self x _ _ iv nt Li Ln)in G;injection G as G.
assert(Ne:w2n iv<>w2n nt).
{ intro Q;apply w2n_11 in Q;subst iv;cbn[asm.word_cmp]in G.
destruct(word_lt nt nt)eqn:Q;[exact(WORD_LESS_REFL nt Q)|exact(Nz(eq_sym G))]. }
lia.
Qed.
Ltac lg_dc R Rt Here Ln:=
let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(rl_deccall _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> & _)|(b & ls & rt & v & z & En & E & Rt' & R')];[notsite Here|];
lazymatch type of R' with lreach _ ?s1 _ _=>assert(Ln':FLOOKUP(locals s1)(strlit "ntopics")=FLOOKUP(locals s1)(strlit "ntopics"))by reflexivity end;
rewrite cont_key in Ln' at 2 by discriminate;rewrite Ln in Ln';clear R Rt Ln En E;rename R' into R,Rt' into Rt,Ln' into Ln.
Ltac lg_seq R Rt Here Ln:=
let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(rl_seq _ _ _ _ _ _ _ Rt R)as[(-> & _)|[Rl|(w & E & Rt' & R')]];[notsite Here|kb_tail Rl Here|];
lazymatch type of E with evaluate(?a,?s0)=_=>
pose proof(keeps_local_sound(strlit "ntopics")(a,s0)ltac:(vm_compute;reflexivity)None w E(or_introl eq_refl))as Ln' end;
cbn[snd]in Ln';rewrite Ln in Ln';clear R Rt Ln E;rename R' into R,Rt' into Rt,Ln' into Ln.
(* op_log's u256_to_be32 site: topics+i*32 with i<ntopics, inside the alloc(ntopics*32+8) block. *)
Import Qz1035.
Theorem log_topic_region {F}(e u:state 64 F) q args nt (floor:N):code e=guest_table ->
FLOOKUP(locals e)(strlit "ntopics")=Some(ValWord nt) ->w2n nt<=4 ->
(forall y sh args tl(s:state 64 F),lreach(function_body guestFn_op_log)e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->
lreach(function_body guestFn_op_log)e q u ->calls_here q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->floor<=w2n o /\w2n o+32<=scratchStart.
Proof.
intros C Ln Nt HA R Here.
pose proof(lr0(function_body guestFn_op_log)e)as Rt.
unfold function_body in R,Rt,HA;cbn[guestFn_op_log body]in R,Rt,HA.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_seq R Rt Here Ln.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln.
lg_seq R Rt Here Ln;lg_seq R Rt Here Ln.
(* topics := alloc(ntopics*32+8) *)
pose proof(lreach_code _ _ _ _ C Rt)as Cs;pose proof(HA _ _ _ _ _ Rt)as Heap.
destruct(rl_deccall _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> & _)|(ba & lsa & rta & va0 & za & Ena & Ea & Rt2 & R2)];[notsite Here|].
destruct(alloc_dest_region _ za _ ba lsa rta(nt*n2w 32+n2w 8)%w va0 floor Cs Ena(size_eval _ nt Ln)Heap Ea)as(tp & -> & Low & Bd).
rewrite wadd in Bd by(rewrite wmul32 by exact Nt;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 in Bd by exact Nt;change(w2n(n2w 8:word 64))with 8 in Bd.
set(s2:=set_var(strlit "topics")_ _)in Rt2,R2.
assert(Lt2:FLOOKUP(locals s2)(strlit "topics")=Some(ValWord tp))by exact(cont_here _ _ _ _).
assert(Ln2:FLOOKUP(locals s2)(strlit "ntopics")=Some(ValWord nt))by(unfold s2;rewrite cont_key by discriminate;exact Ln).
clearbody s2;clear R Rt Heap Ena Ea.
(* i := 0 *)
destruct(rl_dec _ _ _ _ _ _ _ _ _ Rt2 R2)as[(-> & _)|(vz & Ev0 & Rt3 & R3)];[notsite Here|].
cbn[eval]in Ev0;injection Ev0 as <-.
destruct(rl_seq _ _ _ _ _ _ _ Rt3 R3)as[(-> & _)|[Rw|(w4 & _ & _ & R4)]];[notsite Here| |kb_tail R4 Here].
clear Rt2 R2 Rt3 R3.
set(Inv:=fun x:state 64 F=>FLOOKUP(locals x)(strlit "topics")=Some(ValWord tp) /\FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) /\
exists iv,FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) /\w2n iv<=w2n nt).
assert(I0:Inv(set_var(strlit "i")(ValWord(n2w 0))s2)).
{ split;[rewrite set_var_key by discriminate;exact Lt2|split;[rewrite set_var_key by discriminate;exact Ln2|]].
exists(n2w 0);split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
change(w2n(n2w 0:word 64))with 0;lia. }
assert(Step:forall x y r w,Inv x ->eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->
evaluate(DecCall(strlit "t")(Comb[One;One;One;One])(strlit "stack_pop")[]
(Seq(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "t");Op asm.Add[Var Local(strlit "topics");Panop Mul[Var Local(strlit "i");Const(n2w 32)]]])
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y).
{ intros xq yq rq wq(Lt & Ln' & iv & Li & Le)G Nz _ Ev Rr.
pose proof(guard_lt xq iv nt wq Li Ln' G Nz Le)as Lt'.
assert(NE:normal_end rq)by(destruct Rr as[-> | ->];[left|right;right];reflexivity).
lazymatch type of Ev with evaluate(?pb,_)=_=>
split;[rewrite(keeps_local_sound(strlit "topics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Lt|];
split;[rewrite(keeps_local_sound(strlit "ntopics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Ln'|] end.
exists(iv+n2w 1)%w;split.
- refine(incr_body _ _ _ _ _(dec_clock xq)yq rq iv _ _ Li Ev Rr);[discriminate|vm_compute;reflexivity].
- rewrite wadd by(change(w2n(n2w 1:word 64))with 1;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1:word 64))with 1;lia. }
destruct(lreach_while _ _ _ Inv _ _ I0 Step Rw)as[(-> & _)|(xq & wq & (Lt & Ln' & iv & Li & Le) & G & Nz & Rp)];[notsite Here|].
pose proof(guard_lt xq iv nt wq Li Ln' G Nz Le)as Lt'.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rp)as[(-> & _)|(bq & lsq & rtq & vq & zq & Enq & Eq & _ & R1)];[notsite Here|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Rl|(wq2 & _ & Rq2)]];[notsite Here| |apply lreach_leaf in Rq2;[rewrite Rq2 in Here;notsite Here|intros rl0 wl0 Ll0;inversion Ll0]].
apply lreach_plain2 in Rl;destruct Rl as(-> & ->);cbn[calls_here]in Here;destruct Here as[_ <-].
intros va o A.
set(s1:=set_var _ _ _)in A.
assert(Lt1:FLOOKUP(locals s1)(strlit "topics")=Some(ValWord tp))by(unfold s1;rewrite cont_key by discriminate;exact Lt).
assert(Li1:FLOOKUP(locals s1)(strlit "i")=Some(ValWord iv))by(unfold s1;rewrite cont_key by discriminate;exact Li).
cbn[extra.OPT_MMAP]in A;destruct(eval s1(Var Local(strlit "t")));[|discriminate A].
destruct(eval s1(Op asm.Add _))as[ov|]eqn:Ao;[|discriminate A];injection A as _ ->.
destruct(add_inputs _ _ _ _ Ao)as(a1 & b1' & A1 & B1 & Ed);injection Ed as ->.
cbn[eval]in A1;rewrite Lt1 in A1;injection A1 as <-.
rewrite(mul_eval s1 _ iv Li1)in B1;injection B1 as <-.
change scratchStart with 2952790016 in *.
rewrite wadd by(rewrite wmul32 by lia;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 by lia;lia.
Qed.


(* Caller contract at op_log: each loop iteration's u256_to_be32 run into the topics block keeps every protected frame cell. *)
End Qz1036.

Module Qz1037.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1026 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A global preserved along the intra-procedural reach of a checked root. *)
Lemma lchild_gkeep {F} key d p(s:state 64 F) q u:code s=guest_table ->call_global_check key(preserves_key key d)p=true ->lchild p s q u ->
call_global_check key(preserves_key key d)q=true /\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C A L;destruct L;cbn[call_global_check]in A;repeat rewrite andb_true_iff in A.
- split;[exact A|reflexivity].
- split;[tauto|reflexivity].
- split;[tauto|exact(full_globals_sound key _(preserves_key_sound key d)p(proj1 A)s u None C H)].
- split;[destruct(negb _);tauto|reflexivity].
- split;[exact A|reflexivity].
- split;[cbn[call_global_check];exact A|exact(full_globals_sound key _(preserves_key_sound key d)p A(dec_clock s)u r C H2)].
- destruct dst as[[[|] nm]|];cbn[call_global_check]in A;try discriminate A;apply andb_true_iff in A as[Pf Ah];
(split;[exact Ah|]);destruct H as(vs & _ & Lk & _);rewrite C in Lk;cbn[globals set_var set_locals];
exact(preserves_key_sound key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
- destruct A as[Pf Aq];split;[exact Aq|];destruct H as(vs & _ & Lk & _);rewrite C in Lk;cbn[globals set_var set_locals].
exact(preserves_key_sound key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma lreach_gkeep {F} key d root(e:state 64 F) q u:code e=guest_table ->call_global_check key(preserves_key key d)root=true ->
lreach root e q u ->FLOOKUP(globals u)key=FLOOKUP(globals e)key.
Proof.
intros C A R;enough(H:call_global_check key(preserves_key key d)q=true /\FLOOKUP(globals u)key=FLOOKUP(globals e)key)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(lchild_gkeep key d p s q u(lreach_code _ _ _ _ C R)Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
(* Constant-size alloc tracker for a target call's out argument at position pos (size >= 32). *)
Section PTracker.
Variable tgt:funname.
Variable pos:nat.
Definition pb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args pos with Some(Var Local x)=>cmem x 32 env |_=>false end else true.
Fixpoint pb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>pb env a && pb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>pb env a && pb env b
| While _ b=>pb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>pb(ck(neqv y)env)b
| DecCall y _ f args b=>pb_site env f args && pb(cbdc y f args env)b
| panLang.Call o f args=>pb_site env f args && match o with Some(_,Some(_,(key,h)))=>pb(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma ptracker_step env p(s:state 64 F) q u:lreach b e p s ->pb env p=true ->cb_ok env s ->lchild p s q u ->
exists env',pb env' q=true /\cb_ok env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[pb]in A;repeat rewrite andb_true_iff in A.
- exists(ck(neqv x)env);split;[exact A|apply(cb_ok_keep s _ env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[tauto|apply(cb_ok_keep s u env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[exact A|apply(cb_ok_keep s _ env _ O);intros k K;reflexivity].
- exists(ck(fun k=>keeps_local k p)env);split;[cbn[pb];rewrite ck_idem;exact A|].
apply(cb_ok_keep s u env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(ck(neqv key)env);split;[exact A|apply(cb_ok_keep s _ env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- destruct A as(_ & A);exists(cbdc key f args env);split;[exact A|].
assert(Keep:cb_ok(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(cb_ok_keep s _ env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct a0;try exact Keep.
assert(Ar':extra.OPT_MMAP(eval s)[Const w]=Some[ValWord w])by reflexivity.
destruct(alloc_dest s u _ body ls rt w val Cs H Ar'(HA key sh _ q s At)H0)as(pp & -> & Bd).
intros x0 c0[Eq|I].
+ injection Eq as <- <-;exists pp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Bd].
+ exact(Keep x0 c0 I).
Qed.
Theorem ptracker_sound env q(u:state 64 F):pb env b=true ->cb_ok env e ->lreach b e q u ->exists env',pb env' q=true /\cb_ok env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(ptracker_step env' p s q u R A' O' L).
Qed.
Corollary ptracker_site q(u:state 64 F) args:pb [] b=true ->lreach b e q u ->calls_here q tgt args ->
forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs pos=Some(ValWord o) ->w2n o+32<=scratchStart.
Proof.
intros A R Here vs o Ev Nv;destruct(ptracker_sound [] q u A(fun x c I=>match I with end)R)as(env & Aq & O).
assert(S:pb_site env tgt args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[pb]in Aq;apply andb_true_iff in Aq;tauto. }
unfold pb_site in S;rewrite(proj2(bool_decide_spec _)eq_refl)in S.
destruct(nth_error args pos)as[ex|]eqn:Na;[|discriminate S];destruct ex;try discriminate S;destruct v;try discriminate S.
unfold cmem in S;apply existsb_exists in S as([x' c'] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x'.
destruct(O _ _ I)as(p & Lx & Bd).
assert(Ex:forall xs ys,extra.OPT_MMAP(eval u)xs=Some ys ->forall k ex y,nth_error xs k=Some ex ->nth_error ys k=Some y ->eval u ex=Some y).
{ induction xs as[|x0 xs IH];intros ys M k ex y N1 N2;[destruct k;discriminate N1|].
cbn[extra.OPT_MMAP]in M;destruct(eval u x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP(eval u)xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N1,N2;[injection N1 as <-;injection N2 as <-;exact E0|exact(IH ys' eq_refl k ex y N1 N2)]. }
pose proof(Ex args vs Ev pos _ _ Na Nv)as Eo;cbn[eval]in Eo;rewrite Lx in Eo;injection Eo as ->;lia.
Qed.
End PTracker.


(* keccak256 keeps every protected frame cell when its two static buffers and out end at or below rec. *)






(* Caller contract at op_keccak: the keccak256 run (input in the EVM window, out an alloc(32) block,
   static keccak_st/keccak_pad buffers below rec) keeps every protected frame cell. *)
End Qz1037.

Module Qz1038.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Statement-level steps under a normal (None) exit. *)
Lemma seq_none {F} p q(s w:state 64 F):evaluate(Seq p q,s)=(None,w) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[injection E as E _;discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma assign_none {F} k ex(s w:state 64 F):evaluate(Assign Local k ex,s)=(None,w) ->exists v,eval s ex=Some v /\w=set_var k v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-;exists v;split;reflexivity.
Qed.
Lemma ifskip_none {F} g p(s w:state 64 F):evaluate(If g p panLang.Skip,s)=(None,w) ->
exists gv,eval s g=Some(ValWord gv) /\((gv<>n2w 0 /\evaluate(p,s)=(None,w)) \/(gv=n2w 0 /\w=s)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[gv]| |]|];try discriminate E;exists gv;split;[reflexivity|].
destruct(bool_decide(gv=n2w 0))eqn:Bd;cbn[negb]in E.
- right;apply bool_decide_spec in Bd;split;[exact Bd|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;reflexivity].
- left;split;[intro Z;rewrite(proj2(bool_decide_spec _)Z)in Bd;discriminate Bd|exact E].
Qed.
Lemma cmp_eval {F}(s:state 64 F) c x y(a b:word 64):FLOOKUP(locals s)x=Some(ValWord a) ->FLOOKUP(locals s)y=Some(ValWord b) ->
eval s(Cmp c(Var Local x)(Var Local y))=Some(ValWord(if asm.word_cmp c a b then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma cmp_true(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g<>n2w 0 ->asm.word_cmp c a b=true.
Proof. destruct(asm.word_cmp c a b);[reflexivity|intros <- N;contradiction N;reflexivity]. Qed.
Lemma cmp_false(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g=n2w 0 ->asm.word_cmp c a b=false.
Proof. destruct(asm.word_cmp c a b);[intros <- Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma setv_other {F}(s:state 64 F) k v x:k<>x ->FLOOKUP(locals(set_var k v s))x=FLOOKUP(locals s)x.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma setv_here {F}(s:state 64 F) k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma op_word {F}(s:state 64 F) op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(EVERY _ _);[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[|discriminate];intro E;injection E as <-;exists w;reflexivity.
Qed.
Lemma mc_keep {F}(u z:state 64 F) args p ls rt o a:code u=guest_table ->entry_call u(strlit "memcpy")args p ls rt ->
memcpy_avoids u args a ->evaluate(p,set_locals ls(dec_clock u))=(o,z) ->memory z a=memory u a.
Proof.
intros Cu En Av Run.
exact(run_memory_cell p(set_locals ls(dec_clock u))a Cu(memcpy_summary u args p ls rt a Cu En Av)(p,set_locals ls(dec_clock u))(reached_root _ _)(Qz256.checked_callee _ _ _ _ _ _ Cu En)o z Run).
Qed.
(* buffer_read writes only [out,out+size): with that span at or below rec every protected frame cell is kept. *)


(* A local fixed along the intra-procedural reach. *)
Fixpoint nobind(k:varname)(p:prog 64):bool:=match p with
| Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(k=x)) && nobind k b
| While _ b=>nobind k b
| Seq a b|If _ a b=>nobind k a && nobind k b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>nobind k h
| _=>true end.
Lemma lk_child {F} k p(s:state 64 F) q u:keeps_local k p && nobind k p=true ->lchild p s q u ->
keeps_local k q && nobind k q=true /\FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A L;destruct L;cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A.
- split;[apply andb_true_iff;tauto|apply set_var_key;intro Q;subst;destruct A as(_ & N & _);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|exact(keeps_local_sound k(p,s)(proj1(proj1 A))None u H(or_introl eq_refl))].
- split;[destruct(negb _);apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[cbn[keeps_local nobind];apply andb_true_iff;tauto|].
exact(keeps_local_sound k(p,dec_clock s)(proj1 A)r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity)).
- destruct dst as[[[|] nm]|];cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A;
(split;[apply andb_true_iff;tauto|]);rewrite set_var_key;try reflexivity;
intro Q;subst;decompose[and]A;
match goal with H:negb(bool_decide(@eq _ ?x0 ?x0))=true |- _=>rewrite bool_decide_eq_true_2 in H by reflexivity;discriminate H end.
- split;[apply andb_true_iff;tauto|].
rewrite set_var_key;[reflexivity|intro Q;subst;destruct A as(_ & N & _);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
Qed.
Lemma lreach_lkeep {F} k root(e:state 64 F) q u:keeps_local k root && nobind k root=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros A R;enough(H:keeps_local k q && nobind k q=true /\FLOOKUP(locals u)k=FLOOKUP(locals e)k)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(lk_child k p s q u Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
(* Every reached call site's argument list occurs syntactically in the root. *)
Fixpoint allcalls(f:funname)(p:prog 64):list(list(exp 64)):=match p with
| Dec _ _ _ b|While _ b=>allcalls f b
| Seq a b|If _ a b=>allcalls f a++allcalls f b
| DecCall _ _ g args b=>(if bool_decide(g=f) then [args] else [])++allcalls f b
| panLang.Call k g args=>(if bool_decide(g=f) then [args] else [])++match k with Some(_,Some(_,(_,h)))=>allcalls f h |_=>[] end
| _=>[] end.
Lemma allcalls_child {F} f p(s:state 64 F) q u:lchild p s q u ->forall x,In x(allcalls f q) ->In x(allcalls f p).
Proof.
destruct 1;intros y I;cbn[allcalls];rewrite ?in_app_iff;auto.
destruct(negb _);auto.
Qed.
Lemma allcalls_reach {F} f root(e:state 64 F) q u args:lreach root e q u ->calls_here q f args ->In args(allcalls f root).
Proof.
intros R Here;enough(H:forall x,In x(allcalls f q) ->In x(allcalls f root)).
{ apply H;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[allcalls];
rewrite bool_decide_eq_true_2 by reflexivity;apply in_or_app;left;left;reflexivity. }
clear Here;induction R as[|p s q u R IH L];[auto|intros x I;exact(IH x(allcalls_child f p s q u L x I))].
Qed.
Lemma mmap_nth {A B}(f:A->option B) xs ys k x:extra.OPT_MMAP f xs=Some ys ->nth_error xs k=Some x ->exists y,nth_error ys k=Some y /\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;[destruct k;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N|-*;[injection N as <-;exists y0;auto|exact(IH ys' k eq_refl N)].
Qed.
(* buffer_read caller contract over its evaluated out (position 4) and size (position 3). *)




Lemma site_arg {F} f root(e u:state 64 F) q args k ex vs y:lreach root e q u ->calls_here q f args ->
map(fun a=>nth_error a k)(allcalls f root)=[Some ex] ->extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs k=Some y ->eval u ex=Some y.
Proof.
intros R Here M Av Nv;pose proof(allcalls_reach f root e q u args R Here)as I.
apply in_map with(f:=fun a=>nth_error a k)in I;rewrite M in I;destruct I as[Nk|[]].
destruct(mmap_nth _ _ _ k ex Av(eq_sym Nk))as(y' & Ny & Ey);rewrite Nv in Ny;injection Ny as <-;exact Ey.
Qed.
(* buffer_read caller contracts at op_push (tmp=alloc(32), size=nbytes<=32) and op_calldataload (tmp=alloc(32), size 32). *)
End Qz1038.

Module Qz1039.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Import Qz3e3 Qz3f2 Qz2c0.
Import Qz778 Qz1dd Qz77b Qz77a Qz1d1.
Import Qz77c Qz3e0 Qz3e7 Qz3e5.

Import Parameters.
Import Qz163 Qz2e3 Qz24e Qz3cd Qz2ef.
Import Qz779.
Import Qz96 Qz1e3.

Import Qz309.
Import Qz102b Qz310 Qz342 Qz248 Qz41a Qz15 Qz30f.
Import Qz41e Qz384 Qzf2 Qz953 Qzfc9 Qz1038.
Import Qz72a Qz3f0 Qz3aa Qz41f Qz44d Qzb2 Qz44f Qzaf.
(* From the single finish call back to the walk_choice state of the same fill iteration, and to that iteration's tag load
   k:=[nd+0], which puts nd in memaddrs. Each step is reached_incoming with computable fingerprints, then the parent is
   pinned exactly by reached_selected. *)


Definition k_dec:=match rlp_walk with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition child_dec:=match k_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition found_dec:=match child_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition scan_seq:=match found_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition scan_part:=match scan_seq with Seq a _=>a|_=>panLang.Skip end.
Definition pop_tail:=match fill_pop_arm with Seq _ b=>b|_=>panLang.Skip end.


Lemma scan_eq:scan_seq=Seq scan_part walk_choice. Proof. reflexivity. Qed.
Lemma found_eq:found_dec=Dec(strlit "found")One(panLang.Const(n2w 0))scan_seq. Proof. reflexivity. Qed.
Lemma child_eq:child_dec=Dec(strlit "child")One(panLang.Const(n2w 0))found_dec. Proof. reflexivity. Qed.


Definition mP(p:prog 64):bool:=match p with Seq a _=>calls_fin a|_=>false end.
Definition mW(p:prog 64):bool:=match p with If _ _ b=>mP b|_=>false end.
Definition mS(p:prog 64):bool:=match p with Seq _ b=>mW b|_=>false end.
Definition isDec(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with Dec k _ _ b=>bool_decide(k=strlit n) && m b|_=>false end.
Definition mF:=isDec "found" mS.
Definition mCh:=isDec "child" mF.
Definition mK:=isDec "k" mCh.
Definition back_props(m pm:prog 64->bool):Prop:=forallb(declaration_origin m(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent m pm)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent m pm)(fun _=>true)Qz15.entry_call=true /\m Qz15.entry_call=false.




Lemma back_step {F} m pm(start s:state 64 F) q:back_props m pm ->code start=guest_table ->
reached Qz15.entry_call start q s ->m q=true ->
exists p x,reached Qz15.entry_call start p x /\child_run p x q s /\pm p=true.
Proof.
intros(Dc & Pa & Ex & Rm)C At M.
destruct(reached_incoming m pm(fun _=>false)Dc Pa Qz15.entry_call start s q C Ex Rm At M)
as(p & x & Rp & Ed & [Ok|(f & args & ls & rt & Bad & _)]);[exists p,x;auto|discriminate Bad].
Qed.
Lemma pin {F} m(start x:state 64 F) p t:code start=guest_table ->guest_sites m Qz15.entry_call=[t] ->
reached Qz15.entry_call start p x ->m p=true ->p=t.
Proof. intros C G R M;pose proof(reached_selected m Qz15.entry_call start x p C R M)as I;rewrite G in I;destruct I as[<-|[]];reflexivity. Qed.




(* Composition with the ready walk. ready_choice_sites is ReadyWalkCertificate.ready_finish_sites without the premise that
   the finish call returns normally; readiness is a property of the choice state, and a reached finish entry need not
   return. choice_walks is the packed frame stack at reached choice states. *)
End Qz1039.

Module Qz103a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Import Qz1d0 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Import Qz3b2 Qza1 Qza2 Qz12c Qz343.
Import Qz3b3 Qz3b4 Qz112.
Import Qz3b5 Qz1dd.
Import Qzf5 Qzf3 Qz21f Qzf6 Qz77 Qz2ff Qz2f4 Qz2f1 Qz1e Qz6f Qz16 Qz2f3.
Import Qz3b6 Qz102 Qz116 Qzfc Qz303 Qz284 Qzed Qz106 Qz298 Qzf2.
Import Qz15 Qz6ca Qz701 Qz302 Qz6f8.
Import Qz715.
Import Qz716 Qz3e2.
Import Qz3f0.
Definition scratch_fill_quote:=outer_quote trie_ops_table (loop_extra rlp_walk fill_step_ticks scratch_walk_limit) guestFn__node_rlp_fill.
Definition scratch_fill_cost:=Eval vm_compute in match scratch_fill_quote with Some n=>n|None=>0 end.
Lemma scratch_fill_checked:scratch_fill_quote=Some scratch_fill_cost.
Proof. vm_compute;reflexivity. Qed.


Lemma scratch_fill_routine {F} root (start:state 64 F):scratch_walk_sites root start ->
reached_budget root start (function_body guestFn__node_rlp_fill) scratch_fill_cost.
Proof.
intro Size;refine(reached_quote_with_loops root start _ _ (trie_base_env root start) _ _ _ scratch_fill_checked).
cbn [function_body guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;injection P as <-;exact(scratch_walk_work root start Size).
Qed.
Definition scratch_wrapper_table:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",fallback_entry_price) |+ (strlit "_mpt_delete_node_body",packed_delete_cost)
|+ (strlit "_node_rlp_fill",scratch_fill_cost)).
Definition scratch_trie_root:=Eval vm_compute in match normal_lookup scratch_wrapper_table(strlit "mpt_root") with Some n=>n|None=>0 end.
End Qz103a.

Module Qz103b.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qzb Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz716.
Import Qz103a.
Definition scratch_traversal_root_quote:=full_root_calc fallback_set_price scratch_trie_root from_witness_work.
Definition scratch_traversal_root_price:=Eval vm_compute in match scratch_traversal_root_quote with Some n=>n|None=>0 end.
End Qz103b.

Module Qz103c.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qzb Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz3f0 Qz103a Qz103b.
Import Qz744.
Section MappedInverseCertificate.
Variable rollback:prog 64->state 64 HostMemory->Prop.
Hypothesis priced:forall root start,rollback root start ->reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)).




Local Opaque sorted_bal_price capped_word_price scratch_traversal_root_price counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.




End MappedInverseCertificate.
End Qz103c.

Module Qz103d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz41d Qz41a Qz3f3 Qzaf.
Import Qz41e.









Lemma walk_backedge {F} (s t:state 64 F):
child_run (While stack_guard rlp_walk) s (While stack_guard rlp_walk) t ->
trie_loop_on stack_guard s /\clock s<>0 /\evaluate(rlp_walk,dec_clock s)=(None,t).
Proof.
intro Edge;inversion Edge;subst;try discriminate.
destruct H6 as [->| ->].
- split;[eexists;split;eassumption|auto].
- exfalso;eapply(row_free_sound rlp_walk eq_refl F);eassumption.
Qed.
End Qz103d.

Module Qz103e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz6fa Qz701 Qz3de Qz15 Qz3e2.
Import alist.
Import Qz778 Qz1dd.
Local Opaque guest_table.
Import Qz779.
Import Qz1d1.
Import Qz3f9 Qz3f8.
Fixpoint has_walk_tail (p:prog 64):bool:=marks_walk_tail p ||
match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>has_walk_tail b
|Seq a b|If _ a b=>has_walk_tail a || has_walk_tail b
|_=>false end.
Fixpoint walk_spine (p:prog 64):bool:=match p with
|Dec _ _ _ b=>walk_spine b
|DecCall _ _ _ _ b=>(negb(marks_walk_tail p) || negb(has_walk_tail b)) && walk_spine b
|Seq a b=>negb(has_walk_tail a) && ((negb(marks_walk_tail p) || negb(has_walk_tail b)) && walk_spine b)
|If _ a b=>negb(has_walk_tail a || has_walk_tail b)
|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>negb(has_walk_tail b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=
let p:=fst(snd(snd d)) in (negb(has_walk_tail p) || bool_decide(fst d=strlit "_node_rlp_fill")) && walk_spine p.
Example guest_walk_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Lemma all_spines f ps b rt:FLOOKUP guest_table f=Some(ps,(b,rt)) ->
(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) && walk_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,rt)) ->(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) && walk_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_walk_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma walk_path_contains {F} (u:state 64 F) p s:caller_path marks_walk_tail fill_loop_tail u p s ->has_walk_tail p=true.
Proof.
induction 1;[reflexivity| | |];cbn [has_walk_tail];rewrite H;cbn;try assumption.
all:apply Bool.orb_true_iff;right;assumption.
Qed.
Definition walk_path_post {F} (post:state 64 F->Prop) p s:=forall u,caller_path marks_walk_tail fill_loop_tail u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop) p s:has_walk_tail p=false ->walk_path_post post p s.
Proof. intros Missing u P;pose proof(walk_path_contains u p s P);congruence. Qed.
Lemma clean_walk_spine p:has_walk_tail p=false ->walk_spine p=true.
Proof.
induction p;cbn [has_walk_tail walk_spine];try reflexivity;
repeat match goal with |-context[match ?o with _=>_ end]=>destruct o as [o|] || destruct o end;
intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false |-context[?x]=>rewrite H end;
cbn;auto.
Qed.
End Qz103e.

Module Qz103f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz6fa Qz701 Qz3de Qz15 Qz3e2.
Import alist.
Import Qz778 Qz1dd.
Local Opaque guest_table.
Import Qz779.
Import Qz1d1.
Import Qz3f9 Qz3f8 Qz103e Qz303 Qz3f0 Qzaf.
Local Opaque guest_table.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached Qz15.entry_call start (function_body guestFn__node_rlp_fill) st ->
walk_path_post post (function_body guestFn__node_rlp_fill) st.
Definition spine_fact p s:=walk_spine p=true /\walk_path_post post p s.
Lemma off_spine p s:has_walk_tail p=false ->spine_fact p s.
Proof. intro H;exact(conj(clean_walk_spine p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->
reached Qz15.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C (vs & _ & L & _) R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D)) as [Name Sp].
split;[exact Sp|destruct(has_walk_tail p) eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite decl_node_rlp_fill in D;injection D as _ <- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=guest_table ->reached Qz15.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as [Sp Post];pose proof(path_code _ _ C _ _ R) as Code;destruct H;cbn [walk_spine] in Sp.
+ split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+ apply andb_true_iff in Sp as [No _];apply off_spine,Bool.negb_true_iff,No.
+ apply andb_true_iff in Sp as [_ Rest];apply andb_true_iff in Rest as [Safe S].
destruct(marks_walk_tail(Seq p q)) eqn:Mark.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;eassumption].
+ apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as [A B];destruct(negb _);apply off_spine;assumption.
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply off_spine;cbn [has_walk_tail marks_walk_tail];apply Bool.negb_true_iff,Sp.
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply andb_true_iff in Sp as [Safe S];destruct(marks_walk_tail(DecCall key sh f args q)) eqn:Marked.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.
Theorem at_guest_walk_tail s:code start=guest_table ->reached Qz15.entry_call start fill_loop_tail s ->post s.
Proof. intros C Site;exact(proj2(every_spine_post _ _ C Site) s (at_mark marks_walk_tail fill_loop_tail s eq_refl)). Qed.
End Transfers.

Import Qz2ef.
Theorem installed_walk_tail {F} (start s:state 64 F): mapped start ->
(forall st,reached Qz15.entry_call start (function_body guestFn__node_rlp_fill) st ->
guest_arenas st) ->
reached Qz15.entry_call start fill_loop_tail s ->guest_arenas s /\exists q,packed_walk s q [q].
Proof.
intros M Sites Visit;eapply(at_guest_walk_tail (fun st=>guest_arenas st /\exists q,packed_walk st q [q]) start);[|exact(proj1 M)|exact Visit].
intros st R dest Path;destruct(first_fill_path st dest (path_mapped _ _ _ _ M R) (Sites _ R) Path) as (A & q & node & Stack & _);split;[exact A|exists q;exact Stack].
Qed.
End Qz103f.

Module Qz1040.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz6fa Qz701 Qz3de Qz15 Qz3e2.
Import alist.
Import Qz778 Qz1dd.
Local Opaque guest_table.
Import Qz779.
Import Qz1d1.
Import Qz3f9 Qz3f8.
Import Qz103d Qz103f.
Definition looks_like_walk (p:prog 64):=match p with
|While _ (Dec k _ _ _)=>bool_decide(k=strlit "nd")|_=>false end.
Definition check_edge p child (below:list(prog 64)):=
if looks_like_walk child then p::below else below.
Fixpoint walk_parents (p:prog 64):list(prog 64):=match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>check_edge p b(walk_parents b)
|Seq a b|If _ a b=>check_edge p a(walk_parents a)++check_edge p b(walk_parents b)
|_=>[] end.
Definition parents_in_decl(d:funname*(list(varname*shape)*(prog 64*shape))):=walk_parents(fst(snd(snd d))).
Definition unmarked_decl(d:funname*(list(varname*shape)*(prog 64*shape))):=negb(looks_like_walk(fst(snd(snd d)))).
Example guest_walk_parents:flat_map parents_in_decl(functions guestAst)=[fill_loop_tail].
Proof. vm_compute;reflexivity. Qed.
Example walk_is_never_function_body:forallb unmarked_decl(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition valid_parents p:=forall q,In q(walk_parents p) ->q=fill_loop_tail.
Local Transparent guest_table.
Lemma called_parent_facts f ps b rt:FLOOKUP guest_table f=Some(ps,(b,rt)) ->
valid_parents b /\looks_like_walk b=false.
Proof.
change guest_table with (FUPDATE_LIST FEMPTY(functions guestAst)).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;split.
- intros q InQ;assert(Found:In q(flat_map parents_in_decl(functions guestAst))) by
(apply in_flat_map;exists(f,(ps,(b,rt)));split;assumption).
rewrite guest_walk_parents in Found;destruct Found as [Eq|[]];symmetry;exact Eq.
- pose proof walk_is_never_function_body as OK;rewrite forallb_forall in OK;apply Bool.negb_true_iff;exact(OK _ L).
Qed.
Local Opaque guest_table.
Definition edge_facts (p:prog 64) (children:list(prog 64)):=forall q,In q children ->q=fill_loop_tail.
Lemma one_edge_facts p b:edge_facts p(check_edge p b(walk_parents b)) ->
valid_parents b /\(looks_like_walk b=true ->p=fill_loop_tail).
Proof.
unfold edge_facts,check_edge;destruct(looks_like_walk b);intros H;split;try discriminate;
[intros q K;apply H;right;exact K|intros;apply H;left;reflexivity|exact H].
Qed.
Lemma two_edge_facts p a b:edge_facts p(check_edge p a(walk_parents a)++check_edge p b(walk_parents b)) ->
(valid_parents a /\(looks_like_walk a=true ->p=fill_loop_tail)) /\
(valid_parents b /\(looks_like_walk b=true ->p=fill_loop_tail)).
Proof. intro H;split;apply one_edge_facts;intros q K;apply H;apply in_or_app;auto. Qed.
End Qz1040.

Module Qz1041.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz6fa Qz701 Qz3de Qz15 Qz3e2.
Import alist.
Import Qz778 Qz1dd.
Local Opaque guest_table.
Import Qz779.
Import Qz1d1.
Import Qz3f9.

Import Qz1040 Qz103f Qz103d Qz3f0 Qz41e Qz3f8 Qzaf.
Lemma parent_at_call {F} (s:state 64 F) name args b ls rt:code s=guest_table ->
Qz1d0.entry_call s name args b ls rt ->valid_parents b /\looks_like_walk b=false.
Proof.
intros C (vs & Args & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table name) as [[ps [p sh]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate];eapply called_parent_facts;exact D.
Qed.
Lemma live_walk_edge {F} (s t:state 64 F) p q:code s=guest_table ->valid_parents p ->
child_run p s q t -> valid_parents q /\(looks_like_walk q=true -> p=fill_loop_tail \/p=q).
Proof.
intros C P Edge;destruct Edge.
- destruct(one_edge_facts _ _ P);auto.
- destruct(two_edge_facts _ _ _ P) as [[V Parent] _];auto.
- destruct(two_edge_facts _ _ _ P) as [_ [V Parent]];auto.
- destruct(two_edge_facts _ _ _ P) as [[V1 Parent1] [V2 Parent2]];destruct(negb _);auto.
- destruct(parent_at_call _ _ _ _ _ _ C H) as [V N];split;[exact V|congruence].
- destruct(parent_at_call _ _ _ _ _ _ C H) as [V N];split;[exact V|congruence].
- destruct(one_edge_facts _ _ P);auto.
- auto.
- destruct(one_edge_facts _ _ P);auto.
- destruct(one_edge_facts _ _ P);auto.
Qed.
Lemma reached_walk_parents {F} (start s:state 64 F) p:code start=guest_table ->
reached Qz15.entry_call start p s ->valid_parents p.
Proof.
intros C Site;induction Site;[intros q []|].
exact(proj1(live_walk_edge _ _ _ _ (path_code _ _ C _ _ Site) IHSite H)).
Qed.
Import Qz2ef Qz3f6.
Definition healthy_walk {F} (s:state 64 F):=guest_arenas s /\exists sp frames,packed_walk s sp frames.
Definition fill_entry_arenas {F} (start:state 64 F):=
forall st,reached Qz15.entry_call start (function_body guestFn__node_rlp_fill) st ->guest_arenas st.

Lemma installed_first_entry {F} (start s u:state 64 F) p:mapped start ->fill_entry_arenas start ->
p<>While stack_guard rlp_walk ->reached Qz15.entry_call start p s ->
child_run p s (While stack_guard rlp_walk) u ->healthy_walk u.
Proof.
intros Map Install Different Site Edge;pose proof(proj1 Map) as C.
destruct(live_walk_edge _ _ _ _ (path_code _ _ C _ _ Site) (reached_walk_parents _ _ _ C Site) Edge)
as [_ Parent];destruct(Parent eq_refl) as [->|Eq];[|contradiction].
assert(Eq:u=s) by(inversion Edge;reflexivity).
subst u;destruct(installed_walk_tail start s Map Install Site) as (A & q & Stack);split;[exact A|exists q,[q];exact Stack].
Qed.
Lemma packed_guard_move {F} root (start s t:state 64 F) sp frames:
reached root start (While stack_guard rlp_walk) s ->mapped s ->guest_arenas s ->
packed_walk s sp frames ->trie_loop_on stack_guard s ->clock s<>0 ->
preserved_finish_links root start ->evaluate(rlp_walk,dec_clock s)=(None,t) ->
exists next after,packed_walk t next after /\push_or_pop sp next frames after.
Proof.
intros Here Map Arena Stack (w & G & On) Clock Protect Run;destruct frames as [|q rest].
- destruct Stack as (_ & _ & Top & _).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0))) in Top.
cbn [stack_guard run_guard eval] in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord w)) in G;injection G as <-;contradiction.
- assert(Body:reached root start rlp_walk (dec_clock s)) by(eapply reached_child;[exact Here|eapply while_body_run;eassumption]).
exact(packed_walk_iteration root start (dec_clock s) t sp q rest Body (proj1 Map) Arena Stack Protect Run).
Qed.
Theorem every_walk_layout {F} (start s:state 64 F):mapped start ->fill_entry_arenas start ->
preserved_finish_links Qz15.entry_call start ->reached Qz15.entry_call start (While stack_guard rlp_walk) s ->healthy_walk s.
Proof.
intros M Init Protect Site;remember (While stack_guard rlp_walk) as walk eqn:Target in Site.
induction Site as [|p s prog u Prev IH Edge];[discriminate|].
destruct(classical_dec(p=While stack_guard rlp_walk)) as [Same|Other];subst prog.
2:{ exact(installed_first_entry start s u p M Init Other Prev Edge). }
subst p;destruct(walk_backedge s u Edge) as (On & Clock & Run).
destruct(IH eq_refl) as (A & sp & frames & Stack).
pose proof(path_mapped _ _ _ _ M Prev) as Map.
destruct(packed_guard_move _ _ _ _ _ _ Prev Map A Stack On Clock Protect Run) as (next & after & New & _).
split;[exact(walk_keeps_arenas (dec_clock s) u None Map A Run Logic.I)|exists next,after;exact New].
Qed.
Theorem installed_packed_walk {F} (start:state 64 F):mapped start ->fill_entry_arenas start ->
preserved_finish_links Qz15.entry_call start ->scratch_walk_sites Qz15.entry_call start.
Proof.
intros M Init Protect;split.
- intros s Visit _;exact(proj2(every_walk_layout start s M Init Protect Visit)).
- intros s t sp frames Visit Map Stack On Clock Run _.
exact(packed_guard_move _ _ _ _ _ _ Visit Map (proj1(every_walk_layout start s M Init Protect Visit)) Stack On Clock Protect Run).
Qed.
End Qz1041.

Module Qz1042.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qzb Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz3f0 Qz103a Qz103b.
Import Qz744.
Import Qz103c Qz1041 Qz41e Qz26.
Import Qz41b Qz44b Qz44e Qz2ef Qz41a Qz8a.
Definition measured_finish_sites {F} root (start:state 64 F):=
forall u sp fr rest,reached root start walk_choice u ->packed_walk u sp(fr::rest) ->
forall t,evaluate(fill_finish_call,u)=(None,t) ->exists node,has_word u(strlit "nd")node /\
(finish_leaf_data u fr node \/finish_extension_data u fr node \/finish_branch_data u fr node).
Theorem measured_finish_preserves {F} root (start:state 64 F):
mapped start ->measured_finish_sites root start ->preserved_finish_links root start.
Proof.
intros M Sites u sp fr rest At P t Call.
destruct(Sites _ _ _ _ At P _ Call) as (node & Nd & [Leaf|[Ext|Branch]]);
[apply(leaf_finish_links u t sp fr rest node)|apply(extension_finish_links u t sp fr rest node)|apply(branch_finish_links u t sp fr rest node)];
try assumption;exact(path_mapped _ _ _ _ M At).
Qed.
End Qz1042.

Module Qz1043.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Import Qz3e3 Qz3f2 Qz2c0.
Import Qz778 Qz1dd Qz77b Qz77a Qz1d1.
Import Qz77c Qz3e0 Qz3e7 Qz3e5.

Import Parameters.
Import Qz163 Qz2e3 Qz24e Qz3cd Qz2ef.
Import Qz779.
Import Qz96 Qz1e3.

Import Qz309.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb94 Qz1a0 Qzb57 Qz8a Qz3f4 Qz41d.
Import Qz1039 Qzb97 Qzb96 Qzb82 Qzb76 Qzb81 Qzb95 Qzb90 Qzb85 Qz936 Qzb6d Qz428 Qzf5 Qz3f3 Qz1042 Qz452 Qz3f0 Qzaf Qzb2 Qz3aa Qz419 Qz2c0 Qz8e9 Qz953 Qz1e.
Import Qz258 ProtectedGlobal Qza1 Qz16 Qz3f6 Qz103d Qz2f3.
Import Qz310 Qz342 Qz248 Qz41a Qz15 Qz30f Qz41e Qzf2 Qz1d0.
(* Reached-choice producer for indexed tries. A walk loop head w satisfies loop_inv (the indexed walk invariant that
   IndexedEncodingRow preserves). Every reached walk_choice state u is reached from such a head through the iteration's
   declarations and scan (choice_chain); along that prefix the scan lemmas keep the invariant and resume_indexed_frame gives
   finish_data for the top frame (chain_finish_data), whether or not the iteration then returns. *)
Definition loop_inv {F}(s:state 64 F) h live kinds:=mapped s /\guest_arenas s /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier /\
exists sp frames hp,packed_walk s sp frames /\split_path_pool s h hp live kinds /\indexed_node_data s h live kinds /\
indexed_walk_frames s frames hp live kinds.
Definition walk_loop:prog 64:=While stack_guard rlp_walk.
Definition nd_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "top");panLang.Const(n2w 8)]).
Definition k_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 0)]).
Lemma walk_eq:rlp_walk=Dec(strlit "nd")One nd_read k_dec. Proof. reflexivity. Qed.
Lemma k_eq2:k_dec=Dec(strlit "k")One k_read child_dec. Proof. reflexivity. Qed.
Lemma scan_part_eq:scan_part=scan_choices. Proof. reflexivity. Qed.
Definition mR:=isDec "nd" mK.
Definition mL(p:prog 64):bool:=match p with While _ b=>mR b|_=>false end.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz15.entry_call=[scan_seq] /\guest_sites mF Qz15.entry_call=[found_dec] /\
guest_sites mCh Qz15.entry_call=[child_dec] /\guest_sites mK Qz15.entry_call=[k_dec] /\
guest_sites mR Qz15.entry_call=[rlp_walk] /\guest_sites mL Qz15.entry_call=[walk_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F) vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).


Theorem chain_finish_data {F}(w u:state 64 F) h live kinds vnd vk:loop_inv w h live kinds ->
eval(dec_clock w)nd_read=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->
evaluate(scan_choices,pre_scan(dec_clock w)vnd vk)=(None,u) ->
forall sp fr rest,packed_walk u sp(fr::rest) ->exists node,has_word u(strlit "nd")node /\finish_data u fr node.
Proof.
intros(M & Ar & Lay & sp0 & frames0 & hp & Pk & Pool & Typed & Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_ & _ & Top & _);cbn[parent_of]in Top.
pose proof Pu as(_ & _ & Tu & Lu);cbn[parent_of]in Tu;destruct Lu as(_ & Nz & _).
assert(Keep:FLOOKUP(locals u)top_key=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))top_key)
by exact(keeps_local_sound top_key(scan_choices,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold has_word in Top,Tu;rewrite Tu in Keep;unfold pre_scan,top_key in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr & Room & n & i & Inn & Bi & Ncell & Cur & Data) & Wait).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof Pk as(G & Low & Top & Links);cbn[parent_of]in Top.
assert(Top0:has_word(dec_clock w)top_key fr0)by exact Top.
pose proof(actual_frame_value _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=trie_block_tag(kinds n))in Tg;subst tag.
assert(Ndw:has_word(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(trie_block_tag(kinds n)))by(apply(actual_frame_value _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(trie_block_tag(kinds n))))in Scan.
assert(K:has_word en top_key fr0 /\has_word en(strlit "nd")n /\has_word en(strlit "k")(trie_block_tag(kinds n)) /\has_word en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,top_key,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Me:mapped en)by exact M.
assert(Pack:packed_walk en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' & fp & sp' & (H' & Fp & Sp') & Ord).
rewrite Hp in H';injection H' as <-;rewrite G in Sp';injection Sp' as <-.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du & _).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su & Pu' & Tu & _).
destruct(scan_waiting_ancestors en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au & Lu & _ & _).
pose proof Pu as(_ & _ & Tf & _);pose proof Su as(_ & _ & Tf0 & _);cbn[parent_of]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold has_word in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Scan Me).
exists n;split.
- unfold has_word;rewrite(keeps_local_sound(strlit "nd")(scan_choices,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du).
Qed.
(* measured_finish_sites from the loop-head invariant. *)


Local Example walk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)rlp_walk=true /\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)rlp_walk=true.
Proof. vm_compute;split;reflexivity. Qed.
(* One loop iteration keeps loop_inv (IndexedEncodingRow, arenas, mapping and sponge globals). *)
Theorem loop_inv_step {F}(w u:state 64 F) h live kinds:loop_inv w h live kinds ->
child_run walk_loop w walk_loop u ->loop_inv u h live kinds.
Proof.
intros(M & Ar & Lay & sp & frames & hp & Pk & Pool & Typed & Frames)Edge.
destruct(walk_backedge w u Edge)as(_ & _ & Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(walk_backedge w u Edge)as((g & Eg & Ng) & _ & _);pose proof Pk as(_ & _ & Top & _);cbn[parent_of]in Top.
unfold stack_guard,run_guard in Eg;cbn[eval]in Eg;unfold has_word,top_key in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as <-;apply Ng;reflexivity. }
destruct(indexed_encoding_row(dec_clock w)u h hp h sp fr rest live kinds Md Ar Pk Pool Typed Frames(N.le_refl _)Lay Run)
as(frames' & ptr & next & Pk' & Pool' & Typed' & Frames' & _).
destruct walk_sponge as(Cs & Cp).
split;[exact(mapped_preserved _ _ _ _ Run Md)|split;[exact(walk_keeps_arenas(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold keccak_scratch_layout in *;
rewrite(full_globals_sound _ _(preserves_key_sound(strlit "keccak_st")8)rlp_walk Cs(dec_clock w)u _(proj1 Md)Run),
(full_globals_sound _ _(preserves_key_sound(strlit "keccak_pad")8)rlp_walk Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool'(conj Typed' Frames'))).
Qed.
(* Induction over reached loop heads: back edges keep loop_inv; first entries (from the fill prefix) supply it. *)
End Qz1043.

Module Qz1044.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz3f6 Qz25d Qz432 Qz1e Qz1e3 Qzb55 Qzaf Qz61d Qz15.
Import Qz452 Qz455 Qzb68.
Import Qzb7a Qzb76 Qz1a0 Qz8e9 Qz45e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz1043 Qz1039 Qz310 Qz342 Qz3f8 Qz3f5 Qzb7a Qzb71 Qzb54 Qz3f6 Qzb98 Qzb70 Qzb6f Qzb6d Qz7a6 Qz1d0 Qz15 Qz30f Qz102a Qzb9a Qzb79 Qz209 Qz1042.
(* First entry of the walk loop from a reached typed fill entry: loop_inv at the first loop head, from reach rather than a
   returning fill. The parent edge into the loop is classified (only fill_loop_tail enters it normally), the fill prefix is
   recovered by pinned back-steps (mark, alloc, three stores, begin, Dec top), and lead's root_setup lemmas and the indexed
   pool transfer give the invariant. *)
Definition FB:=function_body guestFn__node_rlp_fill.
Definition fr_dec:=match FB with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition st0:=match root_body with Seq a _=>a|_=>panLang.Skip end.
Definition rb1:=match root_body with Seq _ b=>b|_=>panLang.Skip end.
Definition st8:=match rb1 with Seq a _=>a|_=>panLang.Skip end.
Definition rb2:=match rb1 with Seq _ b=>b|_=>panLang.Skip end.
Definition st16:=match rb2 with Seq a _=>a|_=>panLang.Skip end.
Definition rb3:=match rb2 with Seq _ b=>b|_=>panLang.Skip end.
Definition beg:=match rb3 with Seq a _=>a|_=>panLang.Skip end.
Definition top_dec:=match rb3 with Seq _ b=>b|_=>panLang.Skip end.
Definition tail2:=match fill_loop_tail with Seq _ b=>b|_=>panLang.Skip end.
Lemma fb_eq:FB=DecCall(strlit "mark")One(strlit "scratch_mark")[]fr_dec. Proof. reflexivity. Qed.
Lemma frdec_eq:fr_dec=DecCall(strlit "fr")One(strlit "scratch_alloc")[panLang.Const(n2w 48)]root_body. Proof. reflexivity. Qed.
Lemma rb_eq:root_body=Seq st0 rb1. Proof. reflexivity. Qed.
Lemma rb1_eq:rb1=Seq st8 rb2. Proof. reflexivity. Qed.
Lemma rb2_eq:rb2=Seq st16 rb3. Proof. reflexivity. Qed.
Lemma rb3_eq:rb3=Seq beg top_dec. Proof. reflexivity. Qed.
Lemma top_eq:top_dec=Dec(strlit "top")One(Var Local(strlit "fr"))fill_loop_tail. Proof. reflexivity. Qed.


Lemma setup_eq:root_setup=Seq st0(Seq st8(Seq st16 beg)). Proof. reflexivity. Qed.
Lemma loop_eq:fill_encoding_loop=walk_loop. Proof. reflexivity. Qed.
Definition gLT(p:prog 64):bool:=match p with Seq a _=>mL a|_=>false end.
Definition gTop:=isDec "top" gLT.
Definition gSR(m:prog 64->bool)(p:prog 64):bool:=match p with Seq _ b=>m b|_=>false end.
Definition gR3:=gSR gTop.
Definition gR2:=gSR gR3.
Definition gR1:=gSR gR2.
Definition gR0:=gSR gR1.
Definition gDC(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with DecCall k _ _ _ b=>bool_decide(k=strlit n) && m b|_=>false end.
Definition gFr:=gDC "fr" gR0.
Definition gMk:=gDC "mark" gFr.
Definition sBad(p:prog 64):bool:=match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>mL b|Seq _ b=>mL b|If _ a b=>mL a || mL b
|panLang.Call(Some(_,Some(_,(_,b))))_ _=>mL b|_=>false end.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz15.entry_call=[fill_loop_tail] /\guest_sites gTop Qz15.entry_call=[top_dec] /\
guest_sites gR3 Qz15.entry_call=[rb3] /\guest_sites gR2 Qz15.entry_call=[rb2] /\guest_sites gR1 Qz15.entry_call=[rb1] /\
guest_sites gR0 Qz15.entry_call=[root_body] /\guest_sites gFr Qz15.entry_call=[fr_dec] /\guest_sites gMk Qz15.entry_call=[FB] /\
guest_sites sBad Qz15.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma no_loop_body {F}(s:state 64 F) f args ls rt:code s=guest_table ->Qz1d0.entry_call s f args walk_loop ls rt ->False.
Proof.
intros C En;destruct first_checks as(_ & _ & _ & _ & _ & _ & _ & DcL).
pose proof(marked_call_origin mL(fun _=>false)DcL s f args walk_loop ls rt C En eq_refl)as Bad;discriminate Bad.
Qed.
(* Only fill_loop_tail enters the loop through a normal edge. *)
Lemma first_edge {F}(start s u:state 64 F) p:code start=guest_table ->p<>walk_loop ->
reached Qz15.entry_call start p s ->child_run p s walk_loop u ->p=fill_loop_tail /\u=s.
Proof.
intros C Other Rp Edge;destruct first_checks as(_ & _ & _ & _ & _ & _ & _ & DcL);destruct first_sites as(S1 & _ & _ & _ & _ & _ & _ & _ & SB).
inversion Edge;subst.
all:try solve[exfalso;pose proof(reached_selected sBad _ _ _ _ C Rp ltac:(vm_compute;reflexivity))as I;rewrite SB in I;exact I].
all:try solve[exfalso;match goal with En:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
pose proof(marked_call_origin mL(fun _=>false)DcL _ _ _ _ _ _(path_code _ _ C _ _ Rp)En ltac:(vm_compute;reflexivity))as Bad;discriminate Bad end].
all:try solve[exfalso;apply Other;assumption].
all:try solve[split;[exact(pin _ _ _ _ _ C S1 Rp ltac:(vm_compute;reflexivity))|reflexivity]].
all:try solve[exfalso;match goal with H:(if ?c then _ else _)=walk_loop |- _=>destruct c;subst end;
pose proof(reached_selected sBad _ _ _ _ C Rp ltac:(cbn[sBad];apply Bool.orb_true_iff;first[left;vm_compute;reflexivity|right;vm_compute;reflexivity]))as I;
rewrite SB in I;exact I].
all:try solve[exfalso;apply Other;reflexivity].
all:exfalso;match goal with Rx:reached _ _ _ ?x,En:Qz1d0.entry_call ?x _ _ _ _ _ |- _=>exact(no_loop_body _ _ _ _ _(Qz1dd.path_code _ _ C _ _ Rx)En) end.
Qed.




(* The reached-choice producer: typed fill entries give measured finish data at every reached walk choice. *)
End Qz1044.

Module Qz1045.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz3f6 Qz25d Qz432 Qz1e Qz1e3 Qzb55 Qzaf Qz61d Qz15.
Import Qz452 Qz455 Qzb68.
Import Qzb7a Qzb76 Qz1a0 Qz8e9 Qz45e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz310 Qz342 Qz3f8 Qz3f5 Qzb7a Qzb71 Qzb54 Qz3f6 Qzb98 Qzb70 Qzb6f Qzb6d Qz7a6 Qz1d0 Qz15 Qz30f Qz102a Qzb9a Qzb79 Qz209 Qz1042.
Import Qz3f3 Qz1039 Qz1043 Qz1044.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz15.entry_call=[fill_loop_tail] /\guest_sites gTop Qz15.entry_call=[top_dec] /\
guest_sites gR3 Qz15.entry_call=[rb3] /\guest_sites gR2 Qz15.entry_call=[rb2] /\guest_sites gR1 Qz15.entry_call=[rb1] /\
guest_sites gR0 Qz15.entry_call=[root_body] /\guest_sites gFr Qz15.entry_call=[fr_dec] /\guest_sites gMk Qz15.entry_call=[FB] /\
guest_sites sBad Qz15.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz15.entry_call=[scan_seq] /\guest_sites mF Qz15.entry_call=[found_dec] /\
guest_sites mCh Qz15.entry_call=[child_dec] /\guest_sites mK Qz15.entry_call=[k_dec] /\
guest_sites mR Qz15.entry_call=[rlp_walk] /\guest_sites mL Qz15.entry_call=[walk_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F) vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
(* Per-entry classification: an indexed (typed) fill entry, or a witness fill with local choice evidence. Heads and choices are
   attributed to the fill entry whose activation reaches them. *)
Definition typed_fill_entry {F}(e:state 64 F):=exists h node,mapped e /\guest_arenas e /\has_word e(strlit "node")node /\
typed_encoding_root e h node /\keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier.
Definition witness_fill_entry {F}(e:state 64 F):=forall u sp fr rest,reached FB e walk_choice u ->packed_walk u sp(fr::rest) ->
forall t,evaluate(fill_finish_call,u)=(None,t) ->exists node,has_word u(strlit "nd")node /\finish_data u fr node.



(* choice_chain together with the forward path: any local reach of the loop head reaches the choice. *)
Theorem choice_path {F}(start u:state 64 F):code start=guest_table ->reached Qz15.entry_call start walk_choice u ->
exists w vnd vk,reached Qz15.entry_call start walk_loop w /\eval(dec_clock w)nd_read=Some vnd /\
eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk /\evaluate(scan_choices,pre_scan(dec_clock w)vnd vk)=(None,u) /\
(forall r(st:state 64 F),reached r st walk_loop w ->reached r st walk_choice u).
Proof.
intros C R;destruct back_checks2 as(B3 & B4 & B5 & B6 & B7 & B8);destruct site_checks2 as(S3 & S4 & S5 & S6 & S7 & S8).
destruct(back_step _ _ start _ _ B3 C R ltac:(vm_compute;reflexivity))as(p3 & x3 & R3 & E3 & M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite scan_eq in E3;inversion E3 as[| |? ? ? ? Scan| | | | | | |];subst.
destruct(back_step _ _ start _ _ B4 C R3 ltac:(vm_compute;reflexivity))as(p4 & x4 & R4 & E4 & M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite found_eq in E4;inversion E4 as[? ? ? ? ? v4 Ev4 _| | | | | | | | |];subst.
destruct(back_step _ _ start _ _ B5 C R4 ltac:(vm_compute;reflexivity))as(p5 & x5 & R5 & E5 & M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite child_eq in E5;inversion E5 as[? ? ? ? ? v5 Ev5 _| | | | | | | | |];subst.
destruct(back_step _ _ start _ _ B6 C R5 ltac:(vm_compute;reflexivity))as(p6 & x6 & R6 & E6 & M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite k_eq2 in E6;inversion E6 as[? ? ? ? ? vk Ek _| | | | | | | | |];subst.
destruct(back_step _ _ start _ _ B7 C R6 ltac:(vm_compute;reflexivity))as(p7 & x7 & R7 & E7 & M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite walk_eq in E7;inversion E7 as[? ? ? ? ? vnd Enw _| | | | | | | | |];subst.
destruct(back_step _ _ start _ _ B8 C R7 ltac:(vm_compute;reflexivity))as(p8 & x8 & R8 & E8 & M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8 as E8c;unfold walk_loop in E8;inversion E8;subst.
cbn[eval]in Ev4,Ev5;injection Ev4 as <-;injection Ev5 as <-.
exists x8,vnd,vk;split;[exact R8|split;[exact Enw|split;[exact Ek|split;[rewrite<-scan_part_eq;exact Scan|]]]].
intros r st Rw.
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[exact Rw|exact E8c].

Qed.
(* Every reached loop head is attributed to a reached fill entry that reaches it locally; typed entries carry loop_inv. *)




(* Indexed-or-witness composition: each reached fill entry is typed, or supplies local measured finish sites. *)


(* Layout split: the shared setup (mapped, arenas, keccak layout) holds at every reached fill (lead's reached_fill_setup);
   the classification then only needs the local root facts. *)
Definition fill_setup_all {F}(start:state 64 F):=forall e,reached Qz15.entry_call start FB e ->
mapped e /\guest_arenas e /\keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier.
Definition typed_root_entry {F}(e:state 64 F):=exists h node,has_word e(strlit "node")node /\typed_encoding_root e h node.
End Qz1045.

Module Qz1046.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1dd Qz1038 Qzd Qzf Qz1d0 Qz30f Qz1029 Qz15.

Definition calls_from f (d:funname*(list(varname*shape)*(prog 64*shape))) :=
match allcalls f (fst(snd(snd d))) with []=>[]|_=>[fst d] end.
Definition guest_callers f:=flat_map(calls_from f)(functions guestAst).

Lemma calling_declaration fs g ps b rt f args:
FLOOKUP(FUPDATE_LIST FEMPTY fs)g=Some(ps,(b,rt)) ->In args(allcalls f b) ->In g(flat_map(calls_from f)fs).
Proof.
intros D Site;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V.
apply in_flat_map;exists(g,(ps,(b,rt)));split;[exact V|].
unfold calls_from;cbn[fst snd];destruct(allcalls f b);[contradiction|now left].
Qed.

Local Opaque guestAst.
Theorem unique_guest_caller {F} root(start caller:state 64 F) q f args g params body result:
code start=guest_table ->allcalls f root=[] ->guest_callers f=[g] ->
FLOOKUP guest_table g=Some(params,(body,result)) ->
reached root start q caller ->calls_here q f args ->
exists site before xs ls,reached root start site before /\calls_here site g xs /\
Qz1d0.entry_call before g xs body ls result /\lreach body(set_locals ls(dec_clock before))q caller.
Proof.
intros C Init Only Decl At Here.
destruct(activation_split _ _ _ _ At)as[Local|(p & s & name & xs & b & ls & rt & Path & Call & Enter & Local)].
{ pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as I;now rewrite Init in I. }
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path)in L.
destruct(FLOOKUP guest_table name)as[[ps [pc sh]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate].
assert(DF:FLOOKUP(FUPDATE_LIST FEMPTY (functions guestAst))name=Some(ps,(pc,sh))) by exact D.
pose proof(calling_declaration (functions guestAst) _ _ _ _ _ _ DF (allcalls_reach _ _ _ _ _ _ Local Here))as Member.
change(In name(guest_callers f))in Member;rewrite Only in Member;destruct Member as[Eq|[]];subst name;rewrite Decl in D;injection D as <- <- <-.
exists p,s,xs,ls;auto.
Qed.

Example reflected_fill_callers:
guest_callers(strlit "_node_rlp_fill")=[strlit "node_rlp"] /\
guest_callers(strlit "node_rlp")=[strlit "node_hash"] /\
guest_callers(strlit "node_hash")=[strlit "mpt_root"].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Abbreviation rlp_name:=(strlit "node_rlp").
Local Abbreviation hash_name:=(strlit "node_hash").
Local Abbreviation root_name:=(strlit "mpt_root").
Local Abbreviation fill_name:=(strlit "_node_rlp_fill").
Example wrapper_decls:
FLOOKUP guest_table rlp_name=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP guest_table hash_name=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)) /\
FLOOKUP guest_table root_name=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem fill_call_root_chain {F}(start caller:state 64 F) q args:
code start=guest_table ->reached Qz15.entry_call start q caller ->calls_here q fill_name args ->
exists root_entry hash_site hash_caller hash_args hash_locals
rlp_site rlp_caller rlp_args rlp_locals,
reached Qz15.entry_call start(function_body guestFn_mpt_root)root_entry /\
lreach(function_body guestFn_mpt_root)root_entry hash_site hash_caller /\
calls_here hash_site hash_name hash_args /\
Qz1d0.entry_call hash_caller hash_name hash_args(function_body guestFn_node_hash)hash_locals One /\
lreach(function_body guestFn_node_hash)(set_locals hash_locals(dec_clock hash_caller))rlp_site rlp_caller /\
calls_here rlp_site rlp_name rlp_args /\
Qz1d0.entry_call rlp_caller rlp_name rlp_args(function_body guestFn_node_rlp)rlp_locals (Comb[One;One]) /\
lreach(function_body guestFn_node_rlp)(set_locals rlp_locals(dec_clock rlp_caller))q caller.
Proof.
intros C At Here;destruct reflected_fill_callers as(R & H & T);destruct wrapper_decls as(DR & DH & DT).
destruct(unique_guest_caller Qz15.entry_call start caller q fill_name args _ _ _ _ C eq_refl R DR At Here)
as(r & v & ra & rl & AR & CR & ER & LR).
destruct(unique_guest_caller Qz15.entry_call start v r rlp_name ra _ _ _ _ C eq_refl H DH AR CR)
as(h & u & ha & hl & AH & CH & EH & LH).
destruct(unique_guest_caller Qz15.entry_call start u h hash_name ha _ _ _ _ C eq_refl T DT AH CH)
as(p & z & xs & ls & AP & CP & EP & LP).
exists(set_locals ls(dec_clock z)),h,u,ha,hl,r,v,ra,rl.
split;[|auto 8].
refine(reached_child _ _ _ _ _ _ AP _).
destruct p;cbn[calls_here]in CP;try contradiction;destruct CP as[-> ->];
first[eapply called_run;exact EP|eapply bound_run;exact EP].
Qed.
End Qz1046.

Module Qz1047.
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
Import Qzc36 Qzb8d Qzf Qzd Qzb Qz336 Qz2c0 Qz822 Qz2e9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma passed_zero_test {F}(s:state 64 F) e:
eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
exists w,eval s e=Some(ValWord w) /\w<>n2w 0.
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;intros Test.
exists w;split;[reflexivity|intros ->;discriminate Test].
Qed.
Lemma passed_nonzero_test {F}(s:state 64 F) e:
eval s(Cmp NotEqual e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
eval s e=Some(ValWord(n2w 0)).
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;cbn[ValWord word_cmp].
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;now subst|discriminate].
Qed.
Theorem selected_child_fields {F}(s t:state 64 F) child ret:
has_word s(strlit "child")child ->ret<>ValWord(n2w 0) ->
evaluate(function_body guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->
child<>n2w 0 /\memaddrs s child /\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w /\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros Child Non Run.
destruct(passing_zero_return_guard _ _ _ _ _ Non Run)as(G1 & Rest).
destruct(passing_zero_return_guard _ _ _ _ _ Non Rest)as(G2 & Last).
destruct(passing_zero_return_guard _ _ _ _ _ Non Last)as(G3 & _).
destruct(passed_zero_test _ _ G1)as(c & Read & C);change(has_word s(strlit "child")c)in Read.
unfold has_word in Read;rewrite Child in Read;injection Read as <-.
destruct(passed_zero_test _ _ G2)as(tag & Read & NZ).
destruct(loaded_value_address _ _ _ Read)as(a & Addr & Dom & Value).
change(eval s(increment(strlit "child")(n2w 0))=Some(ValWord a))in Addr.
rewrite(increment_eval s _ _ (n2w 0) Child),(proj1 WORD_ADD_0)in Addr;injection Addr as <-.
destruct(loaded_value_address _ _ _ (passed_nonzero_test _ _ G3))as(b & B & Bd & Cell).
change(eval s(increment(strlit "child")(n2w 8))=Some(ValWord b))in B.
rewrite(increment_eval s _ _ (n2w 8) Child)in B;injection B as <-.
split;[exact C|split;[exact Dom|split;[rewrite Value;congruence|auto]]].
Qed.

Theorem found_child_fields {F}(s t:state 64 F) child found:
code s=guest_table ->has_word s(strlit "child")child ->evaluate(scan_needs_call,s)=(None,t) ->
has_word t(strlit "found")found ->found<>n2w 0 ->
child<>n2w 0 /\memaddrs s child /\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w /\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C Ch Run Fd Non.
destruct(returning_local_call s t (Some(strlit "found")) _ _ Run)
as(pc & ls & sh & ret & u & (vs & A & L & _) & Body & _ & Loc).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
rewrite C in L;assert(D:FLOOKUP guest_table(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(function_body guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L)as(m & [= <-] & Arg & ->).
unfold has_word in Fd;rewrite Loc in Fd;cbn[restored_bindings]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as ->.
apply(selected_child_fields (set_locals ls(dec_clock s)) u child (ValWord found));[exact Arg|intro Eq;apply Non;now injection Eq|exact Body].
Qed.
End Qz1047.

Module Qz1048.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1038 Qzd Qzf Qz1d0 Qz30f Qz1029 Qz15 Qz1033 Qz102a Qz423 Qzcc Qza0 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma reach_after_early_return {F} g early tail (s u:state 64 F) q f args:
lreach(Seq(If g early panLang.Skip)tail)s q u ->calls_here q f args ->
ends_in_return early=true ->allcalls f (If g early panLang.Skip)=[] ->
eval s g=Some(ValWord(n2w 0)) /\lreach tail s q u.
Proof.
intros At Here Stops Empty;destruct(lreach_seq _ _ _ _ _ At)as[(-> & _)|[Inside|(v & Guard & Rest)]].
- contradiction.
- pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Guard.
+ apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in Guard;injection Guard as <-;auto.
+ exfalso;exact(return_never_normal early Stops s v Guard).
Qed.

Local Lemma binding_call_state {F} k sh name xs tail (s u:state 64 F) q args:
lreach(DecCall k sh name xs tail)s q u ->calls_here q name args ->allcalls name tail=[] ->u=s /\args=xs.
Proof.
intros At Here Empty;destruct(lreach_deccall _ _ _ _ _ _ _ _ At)as[(-> & ->)|(b & ls & rt & val & z & _ & _ & _ & Inside)].
- destruct Here as[_ ->];auto.
- pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
Qed.

Theorem root_hash_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_mpt_root)en q caller ->calls_here q(strlit "node_hash")args ->
exists v,eval en(panLang.Load One(increment(strlit "m")(n2w 0)))=Some v /\
caller=set_var(strlit "root")v en /\args=[Var Local(strlit "root")] /\v<>ValWord(n2w 0).
Proof.
intros At Here;cbn[function_body guestFn_mpt_root body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToHash).
destruct(binding_call_state _ _ _ _ _ _ _ _ _ ToHash Here eq_refl)as(S & A).
exists v;split;[exact R|split;[exact S|split;[exact A|]]].
intro Eq;subst v;cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;discriminate G.
Qed.

Import Qz1047.
Theorem hash_rlp_checked_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_node_hash)en q caller ->calls_here q(strlit "node_rlp")args ->
eval en(panLang.Load One(increment(strlit "node")(n2w 24)))=Some(ValWord(n2w 0)) /\
caller=set_var(strlit "cached")(ValWord(n2w 0))en /\args=[Var Local(strlit "node")].
Proof.
intros At Here;cbn[function_body guestFn_node_hash body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToRlp).
pose proof(passed_nonzero_test _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(binding_call_state _ _ _ _ _ _ _ _ _ ToRlp Here eq_refl)as(S & A).
auto.
Qed.




Import Qzd2.
Local Lemma mpt_guard_false {F} g args(s t:state 64 F):
code s=guest_table ->evaluate(If g(Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;now subst.
- exfalso;exact(mpt_fail_cannot_finish s t args None C E Logic.I).
Qed.

Theorem rlp_fill_checked_prefix {F}(en caller:state 64 F) q args:
code en=guest_table ->lreach(function_body guestFn_node_rlp)en q caller ->calls_here q(strlit "_node_rlp_fill")args ->
eval en(panLang.Load One(increment(strlit "node")(n2w 8)))=Some(ValWord(n2w 0)) /\
(exists tag,eval(set_var(strlit "cached")(ValWord(n2w 0))en)(panLang.Load One(increment(strlit "node")(n2w 0)))=Some(ValWord tag) /\ tag<>n2w 0) /\
caller=set_var(strlit "cached")(ValWord(n2w 0)) en /\args=[Var Local(strlit "node")].
Proof.
intros C At Here;cbn[function_body guestFn_node_rlp body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToCheck).
pose proof(passed_nonzero_test _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(lreach_seq _ _ _ _ _ ToCheck)as[(-> & _)|[Inside|(w & Guard & Rest)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;exact(False_rect _ I). }
pose proof(passed_zero_test _ _ (mpt_guard_false _ _ (set_var(strlit "cached")(ValWord(n2w 0))en) w C Guard))as Tag.
pose proof(mpt_fail_guard _ _ (set_var(strlit "cached")(ValWord(n2w 0)) en) _ C Guard)as ->.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Inside|(w & _ & End)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Inside)as[(-> & ->)|(b & u & Edge & _)];[|inversion Edge].
destruct Here as[_ ->];auto.
- pose proof(allcalls_reach _ _ _ _ _ _ End Here)as I;exact(False_rect _ I).
Qed.
End Qz1048.

Module Qz1049.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1046 Qz1048 Qz1d0 Qz30f Qz310 Qz248 Qz15 Qzd Qzf Qz1dd Qz1029 Qzb Qz102a Qz2c0 Qzfc9 Qz336 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition fill_marker(p:prog 64):bool:=
match p with DecCall _ One f [] (DecCall _ One g _ _) =>
bool_decide(f=strlit "scratch_mark") && bool_decide(g=strlit "scratch_alloc")
| _=>false end.
Local Definition fill_name(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:
forallb(declaration_origin fill_marker fill_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent fill_marker(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent fill_marker(fun _=>false))(fun _=>true)Qz15.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma node_entry {F}(s:state 64 F) f body ls sh key node:
code s=guest_table ->
FLOOKUP guest_table f=Some([(strlit "node",One)],(body,sh)) ->
Qz1d0.entry_call s f [Var Local key] body ls sh ->has_word s key node ->
has_word(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(entry_locals _ _ _ _ _ _ _ _ _ [ValWord node] C Decl En
ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_ & ->);reflexivity.
Qed.

Theorem reached_fill_cache_misses {F}(start en:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz15.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root /\
memaddrs en node /\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w /\memory en(node+n2w 8)%w=panSem.Word(n2w 0) /\
memaddrs en(node+n2w 24)%w /\memory en(node+n2w 24)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming fill_marker(fun _=>false)fill_name D P _ start en _ C X eq_refl At eq_refl)
as(q & caller & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold fill_name in Name;apply bool_decide_spec in Name;subst f.
destruct(fill_call_root_chain start caller q args C Path Here)
as(root & hsite & hc & hargs & hls & rsite & rc & rargs & rls & Root & HPath & HSite & HEnter & RPath & RSite & REnter & FPath).
destruct(root_hash_prefix _ _ _ _ HPath HSite)as(rv & Read & -> & -> & Nonzero).
destruct(scalar_load_word _ _ _ Read)as(node & ->).
destruct(loaded_value_address _ _ _ Read)as(addr & E & Mem & Value).
destruct(add_inputs _ _ _ _ E)as(h & z & H & Z & A);cbn[eval]in Z;injection Z as <-.
injection A as ->;rewrite(proj1 WORD_ADD_0)in Mem,Value.
pose proof(path_code _ _ C _ _ Root)as Code.
assert(Key:has_word(set_var(strlit "root")(ValWord node)root)(strlit "root")node) by reflexivity.
lazymatch type of HEnter with Qz1d0.entry_call ?st _ _ _ _ _=>pose proof(node_entry st _ _ _ _ _ _ Code (proj1(proj2 wrapper_decls)) HEnter Key)as HashNode end.
destruct(hash_rlp_checked_prefix _ _ _ _ RPath RSite)as(Digest & -> & ->).
destruct(loaded_value_address _ _ _ Digest)as(address & A24 & D24 & V24).
lazymatch type of HashNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 24))=Some(ValWord address))in A24;
rewrite(increment_eval st _ _ (n2w 24) HashNode)in A24 end.
injection A24 as <-.
lazymatch type of FPath with lreach _ ?en0 _ _=>assert(RlpNode:has_word en0(strlit "node")node) end.
{ eapply node_entry;[exact Code|exact(proj1 wrapper_decls)|exact REnter|].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact HashNode. }
lazymatch type of FPath with lreach _ ?st _ _=>destruct(rlp_fill_checked_prefix st _ _ _ Code FPath Here)as(Miss & (tag & Tag & NZ) & -> & ->) end.
destruct(loaded_value_address _ _ _ Miss)as(a & Ea & Da & Va).
destruct(loaded_value_address _ _ _ Tag)as(b & Eb & Db & Vb).
lazymatch type of RlpNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 8))=Some(ValWord a))in Ea;
rewrite(increment_eval st _ _ (n2w 8) RlpNode)in Ea;
assert(TNode:has_word(set_var(strlit "cached")(ValWord(n2w 0))st)(strlit "node")node)
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode)
end.
lazymatch type of TNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 0))=Some(ValWord b))in Eb;
rewrite(increment_eval st _ _ (n2w 0) TNode),(proj1 WORD_ADD_0)in Eb end.
injection Ea as <-;injection Eb as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(function_body guestFn__node_rlp_fill,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);unfold lookup_code in Look.
lazymatch type of Look with context[code ?st]=>change(code st)with(code root)in Look end.
rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as _ Eq|discriminate].
subst sh.
exists root,h,node;refine(conj Root(conj H(conj Mem(conj Value(conj _ (conj _ (conj eq_refl (conj Db(conj _ (conj Da (conj Va (conj D24 V24)))))))))))).
- intros ->;apply Nonzero;reflexivity.
- eapply node_entry;[exact Code|exact Fn|exact Enter|].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode.
- intros Z;apply NZ.
assert(Eq:panSem.Word tag=panSem.Word(n2w 0))by exact(eq_trans(eq_sym Vb)Z).
now injection Eq.
Qed.

Theorem reached_fill_eligible_origin {F}(start en:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz15.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root /\
memaddrs en node /\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w /\memory en(node+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct(reached_fill_cache_misses start en C At)
as(root & h & n & R & H & D & Read & NZ & N & Frame & T & Non & DC & Miss & _).
exists root,h,n;exact(conj R(conj H(conj D(conj Read(conj NZ(conj N(conj Frame(conj T(conj Non(conj DC Miss)))))))))).
Qed.

Theorem reached_fill_root_origin {F}(start en:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz15.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root.
Proof.
intros C At;destruct(reached_fill_eligible_origin start en C At)as(root & h & node & Visit & Handle & D & Read & NZ & Nd & Frame & _).
exists root,h,node;exact(conj Visit(conj Handle(conj D(conj Read(conj NZ(conj Nd Frame)))))).
Qed.

Import Qzb9c Qzb9a.
Corollary fill_origin_layout {F}(start en:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz15.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\node<>n2w 0 /\
has_word en(strlit "node")node /\state_frame en=state_frame root /\
(typed_root_handle root h ->typed_encoding_root en h node).
Proof.
intros C At;destruct(reached_fill_root_origin start en C At)
as(root & h & node & Visit & Handle & Domain & Cell & Live & Local & Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp & rootnode & nodes & kinds & Pool & Data & Read & Child).
rewrite Cell in Read;injection Read as <-;destruct Child as[Z|In];[contradiction|].
change(typed_encoding_root (state_frame en) h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.

Example reflected_root_owners:
guest_callers(strlit "mpt_root")=[strlit "build_mpt_indexed";strlit "compute_state_root"].
Proof. vm_compute;reflexivity. Qed.

Theorem reached_fill_rlp_frame {F}(start en:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists rlp,reached Qz15.entry_call start(function_body guestFn_node_rlp)rlp /\state_frame en=state_frame rlp.
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming fill_marker(fun _=>false)fill_name D P _ start en _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(unique_guest_caller Qz15.entry_call start u q (strlit "_node_rlp_fill") args _ _ _ _ C eq_refl
(proj1 reflected_fill_callers)(proj1 wrapper_decls) Path Here)as(p & s & xs & bindings & Earlier & Call & Act & Local).
set(rlp:=set_locals bindings(dec_clock s))in *.
assert(Visit:reached Qz15.entry_call start(function_body guestFn_node_rlp)rlp).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
destruct(rlp_fill_checked_prefix rlp _ _ _ (path_code _ _ C _ _ Visit) Local Here)as(_ & _ & -> & _).
exists rlp;exact(conj Visit eq_refl).
Qed.
End Qz1049.

Module Qz104a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1046 Qz1049 Qz310 Qz1dd Qz30f Qz15 Qz1029 Qz1d0 Qz248 Qzf Qzd Qz1038.
Open Scope N_scope.
Local Definition root_shape(p:prog 64):bool:=
match p with Dec k One _ (Seq (If _ _ panLang.Skip) (DecCall _ One f _ _))=>
bool_decide(k=strlit "root") && bool_decide(f=strlit "node_hash")
|_=>false end.
Local Definition root_name(f:funname):bool:=bool_decide(f=strlit "mpt_root").
Local Example origin_checks:
forallb(declaration_origin root_shape root_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent root_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent root_shape(fun _=>false))(fun _=>true)Qz15.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition arg k:=Var Local(strlit k):exp 64.
Local Example root_args:
allcalls(strlit "mpt_root")(function_body guestFn_build_mpt_indexed)=[[arg "m";arg "out"]] /\
allcalls(strlit "mpt_root")(function_body guestFn_compute_state_root)=[[arg "mpt";arg "root"];[arg "state_mpt";arg "out"]].
Proof. vm_compute;auto. Qed.
Local Example declarations:
FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)) /\
FLOOKUP guest_table(strlit "compute_state_root")=Some([(strlit "out",One)],(function_body guestFn_compute_state_root,One)).
Proof. vm_compute;auto. Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_root_owner {F}(start root:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn_mpt_root)root ->
exists body en site caller args ls,
reached Qz15.entry_call start body en /\lreach body en site caller /\calls_here site(strlit "mpt_root")args /\
Qz1d0.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls One /\root=set_locals ls(dec_clock caller) /\
((body=function_body guestFn_build_mpt_indexed /\args=[arg "m";arg "out"]) \/
(body=function_body guestFn_compute_state_root /\(args=[arg "mpt";arg "root"] \/args=[arg "state_mpt";arg "out"]))).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming root_shape(fun _=>false)root_name D P _ start root _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path),(proj2(proj2 wrapper_decls))in L.
destruct(_ && _)%bool in L;[injection L as _ <-|discriminate].
destruct(activation_split _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz15.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "mpt_root") args DF A)as M.
change(In name(guest_callers(strlit "mpt_root")))in M;rewrite reflected_root_owners in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B & S);destruct root_args as(BA & SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_build_mpt_indexed)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(function_body guestFn_build_mpt_indexed)))in A;rewrite BA in A;destruct A as[<-|[]];auto.
- rewrite S in Decl;assert(T:pc=function_body guestFn_compute_state_root)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(function_body guestFn_compute_state_root)))in A;rewrite SA in A;destruct A as[<-|[<-|[]]];auto.
Qed.
End Qz104a.

Module Qz104b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1046 Qz1dd Qz30f Qz1029 Qz1d0 Qzf Qzd Qz1038 Qz1033 Qz102a Qz8dd Qz8db Qz8da.
Local Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Lemma inside_binding {F} k sh name xs tail(s u:state 64 F) q args:
lreach(DecCall k sh name xs tail)s q u ->calls_here q(strlit "mpt_root")args ->name<>strlit "mpt_root" ->
exists v,lchild(DecCall k sh name xs tail)s tail v /\lreach tail v q u.
Proof.
intros R Here Diff;destruct(lreach_first _ _ _ _ R)as[(-> & _)|(t & v & E & Rest)].
- destruct Here as[X _];congruence.
- inversion E;subst;eexists;split;[exact E|exact Rest].
Qed.
Theorem indexed_root_call_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_build_mpt_indexed)en q caller ->calls_here q(strlit "mpt_root")args ->
exists marked init,
lchild(function_body guestFn_build_mpt_indexed)en index_new_call marked /\
lchild index_new_call marked initialized_index init /\
let head:=set_var(strlit "i")(ValWord(n2w 0))init in
reached(function_body guestFn_build_mpt_indexed)en index_loop head /\
evaluate(index_loop,head)=(None,caller) /\
reached(function_body guestFn_build_mpt_indexed)en index_root_tail caller.
Proof.
intros R Here;destruct(inside_binding _ _ _ _ _ _ _ _ _ R Here ltac:(discriminate))as(m & Mark & R1).
destruct(inside_binding _ _ _ _ _ _ _ _ _ R1 Here ltac:(discriminate))as(init & New & R2).
destruct(lreach_dec _ _ _ _ _ _ _ R2)as[(-> & _)|(v & Read & R3)];[contradiction|].
injection Read as <-.
destruct(lreach_seq _ _ _ _ _ R3)as[(-> & _)|[InLoop|(post & Run & R4)]];[contradiction| |].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ InLoop Here)). }
destruct(lreach_seq _ _ _ _ _ R4)as[(-> & _)|[InCall|(end_ & _ & Suffix)]];[contradiction| |].
2:{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Suffix Here)). }
destruct(lreach_first _ _ _ _ InCall)as[(_ & ->)|(p & s & E & _)];[|inversion E].
exists m,init;split;[exact Mark|split;[exact New|]].
set(head:=set_var(strlit "i")(ValWord(n2w 0))init).
assert(I:reached(function_body guestFn_build_mpt_indexed)en initialized_index init)
by exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)).
assert(P:reached(function_body guestFn_build_mpt_indexed)en(Seq index_loop index_root_tail)head).
{ eapply reached_child;[exact I|apply dec_run;reflexivity]. }
split;[exact(reached_child _ _ _ _ _ _ P (seq_left_run _ _ _))|].
split;[exact Run|exact(reached_child _ _ _ _ _ _ P (seq_right_run _ _ _ _ Run))].
Qed.
End Qz104b.

Module Qz104c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz104b Qzb2a Qzbe4 Qzba5 Qzb67 Qz1a0 Qzb9d Qzb9c Qza61 Qz923 Qza02 Qz8db Qz8da Qz1ee Qz8b1 Qz3d4 Qz1e2 Qz15 Qz1d0 Qz102a Qz1dd Qz1e3 Qz30f Qz1029 Qzb Qzd Qzf Qz26 Qz87e Qz45f Qz7ca Qz45e Qz1e Qz8e Qz8dd Qz269 Qz9b Qz8d6 Qzbe3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,Qz1d0.entry_call s name xs b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Theorem indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
indexed_descriptor_call entry mark arr n ->(0<n ->descriptor_order start hdr arr) ->
w2n hdr<=w2n mark ->w2n mark<=w2n heap_limit ->sponge_block_table entry hdr ->lower<=clock caller ->
has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(indexed_root_call_prefix entry caller site args Lex Here)as(en & init & Mark & New & Head & Loop & Tail).
assert(Init:reached Qz15.entry_call start initialized_index init).
{ exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock entry)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with Qz1d0.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(entry_locals st name xs body ls rt _ _ _ [ValWord(n2w 0);ValWord(n2w 0)] C Fn Enter eq_refl)as(-> & ->) end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in * end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
destruct(reached_indexed_empty_layout start u M (declaration_base _ _ _ D) Init)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Tu:sponge_block_table u hdr).
{ apply(sponge_block_table_frame entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:table_and_tree head hdr mark).
{ split;[exact(empty_index_path_graph u mark Owned)|split;[exact Tu|unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(reached_trans _ _ _ _ _ _ At Head)as Actual.
destruct(initialized_index_loop_closed input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph & _ & Handle).
split;[exact Handle|apply(join_indexed_root_fields caller mark Graph)].
apply(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order
mark head caller Hp Low Owned Inv Head);try assumption.
- intros key [<-|[<-|[]]];unfold head,u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End Qz104c.

Module Qz104d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1049 Qz104a Qz104c Qzb9c Qzb9a Qzba5 Qzb67 Qz1a0 Qz9b Qza02 Qz15 Qz1029 Qz1d0 Qz30f Qz1dd Qzd Qzf Qzb Qz45f Qz26 Qz7ca Qza0 Qz1046 Qz102a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F) key dst ls h:
code s=guest_table ->
Qz1d0.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](function_body guestFn_mpt_root)ls One ->
has_word(set_locals ls(dec_clock s))(strlit "m")h ->has_word s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(entry_locals s _ _ _ _ _ _ _ _ [v;out] C (proj2(proj2 wrapper_decls)) Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold has_word in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Definition builder_encoding_inputs {F}(start entry:state 64 F):=exists hdr mark arr n,
indexed_descriptor_call entry mark arr n /\(0<n ->descriptor_order start hdr arr) /\
w2n hdr<=w2n mark /\ w2n mark<=w2n heap_limit /\ sponge_block_table entry hdr.
End Qz104d.

Module Qz104e.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1049 Qza4a Qz432 Qz7cd Qz7ca Qz45e Qz428 Qz1e Qz15 Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qz2ef Qza0 Qzaf.
Open Scope N_scope.
Theorem reached_fill_setup {F}(start e:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)e ->
mapped e /\guest_arenas e /\allocated_through(w2n sponge_frontier)(globals e) /\
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Prior Saved At;destruct(reached_fill_rlp_frame start e (proj1 M) At)as(rlp & Visit & Eq).
destruct(encoding_runtime_layout start rlp (function_body guestFn_node_rlp) M B eq_refl Visit)as(Alloc & Layout).
split;[exact(path_mapped _ _ _ _ M At)|split].
- exact(consumer_arenas start e (function_body guestFn__node_rlp_fill) 0 M B Prior Saved eq_refl At (N.le_0_l _)).
- change(allocated_through(w2n sponge_frontier)(globals(state_frame e)) /\
keccak_scratch_layout(state_frame e)sponge_state_address sponge_pad_address sponge_frontier).
rewrite Eq;exact(conj Alloc Layout).
Qed.
End Qz104e.

Module Qz104f.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb74 Qzb6d Qz452 Qz72a Qz41b Qz936 Qz8e9 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import alignment.
Import Parameters.
Import Qz3c6 Qz8e9 Qzb76 Qzc54 Qzc53 Qzb6a.
(* Per-pop evidence for a witness frame: the finished frame's node is never hash-only (its saved frame data excludes
   hashed_block), so the witness forest gives begin_input at that node from local edge facts only, and the saved frame
   data then yields finish_data, exactly as for indexed frames. No global proper_index_edges is needed. *)
Lemma frame_node_tag {F}(s:state 64 F) fr node hp live kinds:holds(trie_graph_assertion kinds live)(memory s) ->live node ->
indexed_frame_data s fr node hp live kinds ->memory s node<>panSem.Word(n2w 0).
Proof.
intros Graph In Saved Z;pose proof(proj1(Graph node In))as T;rewrite Z in T;unfold indexed_frame_data in Saved.
destruct(kinds node);[contradiction| | |];apply(f_equal w2n)in T;vm_compute in T;discriminate T.
Qed.
End Qz104f.

Module Qz1050.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qzf Qzd Qzb Qz336 Qz2c0 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz8e9 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Scan selection with tags: a child selected by the scan (found<>0) is live and has a nonzero tag, because
   _node_needs_rlp returned nonzero for it (SelectedTrieChild.found_child_fields). So a pushed child is never hash-only. *)
Definition tag_selection {F}(t:state 64 F)(live:word 64->Prop)(m:word 64->word_lab 64):=forall found,has_word t(strlit "found")found ->found<>n2w 0 ->
exists c,has_word t(strlit "child")c /\live c /\m c<>panSem.Word(n2w 0).
Lemma tag_child_step {F}(s t:state 64 F) n i:code s=guest_table ->has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->
evaluate(child_step,s)=(None,t) ->
forall found,has_word t(strlit "found")found ->found<>n2w 0 ->memory s(slot_at(memory s)n i)<>panSem.Word(n2w 0).
Proof.
intros C Nd Idx Run f Fd Non.
destruct(seq_done _ _ _ _ Run)as(x & Select & Rest);destruct(seq_done _ _ _ _ Rest)as(y & Inc & Call).
destruct(assignment_state _ _ _ _ Select)as(v & Read & ->);pose proof(scan_selected_slot s n i v Nd Idx Read)as ->.
destruct(assignment_state _ _ _ _ Inc)as(w & ReadI & ->).
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:has_word en(strlit "child")(slot_at(memory s)n i))by(unfold en,has_word;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(found_child_fields en t _ f C Ch Call Fd Non)as(_ & _ & Tag & _);exact Tag.
Qed.
Theorem tag_scan_loop {F}(s t:state 64 F)live kinds n i m:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->i<=16 ->memory s=m ->tag_selection s live m ->
evaluate(While child_guard child_step,s)=(None,t) ->
(exists j,i<=j<=16 /\has_word t(strlit "i")(n2w j)) /\tag_selection t live m /\memory t=m.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Mm Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s child_guard)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as <-;split;[exists i;split;[lia|exact Idx]|exact(conj Sel Mm)]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(active_child_limit s w G Nz)as(j & J & Small);unfold has_word in J,Idx;rewrite Idx in J;injection J as <-.
assert(Lt:i<16).
{ change(signed_index(n2w i)<signed_index(n2w 16))in Small;unfold signed_index in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(ordinary_or_raise_sound child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction || discriminate E. }
destruct(branch_scan_live_child (dec_clock s) mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next & Ch & When).
pose proof(tag_child_step(dec_clock s)mid n i C Nd Idx Step)as TagW.
pose proof(scan_readonly child_step (dec_clock s) mid None eq_refl C Step)as Mem.
assert(Gm:holds(trie_graph_assertion kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:has_word mid(strlit "nd")n)by(unfold has_word;rewrite(framed_sound (strlit "nd") child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Mmid:memory mid=m)by(rewrite Mem;exact Mm).
assert(Sm:tag_selection mid live m).
{ intros f Fd Non;eexists;split;[exact Ch|split;[exact(When f Fd Non)|rewrite<-Mm;exact(TagW f Fd Non)]]. }
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH (clock mid) ltac:(lia) mid t (i+1) eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Gm In K Nm Next ltac:(lia) Mmid Sm E)
as((j & Bounds & Final) & Good & Mt);split;[exists j;split;[lia|exact Final]|exact(conj Good Mt)].
Qed.
Theorem tag_branch_scan {F}(s t:state 64 F)n fr i live kinds:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "top")fr ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(forall c,live c ->c<>(fr+n2w 16)%w) ->evaluate(branch_scan,s)=(None,t) ->
(exists j,i<=j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Body & ->);pose proof(actual_frame_value s _ fr 16 _ v Top Cur Read)as ->.
destruct(seq_done _ _ _ _ Body)as(mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ne:has_word en(strlit "nd")n)by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:has_word en(strlit "i")(n2w i))by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:tag_selection en live(memory s)).
{ intros f Fd Non;unfold en,has_word in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(tag_scan_loop en mid live kinds n i(memory s) C Graph In K Ne Ie B eq_refl Init Loop)as((j & Bounds & Idx) & Sel & Mm).
assert(Tm:has_word mid(strlit "top")fr).
{ unfold has_word;rewrite(framed_sound (strlit "top")(While child_guard child_step) eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(Qz3ed.header_store mid u _ fr 16 (Var Local(strlit "i"))(n2w j) Tm Idx Store)as(L & _ & W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:has_word mid(strlit "found")f).
{ unfold has_word in Fd;rewrite leave_other_local in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c & Ch & Good & Tag);exists c;split;[apply leave_word;[discriminate|unfold has_word;rewrite L;exact Ch]|split;[exact Good|]].
change(memory u c<>Word(n2w 0));rewrite W;destruct(decide _)as[E|_];[exfalso;exact(Away c Good E)|rewrite Mm;exact Tag].
Qed.
Theorem tag_extension_scan {F}(s t:state 64 F)n fr i live kinds:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=extension_block ->
has_word s(strlit "nd")n ->has_word s(strlit "top")fr ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->
evaluate(extension_scan,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(if_or_skip _ _ _ _ Run)as[(w & Guard & NZ & Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold has_word in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(seq_done _ _ _ _ Take)as(x & Store & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Assign & Call).
destruct(Qz3ed.header_store s x (strlit "top")fr 16 (panLang.Const(n2w 1))(n2w 1) Top eq_refl Store)as(Lx & _ & Mx).
assert(Nx:has_word x(strlit "nd")n)by(unfold has_word;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(assignment_state _ _ _ _ Assign)as(v & Read & ->);pose proof(actual_frame_value x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold stored_edges in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:has_word en(strlit "child")c)by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) C)).
destruct(scan_needs_child en t live c Ce Ch Edge Call)as(CT & Live).
pose proof(scan_readonly scan_needs_call en t None eq_refl Ce Call)as Mt.
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;split;[exact CT|split;[exact(Live f Fd Non)|]]].
- rewrite Mt;change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
- rewrite Mt;destruct(found_child_fields en t c f Ce Ch Call Fd Non)as(_ & _ & Tag & _);exact Tag.
Qed.
Theorem witness_scan_selection {F}(s t:state 64 F)hp live kinds n fr sp rest i:
mapped s ->heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
packed_walk s sp(fr::rest) ->w2n hp<=w2n heap_limit ->live n ->
has_word s(strlit "nd")n ->has_word s(strlit "k")(trie_block_tag(kinds n)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(scan_choices,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_ & Low & Top & Base & _ & _ & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as End;pose proof(w2n_lt hp).
assert(Fr16:w2n(fr+n2w 16)%w=w2n fr+16)by(apply frame_slot_offset;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,w2n a+8<=w2n hp ->a<>(fr+n2w 16)%w).
{ intros a Fit Eq;apply(f_equal w2n)in Eq;rewrite Fr16 in Eq;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
assert(Idle:t=s ->(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t)).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold has_word in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[trie_block_tag]in Tag.
all:change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(extension_scan,s)=(None,t))in Run.
apply(tag_extension_scan s t n fr i live kinds (proj1 M) Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[trie_block_bytes]in Fit.
apply Away;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616 in *;lia);lia. }
all:change(evaluate(branch_select,s)=(None,t))in Run;cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;apply Idle;reflexivity.
destruct(tag_branch_scan s t n fr i live kinds (proj1 M) Graph In K Nd Top Zero Cur B
ltac:(intros c Lc;apply Away;pose proof(proj1 Blocks c Lc);pose proof(trie_minimum_block(kinds c));lia) Run)as((j & Bounds & Cell) & Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End Qz1050.

Module Qz1051.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qz2c6.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz11.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz1d4 Qz3bb Qz258 ProtectedGlobal.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz1e Qz896 Qz898 Qz734 Qzc4.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz89c Qz30f.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz424 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz8ba Qz880 Qz351 Qz856 Qz102.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qzb48 Qz8e9 Qz3c6 Qz336 Qz2c0 Qz342 Qzc15 Qzd Qzf Qzb.
Import Qzb6e Qz1a0 Qz72e Qz8ea Qzb7c Qzb73 Qzc16 Qz1050.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Witness-tolerant loop invariant for the trie encoder walk. Hash-only (hashed_block) nodes may be live and may be
   children of live nodes; their edge clause is True. Every node actually begun (the root and each pushed child) has
   a nonzero tag, so the begin step never needs the hashed case. *)
Definition witness_edges {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with
|hashed_block=>True|extension_block=>theWord(memory s(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->slot_at(memory s)n i<>n|leaf_block=>True end.
Definition witness_pool {F}(s:state 64 F)(ws hp:word 64) lo hi live kinds:=
heap_ptr_at s hp /\w2n sponge_frontier<=lo /\lo<=hi /\hi<=w2n ws /\aligned 3 ws /\w2n ws+40<=w2n hp /\
witness_forest s hp lo hi kinds live /\witness_range_separated 0(w2n ws+40)kinds live /\
holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.




(* Memory below the old heap pointer is untouched and the heap pointer only grows. *)
Theorem witness_pool_frame {F}(s t:state 64 F) ws hp next lo hi live kinds:
witness_pool s ws hp lo hi live kinds ->w2n hp<=w2n next ->heap_ptr_at t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->witness_pool t ws next lo hi live kinds.
Proof.
intros(H & L1 & L2 & L3 & Al & Room & (Blocks & Graph & Slices) & Sep & Cache & Edges) Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Old;lia. }
split;[exact Next|split;[exact L1|split;[exact L2|split;[exact L3|split;[exact Al|split;[lia|]]]]]].
split;[split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split]|split;[exact Sep|split]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) G Graph).
- apply(holds_local (witness_value_slices lo hi kinds live)(memory s)(memory t));[|exact Slices];intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
- apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+ intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
(* begin_input at a node with a nonzero tag, from the witness forest and that node's own edge clause. *)


(* Publication (the finish call) keeps the witness pool: graph and edge clauses, value-range slices and cached lengths. *)


(* The finish call leaves scratch words (at or above heap_limit) alone; witness counterparts of pool_finish_permission,
   indexed_finish_scratch, finish_suspended_compact and finish_waiting_frames, needing only heap pointer, blocks and graph. *)
Lemma witness_finish_permission {F}(s:state 64 F) hp live kinds node a value:
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->live node ->
w2n hp<=w2n heap_limit ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
w2n heap_limit<=w2n a ->caller_finish_permission s node(word_points_to a value).
Proof.
intros Heap Blocks Graph In Fit (St & Pad & Al & Ap & Rs & Rp) Region.
assert(Above:w2n sponge_frontier<=w2n a)by(change(2701132496<=w2n a);change(2952790016<=w2n a)in Region;lia).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds & _);specialize(Bounds n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
subst a;rewrite frame_slot_offset in Region by(pose proof(w2n_lt hp);lia);lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;unfold heap_ptr_at in Heap;rewrite Heap in P;injection P as <-;intros x Eq;change(x=a)in Eq;subst x;right;exact Region.
- intros _ st pad S P;rewrite St in S;injection S as <-;rewrite Pad in P;injection P as <-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold overlaps_bytes in Over;lia.
- intros child C (Nz & _);intro Eq;apply(Away child (pool_digest_child s live kinds node child Graph In Nz C) 24 ltac:(lia));symmetry;exact Eq.
Qed.
Theorem witness_finish_scratch {F}(s t:state 64 F)hp live kinds node q:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")node ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->live node ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
evaluate(fill_finish_call,s)=(None,t) ->forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Heap Blocks Graph InN Fit Scratch Data E a Region.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fr:has_word en(strlit "fr")q)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word en(strlit "node")node)by reflexivity.
assert(P:caller_finish_permission en node(word_points_to a(memory s a))).
{ exact(witness_finish_permission en hp live kinds node a (memory s a) Heap Blocks Graph InN Fit Scratch Region). }
exact(node_finish_frame_rule en mid node q (word_points_to a(memory s a)) rv M Fr N Data P eq_refl Run).
Qed.
Theorem witness_finish_suspended {F}(s t:state 64 F)hp next live kinds node q fr:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")node ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live node ->w2n hp<=w2n heap_limit ->w2n hp<=w2n next ->w2n heap_limit<=w2n fr ->w2n fr+48<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
suspended_compact s fr hp live kinds ->evaluate(fill_finish_call,s)=(None,t) ->suspended_compact t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved & Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp next live kinds Susp Grow Dom Be).
intros a [Fields|[Pos ->]].
- apply(witness_finish_scratch s t hp live kinds node q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
- destruct(Safe Pos)as(Above & Disj);apply(finish_borrowed_word s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf & len & f & Buf & Len & _ & _ & Size & _).
unfold compact_length in Pos;unfold compact_bytes;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
Theorem witness_finish_waiting {F}(s t:state 64 F)(frames:list word64)hp next live kinds n q:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")n ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live n ->w2n hp<=w2n heap_limit ->w2n hp<=w2n next ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q n ->
evaluate(fill_finish_call,s)=(None,t) ->(forall fr,List.In fr frames ->waiting_indexed_frame s fr hp live kinds) ->
forall fr,List.In fr frames ->waiting_indexed_frame t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low & Room & _);apply(frame_waiting_indexed s t fr hp next live kinds Old).
- intros off O;apply(witness_finish_scratch s t hp live kinds n q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
rewrite frame_slot_offset by lia;lia.
- intros Susp;exact(witness_finish_suspended s t hp next live kinds n q fr M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run).
Qed.
(* Scan: only the frame cursor fr+16 changes. *)
Theorem witness_scan_pool {F}(s t:state 64 F) ws hp lo hi sp live kinds fr rest:
mapped s ->packed_walk s sp(fr::rest) ->witness_pool s ws hp lo hi live kinds ->
w2n hp<=w2n heap_limit ->evaluate(scan_choices,s)=(None,t) ->
packed_walk t sp(fr::rest) /\witness_pool t ws hp lo hi live kinds /\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(scan_frame_cell s t fr _ (proj1 M) Top);assumption).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer (strlit "heap_ptr") ltac:(cbn;auto)) s t None (proj1 M) Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite frame_slot_offset in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(packed_scan s t sp fr rest (proj1 M) Stack Run)(conj(witness_pool_frame s t ws hp hp lo hi live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem witness_scan_frame {F}(s t:state 64 F) ws hp lo hi sp live kinds fr rest node i:
mapped s ->packed_walk s sp(fr::rest) ->witness_pool s ws hp lo hi live kinds ->
w2n hp<=w2n heap_limit ->live node ->has_word s(strlit "nd")node ->
has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->evaluate(scan_choices,s)=(None,t) ->
indexed_frame_data t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
tag_selection t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & (Blocks & Graph & _) & _).
destruct(witness_scan_selection s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(witness_scan_pool s t ws hp lo hi sp live kinds fr rest M Stack Pool Cap Run)as(_ & _ & W).
pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold indexed_frame_data in *;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[trie_block_tag]in Tag;change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(branch_select,s)=(None,t))in Run.
cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp hp live kinds Saved (N.le_refl _) Dom Be).
intros a [Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold compact_bytes;unfold compact_length in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
(* Push: the selected child has a nonzero tag, so it begins from the witness forest; older frames stay waiting. *)


(* Pop: publication keeps the pool and every waiting ancestor. *)




(* One full iteration of rlp_walk keeps the witness pool and the frame invariant. *)
End Qz1051.

Module Qz1052.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz3f6 Qz25d Qz432 Qz1e Qz1e3 Qzb55 Qzaf Qz61d Qz15.
Import Qz452 Qz455 Qzb68.
Import Qzb7a Qzb76 Qz1a0 Qz8e9 Qz45e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz310 Qz342 Qz3f8 Qz3f5 Qzb7a Qzb71 Qzb54 Qz3f6 Qzb98 Qzb70 Qzb6f Qzb6d Qz7a6 Qz1d0 Qz15 Qz30f Qz102a Qzb9a Qzb79 Qz209 Qz1042.
Import Qz3f3 Qz1039 Qz1043 Qz1044 Qz1045.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz15.entry_call=[fill_loop_tail] /\guest_sites gTop Qz15.entry_call=[top_dec] /\
guest_sites gR3 Qz15.entry_call=[rb3] /\guest_sites gR2 Qz15.entry_call=[rb2] /\guest_sites gR1 Qz15.entry_call=[rb1] /\
guest_sites gR0 Qz15.entry_call=[root_body] /\guest_sites gFr Qz15.entry_call=[fr_dec] /\guest_sites gMk Qz15.entry_call=[FB] /\
guest_sites sBad Qz15.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz15.entry_call=[scan_seq] /\guest_sites mF Qz15.entry_call=[found_dec] /\
guest_sites mCh Qz15.entry_call=[child_dec] /\guest_sites mK Qz15.entry_call=[k_dec] /\
guest_sites mR Qz15.entry_call=[rlp_walk] /\guest_sites mL Qz15.entry_call=[walk_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F) vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).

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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qzb48 Qz8e9 Qz3c6 Qz336 Qz2c0 Qz342 Qzc15.
Import Qzb6e Qz1a0 Qz72e Qz8ea Qzb7c Qzb73 Qzc16 Qz1050.
Import Qz9b Qzb0 Qzf Qzb.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Qz128 Qz137 Qz3de.
Import Qz8e.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzc.

Import Qz3e2.
Import Qz3f2.
Import Qz778 Qz1dd Qz77b Qz77a Qz1d1.
Import Qz77c.

Import Qz2e3 Qz24e Qz3cd Qz2ef.
Import Qz779.


Import Qz309.
Import Qzb97 Qzb96 Qzb81 Qzb95 Qzb90 Qzb85 Qzf5 Qzb2 Qz419 Qz953.
Import Qz16 Qz103d Qz2f3.
Import Qz248.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef ProtectedGlobal Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.

Import Qz754 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz25d Qz432 Qz1e Qzb55 Qz61d.
Import Qz455.

Import Qzb69 Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz452 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz310 Qz342 Qz3f8 Qz3f5 Qzb7a Qzb71 Qzb54 Qz3f6 Qzb98 Qzb70 Qzb6f Qzb6d Qz7a6 Qz15 Qz30f Qz102a Qzb9a Qzb79 Qz209 Qz1042.
Import Qz3f3 Qz1039.
Import Qz1d0.
Import Qz1e3 Qz1043 Qz1044 Qz1045 Qz1050 Qz1051.
Local Opaque evaluate guest_table.
Import Qza0.


(* First loop head of a fill: the recovered entry x gives loop_inv when typed and wloop_inv when it is a witness root. *)


(* Attribution over reached loop heads, carrying both owner classes. *)




(* Owner classes per reached fill: typed root, local measured finish sites, or witness root. *)


(* Eligible witness roots. With the shared fill setup (reached_fill_setup) and the root's nonzero tag
   (reached_fill_eligible_origin), a fill is a witness root once the installed forest holds at its entry. *)




(* The pool depends only on memory and globals, so it transports from the mpt_root caller frame (state_frame) to the fill. *)
End Qz1052.

Module Qz1053.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qz2c6.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz11.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz1d4 Qz3bb Qz258 ProtectedGlobal.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz1e Qz896 Qz898 Qz734 Qzc4.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz89c Qz30f.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz424 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz8ba Qz880 Qz351 Qz856 Qz102.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qzb48 Qz8e9 Qz3c6 Qz336 Qz2c0 Qz342 Qzc15 Qzd Qzf Qzb.
Import Qzb6e Qz1a0 Qz72e Qz8ea Qzb7c Qzb73 Qzc16 Qz1050.
Import alignment.
Import Parameters SourceSemantics.
Import Qz1050 Qz1051 Qz887 Qz5ee Qzb6a Qzb6b Qzb6c Qzb48 Qz405 Qz318 Qz44f Qzc16.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Value footprints disjoint from every live node, under a heap ceiling. A nonempty value occupies the aligned words
   [byte_align ptr, value_end ptr len); value_end<=hp also rules out wrap. This replaces the split "values below h,
   nodes above h+16", which fails once mpt_set interleaves fresh value buffers with fresh nodes. *)
Definition value_end(ptr len:word64):N:=(w2n ptr+w2n len+7)/8*8.
Definition dv_range(hp:word64) kinds (live:word64->Prop)(ptr len:word64):Prop:=w2n len<=heapEnd /\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n sponge_frontier<=w2n(byte_align ptr) /\value_end ptr len<=w2n hp /\
forall n,live n ->value_end ptr len<=w2n n \/w2n n+trie_block_bytes(kinds n)<=w2n(byte_align ptr)).
Definition disjoint_values(hp:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=trie_value_cells kinds live;holds:=fun m=>forall n off,live n ->trie_value_offset(kinds n)=Some off ->
ordinaryDomain(n+n2w off)%w /\ordinaryDomain(n+n2w(off+8))%w /\dv_range hp kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A & B & V);split;[exact A|split;[exact B|]].
rewrite (W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma byte_align_w2n(p:word64):w2n(byte_align p)=w2n p/8*8.
Proof. unfold byte_align;rewrite w2n_align;reflexivity. Qed.
Lemma positive_length(len:word64):(n2w 0<+len)%w=true ->1<=w2n len.
Proof.
intros Pos;destruct(N.eq_dec(w2n len)0)as[Z|NZ];[|lia].
assert(E:len=n2w 0)by(rewrite <-(n2w_w2n len)at 1;now rewrite Z);subst len;discriminate Pos.
Qed.
(* The first word read lies inside the footprint. *)
Lemma value_end_first(ptr len:word64):(n2w 0<+len)%w=true ->w2n(byte_align ptr)+8<=value_end ptr len.
Proof.
intros Pos;pose proof(positive_length len Pos)as L;rewrite byte_align_w2n;unfold value_end.
assert(D:(w2n ptr+8)/8=w2n ptr/8+1)by(rewrite <-(N.div_add(w2n ptr)1 8)by discriminate;reflexivity).
assert(M:(w2n ptr+8)/8<=(w2n ptr+w2n len+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
nia.
Qed.
Lemma value_end_le(ptr len:word64)(w:N):w2n ptr+w2n len<=w ->w mod 8=0 ->value_end ptr len<=w.
Proof.
intros B Al;unfold value_end.
assert(K:w=w/8*8)by(pose proof(N.div_mod w 8 ltac:(discriminate));lia).
assert(Le:(w2n ptr+w2n len+7)/8<=(w+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
assert(E:(w+7)/8=w/8)by(rewrite K at 1;rewrite(N.div_add_l(w/8)8 7)by discriminate;change(7/8)with 0;lia).
lia.
Qed.
Lemma dv_raise hp hp' kinds live m:w2n hp<=w2n hp' ->holds(disjoint_values hp kinds live)m ->holds(disjoint_values hp' kinds live)m.
Proof.
intros G H n off In Eq;destruct(H n off In Eq)as(A & B & L & V);split;[exact A|split;[exact B|split;[exact L|]]].
intros Pos;destruct(V Pos)as(D & Sp & E & Dj);split;[exact D|split;[exact Sp|split;[lia|exact Dj]]].
Qed.
(* Compatibility: the decoded-witness split (values in [lo,hi], hi<=ws aligned, nodes at or above ws+40) is a sufficient case. *)


Lemma dv_leaf_input {F}(s:state 64 F) hp live kinds n:
mapped s ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(disjoint_values hp kinds live)(memory s) ->live n ->kinds n=leaf_block ->leaf_input s hp n.
Proof.
intros M (Room & _) Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[trie_block_bytes]in Room.
destruct(Graph n In)as(Tag & _);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w /\ordinaryDomain(n+n2w 56)%w /\dv_range hp kinds live(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd & Ld & Bound & First);change(w2n len<=heapEnd)in Bound.
destruct(first_at_from_domain s ptr len)as(f & Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[|exact Bound]]]]]]].
intro Pos;cbn[theWord]in First;destruct(First Pos)as(_ & _ & E & _);pose proof(value_end_first ptr len Pos);lia.
Qed.
Theorem dv_branch_input {F}(s:state 64 F) hp kinds live node:
mapped s ->w2n hp<=w2n heap_limit ->(forall n,live n ->w2n sponge_frontier+16<=w2n n) ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(disjoint_values hp kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->
live node ->kinds node=branch_block ->(forall i,i<16 ->slot_at(memory s)node i<>node) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
branch_input s node hp sponge_state_address sponge_pad_address.
Proof.
intros M Cap High (Fit & Apart) Graph Values Cache In K NotSelf (_ & _ & As & Ap & S & P).
destruct(Graph node In)as(Tag & Edges);rewrite K in Tag,Edges;cbn[stored_edges]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w /\ordinaryDomain(node+n2w 168)%w /\dv_range hp kinds live(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_ & _ & Length & Value).
assert(Geo:forall c,live c ->32<=trie_block_bytes(kinds c) /\w2n c+trie_block_bytes(kinds c)<=w2n hp /\w2n sponge_frontier+16<=w2n c)
by(intros c H;auto using trie_minimum_block).
destruct(Geo node In)as(_ & Size & Above);rewrite K in Size;cbn[trie_block_bytes]in Size.
pose proof(Cache node In)as(Al & _).
apply(branch_pool_input s (fun c=>live c /\c<>node) node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Above;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom & Spg & End & Disj);pose proof(value_end_first(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|]]].
destruct(Disj node In)as[E|E];[left;lia|right;rewrite K in E;cbn[trie_block_bytes]in E;exact E].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+ intros c (Ic & Ne);destruct(Geo c Ic)as(Min & FitC & Hi);destruct(Cache c Ic)as(_ & Dom & Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_ & _ & _ & Disj);pose proof(value_end_first(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
destruct(Disj c Ic)as[E|E];[left;lia|right;lia].
+ intros c d (Ic & _) (Id & _);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold disjoint_intervals;lia].
Qed.
(* The disjoint-value pool. *)
Definition dv_pool {F}(s:state 64 F)(hp:word64) live kinds:=
heap_ptr_at s hp /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\
(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\holds(disjoint_values hp kinds live)(memory s) /\
holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
Theorem dv_pool_begin {F}(s:state 64 F) hp live kinds node:
mapped s ->dv_pool s hp live kinds ->w2n hp<=w2n heap_limit ->live node ->memory s node<>panSem.Word(n2w 0) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->begin_input s node hp.
Proof.
intros M (H & Blocks & Graph & High & V & Cache & Edges) Cap In NonHash Layout.
pose proof(Edges node In)as Ed;destruct(kinds node)eqn:K.
- exfalso;apply NonHash;pose proof(proj1(Graph node In))as Tag;rewrite K in Tag.
destruct(memory s node)as[w];change(w=n2w 0)in Tag;now subst.
- left;exact(dv_leaf_input s hp live kinds node M Blocks Graph V In K).
- right;exists sponge_state_address,sponge_pad_address;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
rename Ed into E;destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(null_indexed_extension s node hp M ltac:(lia) Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+ exact(indexed_extension_input s sponge_frontier hp kinds live node c M(N.le_refl _)Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists sponge_state_address,sponge_pad_address;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size;lia.
+ exact(dv_branch_input s hp kinds live node M Cap High Blocks Graph V Cache In K Ed Layout).
Qed.
Theorem dv_pool_frame {F}(s t:state 64 F) hp next live kinds:
dv_pool s hp live kinds ->w2n hp<=w2n next ->heap_ptr_at t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->dv_pool t next live kinds.
Proof.
intros(H & Blocks & Graph & High & Values & Cache & Edges) Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Old;lia. }
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) G Graph).
- apply(dv_raise hp next kinds live _ Grow);apply(holds_local (disjoint_values hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
- apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+ intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
(* Publication keeps the pool: the finish call writes only the finished node's cache fields (8/16/24) and fresh heap, so
   graph, edge clauses and value pointers survive, the cached length of the finished node is bounded, and the value
   footprints stay below the (grown) ceiling. *)
Theorem dv_pool_finish {F}(s t:state 64 F) hp live kinds fr node:
mapped s ->dv_pool s hp live kinds ->w2n hp<=w2n heap_limit ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n heap_limit /\dv_pool t next live kinds.
Proof.
intros M (H & Blocks & Graph & High & Values & Cache & Edges) Cap In Layout Top Nd Data Run.
assert(Nodes:forall n,live n ->w2n sponge_frontier<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(walk_heap_monotone fill_finish_call s t hp None ltac:(vm_compute;reflexivity) M H Cap Run Logic.I)as(next & Next & Growth).
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->(node<>n \/(off<>8 /\off<>16)) ->off<>24 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O O24;exact(indexed_finish_cell s t hp live kinds fr node n off M H Blocks Graph Nodes In Nn Fit O O24 Layout Top Nd Data Run). }
assert(Frame:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & Nn & [->|E]).
- pose proof(Field n 0 Nn ltac:(pose proof(trie_minimum_block(kinds n));lia) ltac:(right;lia) ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in E;try contradiction.
+ subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[trie_block_bytes];lia) ltac:(right;lia) ltac:(lia)).
+ destruct E as(i & I & ->);exact(Field n (32+i*8) Nn ltac:(rewrite K;cbn[trie_block_bytes];lia) ltac:(right;lia) ltac:(lia)). }
exists next;split;[exact Growth|].
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) Frame Graph).
- apply(dv_raise hp next kinds live _ (proj1 Growth));apply(holds_local (disjoint_values hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & Nn & -> & Fit & K).
apply Field;[exact Nn|exact Fit| |];destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al & Dom & Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+ destruct(finish_call_packet s t fr node M Top Nd Data Run)as(buf & bytes & _ & Room & _ & Len & _).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n heap_limit)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+ pose proof(trie_minimum_block(kinds n))as Size.
rewrite(Field n 16 Nn ltac:(lia) (or_introl(not_eq_sym Ne)) ltac:(lia));exact Old.
- intros n Nn;pose proof(Edges n Nn)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
+ intros i I;unfold slot_at;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
(* Compatibility: the published witness split gives the disjoint-value pool. *)


Theorem dv_resume_frame {F}(s:state 64 F)(hp fp sp:word 64) fr node live kinds:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->dv_pool s hp live kinds ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
indexed_frame_data s fr node hp live kinds ->finish_data s fr node.
Proof.
intros M Ap Ord Pool In Layout Saved.
pose proof Pool as(_ & _ & Graph & _).
pose proof(frame_node_tag s fr node hp live kinds Graph In Saved)as NonHash.
pose proof(dv_pool_begin s hp live kinds node M Pool(proj1(proj2 Ord))In NonHash Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold indexed_frame_data in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply ready_finish_data;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];
destruct Input as[(v & len & f & TL & _)|(st & pad & St & Pad & [Ext|(_ & Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c & tag & len & TE & _);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End Qz1053.

Module Qz1054.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qz2c6.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz11.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz1d4 Qz3bb Qz258 ProtectedGlobal.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz1e Qz896 Qz898 Qz734 Qzc4.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz89c Qz30f.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz424 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz8ba Qz880 Qz351 Qz856 Qz102.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qzb48 Qz8e9 Qz3c6 Qz336 Qz2c0 Qz342 Qzc15 Qzd Qzf Qzb.
Import Qzb6e Qz1a0 Qz72e Qz8ea Qzb7c Qzb73 Qzc16 Qz1050.
Import alignment.
Import Parameters SourceSemantics.
Import Qz1050 Qz1051 Qz887 Qz5ee Qzb6a Qzb6b Qzb6c Qzb48 Qz405 Qz318 Qz44f Qzc16.
Open Scope N_scope.
Import Qz1053.
Local Opaque evaluate guest_table.
(* The encoder iteration over the disjoint-value pool (the witness-split chain with dv_pool). *)
Theorem dv_scan_pool {F}(s t:state 64 F) hp sp live kinds fr rest:
mapped s ->packed_walk s sp(fr::rest) ->dv_pool s hp live kinds ->
w2n hp<=w2n heap_limit ->evaluate(scan_choices,s)=(None,t) ->
packed_walk t sp(fr::rest) /\dv_pool t hp live kinds /\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(scan_frame_cell s t fr _ (proj1 M) Top);assumption).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer (strlit "heap_ptr") ltac:(cbn;auto)) s t None (proj1 M) Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite frame_slot_offset in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(packed_scan s t sp fr rest (proj1 M) Stack Run)(conj(dv_pool_frame s t hp hp live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem dv_scan_frame {F}(s t:state 64 F) hp sp live kinds fr rest node i:
mapped s ->packed_walk s sp(fr::rest) ->dv_pool s hp live kinds ->
w2n hp<=w2n heap_limit ->live node ->has_word s(strlit "nd")node ->
has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->evaluate(scan_choices,s)=(None,t) ->
indexed_frame_data t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
tag_selection t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp & Blocks & Graph & _).
destruct(witness_scan_selection s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(dv_scan_pool s t hp sp live kinds fr rest M Stack Pool Cap Run)as(_ & _ & W).
pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold indexed_frame_data in *;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[trie_block_tag]in Tag;change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(branch_select,s)=(None,t))in Run.
cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp hp live kinds Saved (N.le_refl _) Dom Be).
intros a [Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold compact_bytes;unfold compact_length in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
(* Push: the selected child has a nonzero tag, so it begins from the witness forest; older frames stay waiting. *)
Theorem dv_push_framed {F}(s t:state 64 F) hp fp sp live kinds frames node:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp frames ->
dv_pool s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "child")node ->(forall fr,List.In fr frames ->waiting_indexed_frame s fr hp live kinds) ->
evaluate(fill_push_arm,s)=(None,t) ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a) /\
exists q next,packed_walk t q(q::frames) /\w2n hp<=w2n next<=w2n heap_limit /\
dv_pool t next live kinds /\indexed_walk_frames t(q::frames)next live kinds.
Proof.
intros M Ap Ord Stack Pool In NonHash Lay Ch Wait Run.
pose proof Pool as(Hp0 & Blocks & Graph & Floor & _).
pose proof Ord as(_ & Cap & Lo & Order & Upper & Alh & _);pose proof Ap as(Hp & Fp & Sp).
pose proof(dv_pool_begin s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=trie_block_tag(kinds node))in Tag;subst k.
destruct(pushed_child_header_data s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia) Run)as(heap & H & Data & Cur).
destruct(push_installs_node s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Packed & Nd & _).
pose proof Stack as(_ & _ & Top & Links).
destruct(packed_child_push s t sp fp hp node frames (proj1 M) Sp Fp ltac:(unfold scratchStart in Lo;lia) Top Links Ch Hp Cap Lo Run)
as(q & _ & _ & _ & _ & _ & Old).
destruct(walk_heap_monotone fill_push_arm s t hp None ltac:(vm_compute;reflexivity) M Hp Cap Run Logic.I)as(next & Next & Grow).
pose proof H as H';unfold heap_ptr_at in H';rewrite H' in Next;injection Next as E;subst next.
pose proof(dv_pool_frame s t hp heap live kinds Pool(proj1 Grow)H(fun a B=>Old a(or_introl B)))as Pt.
split;[intros a _ B _;exact(Old a(or_introl B))|].
exists (scratch_base(n2w 48)sp),heap;split;[exact Packed|split;[exact Grow|split;[exact Pt|]]].
pose proof Packed as(_ & Lower & _ & _ & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(older_waiting_frame s t p hp heap live kinds (Wait p Member)(proj1 Grow) Dom Be).
intros a [Older|Above];apply Old;[left;exact Older|right;pose proof(packed_links_above _ _ _ (proj2(proj2(proj2 Stack))) p Member);lia].
Qed.


(* Pop: publication keeps the pool and every waiting ancestor. *)
Theorem dv_pop_framed {F}(s t:state 64 F) hp live kinds node sp fr rest:
mapped s ->packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->dv_pool s hp live kinds ->
w2n hp<=w2n heap_limit ->live node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
finish_data s fr node ->(forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds) ->evaluate(fill_pop_arm,s)=(None,t) ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a) /\
exists next,w2n hp<=w2n next<=w2n heap_limit /\dv_pool t next live kinds /\packed_walk t sp rest /\
forall p,List.In p rest ->waiting_indexed_frame t p next live kinds.
Proof.
intros M Packed Nd Pool Cap In Lay Data Rest Run.
pose proof Pool as(Hp & Blocks & Graph & _).
pose proof Packed as(_ & Low & Top & Links);change(has_word s(strlit "top")fr)in Top.
assert(W:forall mid,evaluate(fill_finish_call,s)=(None,mid) ->forall a,List.In a(fr::rest) ->memory mid a=memory s a).
{ intros mid E a I;apply(witness_finish_scratch s mid hp live kinds node fr M Top Nd Hp Blocks Graph In Cap Lay Data E).
pose proof(packed_links_above _ _ _ Links a I);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia. }
destruct(packed_pop_result s t sp fr rest (proj1 M) Packed W Run)as(Stack & _).
destruct(seq_done _ _ _ _ Run)as(mid & Fin & Pop);change(evaluate(fill_finish_call,s)=(None,mid))in Fin.
destruct(dv_pool_finish s mid hp live kinds fr node M Pool Cap In Lay Top Nd Data Fin)as(next & Grow & P).
destruct(assignment_state _ _ _ _ Pop)as(v & _ & ->).
split;[intros a A B C;exact(finish_borrowed_word s mid hp live kinds fr node a M Hp Blocks Graph In A B C Lay Top Nd Data Fin)|].
exists next;split;[exact Grow|split;[exact P|split;[exact Stack|]]].
exact(witness_finish_waiting s mid rest hp next live kinds node fr M Top Nd Hp Blocks Graph In Cap (proj1 Grow) Lay Data Fin Rest).
Qed.


Theorem dv_scan_and_decision_framed {F}(s u t:state 64 F) hp fp sp fr rest live kinds node i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp(fr::rest) ->
dv_pool s hp live kinds ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "nd")node ->has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->(forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds) ->
evaluate(scan_choices,s)=(None,u) ->evaluate(If fill_decision fill_push_arm fill_pop_arm,u)=(None,t) ->
exists frames ptr next,packed_walk t ptr frames /\dv_pool t next live kinds /\indexed_walk_frames t frames next live kinds /\ w2n hp<=w2n next /\ (forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M Ap Ord Stack Pool In Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(scan_waiting_ancestors s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au & Lu & Wu & _).
destruct(dv_scan_pool s u hp sp live kinds fr rest M Stack Pool Cap Scan)as(Su & Pu & ScanWords).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as Room.
intros a B;apply ScanWords;intros ->;rewrite frame_slot_offset in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(dv_scan_frame s u hp sp live kinds fr rest node i M Stack Pool Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du & (j & Bj & J) & Sel & Nu).
pose proof(mapped_preserved _ _ _ _ Scan M)as Mu.
assert(Ndu:has_word u(strlit "nd")node)by(unfold has_word;rewrite(framed_sound (strlit "nd") scan_choices eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(surviving_scalar s u scan_choices _ _ eq_refl Zero Scan)as(found & Fd).
change(evaluate(If(Cmp asm.NotEqual (Var Local(strlit "found"))(panLang.Const(n2w 0))) fill_push_arm fill_pop_arm,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(fill_pop_arm,u)=(None,t))in Choice.
pose proof(dv_resume_frame u hp fp sp fr node live kinds Mu Au Ord Pu In Lu Du)as Fin.
destruct(dv_pop_framed u t hp live kinds node sp fr rest Mu Su Ndu Pu Cap In Lu Fin Wu Choice)as(Saved & next & Grow & P & S & W).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact(resume_waiting_frames t rest next live kinds W)|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found (n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(fill_push_arm,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c & Ch & Live & TagC).
pose proof(pushed_parent_kind s u (kinds node) found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:waiting_indexed_frame u fr hp live kinds).
{ pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|
split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(dv_push_framed u t hp fp sp live kinds (fr::rest)c Mu Au Ord Su Pu Live TagC Lu Ch
ltac:(intros p [<-|I];[exact Parent|exact(Wu p I)]) Choice)as(Saved & q & next & S & Grow & P & Frames).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact Frames|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
Qed.


(* One full iteration of rlp_walk keeps the witness pool and the frame invariant. *)
Theorem dv_encoding_row_framed {F}(s t:state 64 F) hp sp fr rest live kinds:
mapped s ->guest_arenas s ->packed_walk s sp(fr::rest) ->dv_pool s hp live kinds ->
indexed_walk_frames s(fr::rest)hp live kinds ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->evaluate(rlp_walk,s)=(None,t) ->
exists frames ptr next,packed_walk t ptr frames /\dv_pool t next live kinds /\indexed_walk_frames t frames next live kinds /\ w2n hp<=w2n next /\ (forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M (heap & fp & ptr & (H & Fp & Sp) & Ord) Stack Pool ((LowFr & Room & node & i & In & Bound & Ncell & Cur & Data) & Wait) Lay Run.
pose proof Pool as(Hp & _ & Graph & _);unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
pose proof Stack as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(normal_decl _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
pose proof(actual_frame_value s _ fr 8 node nd Top Ncell Read)as ->.
destruct(normal_decl _ _ _ _ _ _ A)as(k & b & ReadK & B & ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=trie_block_tag(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:has_word u(strlit "nd")node)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(Kv:k=ValWord(trie_block_tag(kinds node)))by(apply(actual_frame_value u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(normal_decl _ _ _ _ _ _ B)as(c & d & [= <-] & D & ->);destruct(normal_decl _ _ _ _ _ _ D)as(f & last & [= <-] & E & ->).
destruct(seq_done _ _ _ _ E)as(mid & Scan & Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(K:has_word en top_key fr /\has_word en(strlit "nd")node /\has_word en(strlit "k")(trie_block_tag(kinds node)) /\has_word en(strlit "found")(n2w 0)).
{ unfold en,top_key,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Pack:packed_walk en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(dv_scan_and_decision_framed en mid last hp fp sp fr rest live kinds node i M (conj Hp(conj Fp G)) Ord Pack Pool In Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)
as(frames & nextptr & next & Final & P & Walk).
exists frames,nextptr,next;split;[repeat(apply packed_leave;[discriminate|]);exact Final|].
exact(conj P Walk).
Qed.
Theorem dv_encoding_row {F}(s t:state 64 F) hp sp fr rest live kinds:
mapped s ->guest_arenas s ->packed_walk s sp(fr::rest) ->dv_pool s hp live kinds ->
indexed_walk_frames s(fr::rest)hp live kinds ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->evaluate(rlp_walk,s)=(None,t) ->
exists frames ptr next,packed_walk t ptr frames /\dv_pool t next live kinds /\indexed_walk_frames t frames next live kinds.
Proof.
intros. pose proof (dv_encoding_row_framed s t hp sp fr rest live kinds) as Hfr.
repeat match type of Hfr with ?A -> _ => let HA := fresh in assert (HA:A) by assumption; specialize (Hfr HA);clear HA end.
destruct Hfr as (frames & ptr & next & Stack & Pool & Walk & _);exists frames,ptr,next;auto.
Qed.
End Qz1054.

Module Qz1055.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz3f6 Qz25d Qz432 Qz1e Qz1e3 Qzb55 Qzaf Qz61d Qz15.
Import Qz452 Qz455 Qzb68.
Import Qzb7a Qzb76 Qz1a0 Qz8e9 Qz45e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz310 Qz342 Qz3f8 Qz3f5 Qzb7a Qzb71 Qzb54 Qz3f6 Qzb98 Qzb70 Qzb6f Qzb6d Qz7a6 Qz1d0 Qz15 Qz30f Qz102a Qzb9a Qzb79 Qz209 Qz1042.
Import Qz3f3 Qz1039 Qz1043 Qz1044 Qz1045.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz15.entry_call=[fill_loop_tail] /\guest_sites gTop Qz15.entry_call=[top_dec] /\
guest_sites gR3 Qz15.entry_call=[rb3] /\guest_sites gR2 Qz15.entry_call=[rb2] /\guest_sites gR1 Qz15.entry_call=[rb1] /\
guest_sites gR0 Qz15.entry_call=[root_body] /\guest_sites gFr Qz15.entry_call=[fr_dec] /\guest_sites gMk Qz15.entry_call=[FB] /\
guest_sites sBad Qz15.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz15.entry_call=[scan_seq] /\guest_sites mF Qz15.entry_call=[found_dec] /\
guest_sites mCh Qz15.entry_call=[child_dec] /\guest_sites mK Qz15.entry_call=[k_dec] /\
guest_sites mR Qz15.entry_call=[rlp_walk] /\guest_sites mL Qz15.entry_call=[walk_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F) vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).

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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qzb48 Qz8e9 Qz3c6 Qz336 Qz2c0 Qz342 Qzc15.
Import Qzb6e Qz1a0 Qz72e Qz8ea Qzb7c Qzb73 Qzc16 Qz1050.
Import Qz9b Qzb0 Qzf Qzb.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Qz128 Qz137 Qz3de.
Import Qz8e.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzc.

Import Qz3e2.
Import Qz3f2.
Import Qz778 Qz1dd Qz77b Qz77a Qz1d1.
Import Qz77c.

Import Qz2e3 Qz24e Qz3cd Qz2ef.
Import Qz779.


Import Qz309.
Import Qzb97 Qzb96 Qzb81 Qzb95 Qzb90 Qzb85 Qzf5 Qzb2 Qz419 Qz953.
Import Qz16 Qz103d Qz2f3.
Import Qz248.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef ProtectedGlobal Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.

Import Qz754 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz25d Qz432 Qz1e Qzb55 Qz61d.
Import Qz455.

Import Qzb69 Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz452 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz310 Qz342 Qz3f8 Qz3f5 Qzb7a Qzb71 Qzb54 Qz3f6 Qzb98 Qzb70 Qzb6f Qzb6d Qz7a6 Qz15 Qz30f Qz102a Qzb9a Qzb79 Qz209 Qz1042.
Import Qz3f3 Qz1039.
Import Qz1d0.
Import Qz1e3 Qz1043 Qz1044 Qz1045 Qz1050 Qz1051.
Local Opaque evaluate guest_table.
Import Qza0.
Import Qz1052 Qz1053 Qz1054.
(* Loop-head invariant over the disjoint-value pool, its back-edge step, finish data at choices, the first head from
   the fill prefix and the owner-class composition. *)
Definition dloop_inv {F}(s:state 64 F) live kinds:=mapped s /\guest_arenas s /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier /\
exists sp frames hp,packed_walk s sp frames /\dv_pool s hp live kinds /\indexed_walk_frames s frames hp live kinds.
Definition dv_root {F}(x:state 64 F) hp live kinds node:=mapped x /\guest_arenas x /\
has_word x(strlit "node")node /\dv_pool x hp live kinds /\live node /\memory x node<>panSem.Word(n2w 0) /\
keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier.
Theorem dchain_finish_data {F}(w u:state 64 F) live kinds vnd vk:dloop_inv w live kinds ->
eval(dec_clock w)nd_read=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->
evaluate(scan_choices,pre_scan(dec_clock w)vnd vk)=(None,u) ->
forall sp fr rest,packed_walk u sp(fr::rest) ->exists node,has_word u(strlit "nd")node /\finish_data u fr node.
Proof.
intros(M & Ar & Lay & sp0 & frames0 & hp & Pk & Pool & Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_ & _ & Top & _);cbn[parent_of]in Top.
pose proof Pu as(_ & _ & Tu & Lu);cbn[parent_of]in Tu;destruct Lu as(_ & Nz & _).
assert(Keep:FLOOKUP(locals u)top_key=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))top_key)
by exact(keeps_local_sound top_key(scan_choices,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold has_word in Top,Tu;rewrite Tu in Keep;unfold pre_scan,top_key in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr & Room & n & i & Inn & Bi & Ncell & Cur & Data) & Wait).
pose proof Pool as(Hp & _ & Graph & _);unfold heap_ptr_at in Hp.
pose proof Pk as(G & Low & Top & Links);cbn[parent_of]in Top.
assert(Top0:has_word(dec_clock w)top_key fr0)by exact Top.
pose proof(actual_frame_value _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=trie_block_tag(kinds n))in Tg;subst tag.
assert(Ndw:has_word(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(trie_block_tag(kinds n)))by(apply(actual_frame_value _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(trie_block_tag(kinds n))))in Scan.
assert(K:has_word en top_key fr0 /\has_word en(strlit "nd")n /\has_word en(strlit "k")(trie_block_tag(kinds n)) /\has_word en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,top_key,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Me:mapped en)by exact M.
assert(Pack:packed_walk en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' & fp & sp' & (H' & Fp & Sp') & Ord).
rewrite Hp in H';injection H' as <-;rewrite G in Sp';injection Sp' as <-.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(dv_scan_frame en u hp sp0 live kinds fr0 rest0 n i Me Pack Pool Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du & _).
destruct(dv_scan_pool en u hp sp0 live kinds fr0 rest0 Me Pack Pool Cap Scan)as(Su & Pu' & _).
destruct(scan_waiting_ancestors en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au & Lu & _ & _).
pose proof Pu as(_ & _ & Tf & _);pose proof Su as(_ & _ & Tf0 & _);cbn[parent_of]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold has_word in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Scan Me).
exists n;split.
- unfold has_word;rewrite(keeps_local_sound(strlit "nd")(scan_choices,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(dv_resume_frame u hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Inn Lu Du).
Qed.
Local Example dwalk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)rlp_walk=true /\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)rlp_walk=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem dloop_inv_step {F}(w u:state 64 F) live kinds:dloop_inv w live kinds ->
child_run walk_loop w walk_loop u ->dloop_inv u live kinds.
Proof.
intros(M & Ar & Lay & sp & frames & hp & Pk & Pool & Frames)Edge.
destruct(walk_backedge w u Edge)as(_ & _ & Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(walk_backedge w u Edge)as((g & Eg & Ng) & _ & _);pose proof Pk as(_ & _ & Top & _);cbn[parent_of]in Top.
unfold stack_guard,run_guard in Eg;cbn[eval]in Eg;unfold has_word,top_key in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as <-;apply Ng;reflexivity. }
destruct(dv_encoding_row(dec_clock w)u hp sp fr rest live kinds Md Ar Pk Pool Frames Lay Run)
as(frames' & ptr & next & Pk' & Pool' & Frames').
destruct dwalk_sponge as(Cs & Cp).
split;[exact(mapped_preserved _ _ _ _ Run Md)|split;[exact(walk_keeps_arenas(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold keccak_scratch_layout in *;
rewrite(full_globals_sound _ _(preserves_key_sound(strlit "keccak_st")8)rlp_walk Cs(dec_clock w)u _(proj1 Md)Run),
(full_globals_sound _ _(preserves_key_sound(strlit "keccak_pad")8)rlp_walk Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool' Frames')).
Qed.
Theorem first_head_dv {F}(start s:state 64 F):code start=guest_table ->
reached Qz15.entry_call start fill_loop_tail s ->
exists x,reached Qz15.entry_call start FB x /\reached FB x walk_loop s /\
(typed_fill_entry x ->exists h live kinds,loop_inv s h live kinds) /\
(forall hp live kinds node,dv_root x hp live kinds node ->dloop_inv s live kinds).
Proof.
intros C R.
destruct first_checks as(B1 & B2 & B3 & B4 & B5 & B6 & B7 & _);destruct first_sites as(_ & S2 & S3 & S4 & S5 & S6 & S7 & S8 & _).
pose proof B6 as(Dc0 & _);pose proof B7 as(DcF & _).
(* top := fr *)
destruct(back_step _ _ start _ _ B1 C R ltac:(vm_compute;reflexivity))as(p2 & x2 & R2 & E2 & M2).
pose proof(pin _ _ _ _ _ C S2 R2 M2)as ->;pose proof E2 as E2c;rewrite top_eq in E2;inversion E2 as[? ? ? ? ? vt Et _| | | | | | | | |];subst.
(* begin call *)
destruct(back_step _ _ start _ _ B2 C R2 ltac:(vm_compute;reflexivity))as(p3 & x3 & R3 & E3 & M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite rb3_eq in E3;inversion E3 as[| |? ? ? ? Ebeg| | | | | | |];subst.
(* stores *)
destruct(back_step _ _ start _ _ B3 C R3 ltac:(vm_compute;reflexivity))as(p4 & x4 & R4 & E4 & M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite rb2_eq in E4;inversion E4 as[| |? ? ? ? E16| | | | | | |];subst.
destruct(back_step _ _ start _ _ B4 C R4 ltac:(vm_compute;reflexivity))as(p5 & x5 & R5 & E5 & M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite rb1_eq in E5;inversion E5 as[| |? ? ? ? E8| | | | | | |];subst.
destruct(back_step _ _ start _ _ B5 C R5 ltac:(vm_compute;reflexivity))as(p6 & x6 & R6 & E6 & M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite rb_eq in E6;inversion E6 as[| |? ? ? ? E0| | | | | | |];subst.
(* fr := scratch_alloc(48) *)
destruct(back_step _ _ start _ _ B6 C R6 ltac:(vm_compute;reflexivity))as(p7 & x7 & R7 & E7 & M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite frdec_eq in E7.
inversion E7 as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? va za EnA EvA ShA RtA];subst.
{ exfalso;pose proof(marked_call_origin gR0(fun _=>false)Dc0 _ _ _ _ _ _(Qz1dd.path_code _ _ C _ _ R7)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
(* mark := scratch_mark() *)
destruct(back_step _ _ start _ _ B7 C R7 ltac:(vm_compute;reflexivity))as(p8 & x8 & R8 & E8' & M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8' as E8c;rewrite fb_eq in E8'.
inversion E8' as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? vm zm EnM EvM ShM RtM];subst.
{ exfalso;pose proof(marked_call_origin gFr(fun _=>false)DcF _ _ _ _ _ _(Qz1dd.path_code _ _ C _ _ R8)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
assert(At0:reached FB x8 walk_loop(set_var(strlit "top")vt x2)).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
exists x8;split;[exact R8|split;[exact At0|split]].
{ intro Entry.
destruct Entry as(h & node & M & Arena & Node & (hp & live & kinds & Pool & Typed & In) & Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & Alh & _).
pose proof Pool as(out & dst & sec & HpP & _ & _ & _ & Work & _ & _ & _ & Blocks & Graph & _).
rewrite HpP in Hp;injection Hp as <-.
assert(Floor:w2n sponge_frontier<=w2n h)by(unfold key_workspace_end in Work;pose proof(N.le_max_l(w2n sponge_frontier)(w2n out+40));lia).
assert(Floor':w2n sponge_frontier<=w2n hp)by(pose proof Pool as(_ & _ & _ & _ & _ & _ & Rm & _);lia).
pose proof(indexed_node_begin _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=trie_block_tag(kinds node))in Tag;subst tg.
(* mark *)
pose proof EnM as(vsm & Avm & Lm & _);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
(* alloc *)
pose proof EnA as(vsa & Ava & La & _);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=guest_table)by exact Cx end.
unfold lookup_code in La;rewrite Cst,scratch_lookup_sized in La;destruct(_ && _)%bool in La;[injection La as <- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:guest_arenas za)by(exact(scratch_preserves_arenas st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_ & _ & Be & _).
apply(scratch_sized_return(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0 & low & Gp & Gf & Above & Room & -> & MemA & Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:begin_input entry node hp).
{ apply(begin_input_frame x8 entry node hp Input Dom Be).
- intros key [<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:guest_arenas entry)by exact Az;pose proof Ae as(hp' & fp' & sp' & (Ap & Af & As) & Ordered).
rewrite H0 in Ap;injection Ap as <-;rewrite Sq in As;injection As as <-.
assert(TagE:memory entry node=Word(trie_block_tag(kinds node)))by(change(memory za node=Word(trie_block_tag(kinds node)));rewrite MemA;exact Mem0).
(* root setup *)
assert(Setup:evaluate(root_setup,entry)=(None,x2)).
{ rewrite setup_eq;exact(Qz7a6.normal_sequence _ _ _ _ _ E0(Qz7a6.normal_sequence _ _ _ _ _ E8
(Qz7a6.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_ & Fit' & Low' & _).
destruct(packed_root_entry entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack & Child & LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as <-.
destruct(root_header_resumable entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)
ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next & Next & Grow & Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(root_setup_cursor entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(change(w2n heap_limit)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(root_setup_preserves_older entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(change scratchStart with 2952790016 in *;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:guest_arenas head)by exact(root_setup_keeps_arenas entry x2 None Me Ae Setup Logic.I).
(* the local reach from the fill entry to the loop head *)
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite loop_eq.
eapply reached_child;[|apply seq_left_run].
change fill_loop_tail with fill_loop_tail.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(frame_indexed_pool x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next
(fun k K=>reached_fill_workspace x8 head _ k Cx At K)
(reached_domain _ _ _ _ At)(Qz63c.reached_byte_order _ _ _ _ At)Old)as(PH & DH).
assert(Frames:indexed_walk_frames head[q]next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold indexed_frame_data in *;destruct(kinds node);exact Data]]]]. }
exists h,live,kinds;split;[exact(mapped_preserved _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(reached_fill_sponge x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
}
intros hp live kinds node WR.
destruct WR as(M & Arena & Node & Pool & In & NonHash & Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & Alh & _).
pose proof Pool as(HpP & Blocks & Graph & Floor & _);unfold heap_ptr_at in HpP.
rewrite HpP in Hp;injection Hp as <-.
assert(Floor':w2n sponge_frontier<=w2n hp)by(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia).
pose proof(dv_pool_begin _ hp live kinds node M Pool Fit In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=trie_block_tag(kinds node))in Tag;subst tg;clear NonHash.
(* mark *)
pose proof EnM as(vsm & Avm & Lm & _);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
(* alloc *)
pose proof EnA as(vsa & Ava & La & _);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=guest_table)by exact Cx end.
unfold lookup_code in La;rewrite Cst,scratch_lookup_sized in La;destruct(_ && _)%bool in La;[injection La as <- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:guest_arenas za)by(exact(scratch_preserves_arenas st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_ & _ & Be & _).
apply(scratch_sized_return(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0 & low & Gp & Gf & Above & Room & -> & MemA & Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:begin_input entry node hp).
{ apply(begin_input_frame x8 entry node hp Input Dom Be).
- intros key [<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:guest_arenas entry)by exact Az;pose proof Ae as(hp' & fp' & sp' & (Ap & Af & As) & Ordered).
rewrite H0 in Ap;injection Ap as <-;rewrite Sq in As;injection As as <-.
assert(TagE:memory entry node=Word(trie_block_tag(kinds node)))by(change(memory za node=Word(trie_block_tag(kinds node)));rewrite MemA;exact Mem0).
(* root setup *)
assert(Setup:evaluate(root_setup,entry)=(None,x2)).
{ rewrite setup_eq;exact(Qz7a6.normal_sequence _ _ _ _ _ E0(Qz7a6.normal_sequence _ _ _ _ _ E8
(Qz7a6.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_ & Fit' & Low' & _).
destruct(packed_root_entry entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack & Child & LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as <-.
destruct(root_header_resumable entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)
ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next & Next & Grow & Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(root_setup_cursor entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(change(w2n heap_limit)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(root_setup_preserves_older entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(change scratchStart with 2952790016 in *;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:guest_arenas head)by exact(root_setup_keeps_arenas entry x2 None Me Ae Setup Logic.I).
(* the local reach from the fill entry to the loop head *)
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite loop_eq.
eapply reached_child;[|apply seq_left_run].
change fill_loop_tail with fill_loop_tail.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
pose proof(dv_pool_frame x8 head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:indexed_walk_frames head[q]next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold indexed_frame_data in *;destruct(kinds node);exact Data]]]]. }
split;[exact(mapped_preserved _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(reached_fill_sponge x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH Frames)).
Qed.
Theorem head_classes_dv {F}(start:state 64 F):code start=guest_table ->
forall w,reached Qz15.entry_call start walk_loop w ->
exists x,reached Qz15.entry_call start FB x /\reached FB x walk_loop w /\
(typed_fill_entry x ->exists h live kinds,loop_inv w h live kinds) /\
(forall hp live kinds node,dv_root x hp live kinds node ->dloop_inv w live kinds).
Proof.
intros C w R;remember walk_loop as l eqn:L in R.
induction R as[|p s q u Prev IH Edge];[unfold walk_loop in L;discriminate L|subst q].
destruct(classical_dec(p=walk_loop))as[->|Other].
- destruct(IH eq_refl)as(x & Rx & Lx & Ty & Wi);exists x;split;[exact Rx|split;[exact(reached_child _ _ _ _ _ _ Lx Edge)|split]].
+ intro T;destruct(Ty T)as(h & live & kinds & I);exists h,live,kinds;exact(loop_inv_step s u h live kinds I Edge).
+ intros hp live kinds node WR;exact(dloop_inv_step s u live kinds(Wi hp live kinds node WR)Edge).
- destruct(first_edge start s u p C Other Prev Edge)as(-> & ->);exact(first_head_dv start s C Prev).
Qed.
(* An installed disjoint-value root: the root node bound with a nonzero tag, inside the pool. *)
Definition installed_dv_root {F}(x:state 64 F):=exists node hp live kinds,has_word x(strlit "node")node /\
memory x node<>panSem.Word(n2w 0) /\dv_pool x hp live kinds /\live node.
Theorem measured_from_dv_roots {F}(start:state 64 F):code start=guest_table ->fill_setup_all start ->
(forall x,reached Qz15.entry_call start FB x ->typed_root_entry x \/witness_fill_entry x \/installed_dv_root x) ->
measured_finish_sites Qz15.entry_call start.
Proof.
intros C Setup Cl u sp fr rest R Pk t Run.
destruct(choice_path start u C R)as(w & vnd & vk & Rw & En & Ek & Sc & Path).
destruct(head_classes_dv start C w Rw)as(x & Rx & Lx & Ty & Wi).
destruct(Setup x Rx)as(M & Ar & Lay).
destruct(Cl x Rx)as[(h & node & Nd & T)|[Wt|(node & hp & live & kinds & Nd & Tag & P & In)]].
- destruct(Ty(ex_intro _ h(ex_intro _ node(conj M(conj Ar(conj Nd(conj T Lay)))))))as(h' & live & kinds & I).
destruct(chain_finish_data w u h' live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' & Nd' & D).
exists node';split;[exact Nd'|exact D].
- destruct(Wt u sp fr rest(Path FB x Lx)Pk t Run)as(node & Nd & D);exists node;split;[exact Nd|exact D].
- pose proof(Wi hp live kinds node(conj M(conj Ar(conj Nd(conj P(conj In(conj Tag Lay)))))))as I.
destruct(dchain_finish_data w u live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' & Nd' & D).
exists node';split;[exact Nd'|exact D].
Qed.
(* The old witness split is a sufficient case. *)


Lemma dv_pool_state_frame {F}(a b:state 64 F) hp live kinds:state_frame a=state_frame b ->dv_pool a hp live kinds ->dv_pool b hp live kinds.
Proof.
intros E P;assert(Mem:memory a=memory b)by exact(f_equal memory E);assert(Gl:globals a=globals b)by exact(f_equal globals E).
unfold dv_pool,heap_ptr_at,witness_edges,slot_at in *;rewrite <-Mem,<-Gl;exact P.
Qed.
End Qz1055.

Module Qz1056.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz15 Qz1d0 Qz1e Qzd Qzf Qz26 Qz87a Qz87e Qz7cd Qz248 Qz469 Qz284 Qz464 Qzed Qz45c Qz45f Qz462 Qzaf Qz103a Qz1041 Qz1042 Qz73f Qz2f4 Qz6ca Qz116 Qzfc Qz303 Qz298 Qzf2.
Open Scope N_scope.
Theorem paired_fill_entry_arenas {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->fill_entry_arenas start.
Proof.
intros M B P u At.
destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) P)) as [Prior Saved].
exact(consumer_arenas start u (function_body guestFn__node_rlp_fill) 0 M B Prior Saved eq_refl At (N.le_0_l _)).
Qed.

Import Qz2ff.
Local Opaque trie_ops_table guest_table panSem.evaluate normal_lookup.
Local Lemma scratch_fill_fits_unit: scratch_fill_cost<=unit_fill_price.
Proof. vm_compute;discriminate. Qed.

Theorem measured_walk_unit_root {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
measured_finish_sites Qz15.entry_call start ->
reached_budget Qz15.entry_call start(function_body guestFn_mpt_root)unit_root_price.
Proof.
intros M B P Measured;set(root:=Qz15.entry_call).
pose proof(installed_packed_walk start M (paired_fill_entry_arenas start M B P)
(measured_finish_preserves root start M Measured)) as Walk.
pose proof(scratch_fill_routine root start Walk) as Fill.
assert(Unit:reached_budget root start(function_body guestFn__node_rlp_fill)unit_fill_price).
{ intros s r t k At Map Run Fin Work.
exact(N.le_trans _ _ _ (Fill s r t k At Map Run Fin Work) scratch_fill_fits_unit). }
pose proof(reached_put root start trie_ops_table _ _ _ _ unit_fill_price (trie_base_env root start) decl_node_rlp_fill Unit) as Seed.
pose proof(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m))
(add_counted_reached root start) trie_wrappers _ Seed) as Env.
exact(Env _ _ _ _ _ declmpt_root unit_root_checked).
Qed.
End Qz1056.

Module Qz1057.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1045 Qz104d Qz104e Qz1042 Qz15 Qz1d0 Qz30f Qz1029 Qzd Qzf Qzb Qza0 Qz1e Qz45f Qz26 Qz87a Qz87e Qz7ca.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1049 Qz1051 Qz1052 Qz1053 Qz1055.
Definition state_root_disjoint_pools {F}(start:state 64 F):=forall node h en site caller args,
reached Qz15.entry_call start(function_body guestFn_compute_state_root)en ->
lreach(function_body guestFn_compute_state_root)en site caller ->calls_here site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->memory caller node<>panSem.Word(n2w 0) ->
memory caller(node+n2w 8)%w=panSem.Word(n2w 0) ->memory caller(node+n2w 24)%w=panSem.Word(n2w 0) ->
exists hp live kinds,dv_pool caller hp live kinds /\live node.




Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qz71c Qzd Qz11c Qz45f Qz26 Qz37a Qz87e Qz1e Qz11d Qz1d0 Qz139 Qz77f Qz751 Qzf Qze73 Qz8e2 Qz15 Qz0 Qz746 Qz73f.

Open Scope N_scope.

Import Qz1056.
Import Qz104d.
End Qz1057.

Module Qz1058.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qz8df Qzb1.
Import Qza52 Qz8e0 Qza02.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz5cd.
Import Qza60 Qza5f Qz926 Qz923.
Import Qza61 Qza7c Qza7a Qz7ca.

Import Qzb67 Qz45f Qz26 Qz1a0 Qz1d1 Qzb9d Qzba5 Qzba7 Qzb9e Qzba4 Qzb48 Qzb6d Qzb2a Qz8da Qz8e9 Qzc.
Import Qzb9c Qz8d9 Qz1e.
Definition separated_index_rows {F}(start:state 64 F):=forall row t h arr n i,
reached Qz15.entry_call start trie_row row ->has_word row(strlit "m")h ->typed_root_handle row h ->
has_word row(strlit "slice_arr")arr ->has_word row(strlit "n")(n2w n) ->has_word row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->
evaluate(trie_row,row)=(None,t) ->typed_root_handle t h /\indexed_descriptor_values t arr h n.
Theorem separated_index_loop {F}(start head t:state 64 F)mark arr n:
mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->
reached Qz15.entry_call start index_loop head ->has_word head(strlit "m")mark ->
typed_root_handle head mark ->has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
evaluate(index_loop,head)=(None,t) ->typed_root_handle t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached index_loop head index_loop s ->has_word s(strlit "m")mark ->
typed_root_handle s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->indexed_descriptor_values s arr mark n ->
evaluate(index_loop,s)=(None,t) ->typed_root_handle t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(trie_row,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(byte_flow_sound trie_row eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:has_word s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(installed_index_workspace start (dec_clock s) trie_row M Base eq_refl Row)as(key & K & Kr & _).
destruct(RowResult (dec_clock s) u mark arr n (w2n ix) Row Tree Typed A N Iw Lt Bound Room Values
(ex_intro _ key (conj Kr(Order ltac:(lia) key K))) B)as(Tu & Vu).
assert(TreeU:has_word u(strlit "m")mark)by(unfold has_word;rewrite(framed_sound(strlit "m")trie_row eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia) u eq_refl (reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) TreeU Tu);try assumption.
+ unfold has_word;rewrite(framed_sound (strlit "slice_arr") trie_row eq_refl _ _ _ B Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "n") trie_row eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _) Hm Initial Arr Count V Loop).
Qed.
End Qz1058.

Module Qz1059.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz104b Qzb2a Qzbe4 Qzba5 Qzb67 Qz1a0 Qzb9d Qzb9c Qza61 Qz923 Qza02 Qz8db Qz8da Qz1ee Qz8b1 Qz3d4 Qz1e2 Qz15 Qz1d0 Qz102a Qz1dd Qz1e3 Qz30f Qz1029 Qzb Qzd Qzf Qz26 Qz87e Qz45f Qz7ca Qz45e Qz1e Qz8e Qz8dd Qz269 Qz9b Qz8d6 Qzbe3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,Qz1d0.entry_call s name xs b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Import Qz1058 Qzbaa Qz8a6 Qzba4 Qz3d4.
Definition start_key_before {F}(start:state 64 F)(arr:word 64):=
forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Definition execution_index_inputs {F}(start entry:state 64 F):=exists mark arr n,
indexed_descriptor_call entry mark arr n /\(0<n ->start_key_before start arr) /\w2n mark<=w2n heap_limit.
Theorem execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
separated_index_rows start ->
indexed_descriptor_call entry mark arr n ->(0<n ->start_key_before start arr) ->
w2n mark<=w2n heap_limit ->
has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(indexed_root_call_prefix entry caller site args Lex Here)as(en & init & Mark & New & Head & Loop & Tail).
assert(Init:reached Qz15.entry_call start initialized_index init).
{ exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock entry)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with Qz1d0.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(entry_locals st name xs body ls rt _ _ _ [ValWord(n2w 0);ValWord(n2w 0)] C Fn Enter eq_refl)as(-> & ->) end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in * end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
destruct(reached_indexed_empty_layout start u M (declaration_base _ _ _ D) Init)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Handle:has_word head(strlit "m")mark)by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark).
{ apply(join_indexed_root_fields head mark (empty_index_path_graph u mark Owned));exact(empty_index_root_fields head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key [<-|[<-|[]]];unfold head,u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(matched_descriptor_entry entry head mark arr n Call Keys Old)as(Ar & Count & V).
pose proof Call as(_ & _ & _ & Bound & Space & _).
assert(Inv:=separated_index_loop start head caller mark arr n M (declaration_base _ _ _ D) Rows
(reached_trans _ _ _ _ _ _ At Head) Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold has_word;rewrite(framed_sound(strlit "m")index_loop eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End Qz1059.

Module Qz105a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1046 Qz1049 Qz310 Qz1dd Qz30f Qz15 Qz1029 Qz1d0 Qz248 Qzf Qzd Qz1038.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=
match p with DecCall _ One f [] (DecCall _ One g _ _)=>
bool_decide(f=strlit "heap_mark") && bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:
forallb(declaration_origin builder_shape builder_named)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent builder_shape(fun _=>false))(fun _=>true)Qz15.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qz102a Qz104d Qzba5 Qzba4 Qz1a0 Qza02 Qzb67 Qz9b Qzb.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Definition wd:=Var Global(strlit "wd_rlp_slices"):exp 64.
Local Definition payload_word k:=panLang.Load One(increment(strlit "pl")(n2w k)).
Definition header_builder_args: list(list(exp 64)):=
[[payload_word 32;payload_word 40;arg "txr"];[wd;arg "nwd";arg "wr"]].
Definition execute_builder_args: list(list(exp 64)):=
[[arg "txs";arg "ntx";arg "txroot"];[arg "rcs";arg "ntx";arg "rroot"];[wd;payload_word 56;arg "wroot"]].
Local Example lists_checked:
guest_callers(strlit "build_mpt_indexed")=[strlit "payload_header";strlit "execute_block"] /\
allcalls(strlit "build_mpt_indexed")(function_body guestFn_payload_header)=header_builder_args /\
allcalls(strlit "build_mpt_indexed")(function_body guestFn_execute_block)=execute_builder_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example declarations:
FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(function_body guestFn_payload_header,One)) /\
FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(function_body guestFn_execute_block,One)).
Proof. vm_compute;auto. Qed.
Example builder_decl:
FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_builder_owner {F}(start entry:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
exists body en site caller args ls,
reached Qz15.entry_call start body en /\lreach body en site caller /\calls_here site(strlit "build_mpt_indexed")args /\
Qz1d0.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One /\entry=set_locals ls(dec_clock caller) /\
((body=function_body guestFn_payload_header /\In args header_builder_args) \/
(body=function_body guestFn_execute_block /\In args execute_builder_args)).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming builder_shape(fun _=>false)builder_named D P _ start entry _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path),builder_decl in L.
destruct(_ && _)%bool in L;[injection L as _ <-|discriminate].
destruct(activation_split _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz15.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "build_mpt_indexed") args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite (proj1 lists_checked) in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B & S);destruct lists_checked as(_ & BA & SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_payload_header)by congruence;subst pc.
left;split;[reflexivity|rewrite <-BA;exact A].
- rewrite S in Decl;assert(T:pc=function_body guestFn_execute_block)by congruence;subst pc.
right;split;[reflexivity|rewrite <-SA;exact A].
Qed.

Definition builder_argument_bounds {F}(start caller:state 64 F) args:=exists hdr mark arr n out,
extra.OPT_MMAP(eval caller)args=Some[ValWord arr;ValWord(n2w n);out] /\
heap_ptr_at caller mark /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\indexed_descriptor_values caller arr mark n /\
(0<n ->descriptor_order start hdr arr) /\w2n hdr<=w2n mark /\w2n mark<=w2n heap_limit /\sponge_block_table caller hdr.
Theorem builder_input_from_arguments {F}(start caller:state 64 F)args ls:
code caller=guest_table ->
Qz1d0.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller args ->builder_encoding_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros C Enter(hdr & mark & arr & n & out & Args & Hp & Bound & Room & Values & Order & Low & Cap & Tab).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ C builder_decl Enter Args)as(_ & ->).
exists hdr,mark,arr,n;split;[|exact(conj Order(conj Low(conj Cap Tab)))].
unfold indexed_descriptor_call;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
Qed.
End Qz105a.

Module Qz105b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz1029 Qz1d0 Qz30f Qz1e3 Qz102a Qz1038 Qza18 Qza1b Qz644 Qz1e Qz3b0 Qz8e Qz96.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma reached_call_after_sequence {F} p tail(s caller:state 64 F)site name args:
lreach(Seq p tail)s site caller ->calls_here site name args ->allcalls name p=[] ->
exists u,evaluate(p,s)=(None,u) /\ lreach tail u site caller.
Proof.
intros Path Call Empty;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Inside|Right]];[contradiction| |exact Right].
pose proof(allcalls_reach _ _ _ _ _ _ Inside Call)as Bad;now rewrite Empty in Bad.
Qed.
Definition header_fields_before_builder(p:prog 64):=forall F(s caller:state 64 F) q args hdr,
mapped s ->has_word s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->
lreach p s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists u,reached p s header_ommer_alloc u /\lreach header_ommer_alloc u q caller /\mapped u /\
locals u=locals s /\globals u=globals s /\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).

Local Lemma header_fields_here:header_fields_before_builder header_ommer_alloc.
Proof. intros F s caller q args hdr M H Low Fit Path Call;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma header_fields_step x p:
allcalls(strlit "build_mpt_indexed")x=[] ->header_write_frame x ->header_fields_before_builder p ->header_fields_before_builder(Seq x p).
Proof.
intros Empty Frame Tail F s caller q args hdr M H Low Fit Path Call.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Path Call Empty)as(u & Run & Sub).
destruct(Frame F s u hdr (n2w 0) M H Fit Low Run)as(L & G & _).
assert(Hu:has_word u(strlit "h")hdr)by(unfold has_word;rewrite L;exact H).
destruct(Tail F u caller q args hdr (mapped_preserved _ _ _ _ Run M) Hu Low Fit Sub Call)
as(v & Re & Lex & Mv & Lv & Gv & Words).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,Run]|exact Re]|].
split;[exact Lex|split;[exact Mv|split;[congruence|split;[congruence|]]]].
intros a Below;rewrite Words by exact Below;exact(proj2(proj2(Frame F s u hdr a M H Fit Below Run))).
Qed.
Theorem header_stores_before_builder:header_fields_before_builder header_record_fields.
Proof.
unfold header_record_fields;cbn[payload_header_body function_body guestFn_payload_header body].
repeat first[exact header_fields_here|apply header_fields_step;[reflexivity|first[exact header_clear_frame|eapply header_store_frame;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End Qz105b.

Module Qz105c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qz1e Qz8e Qz30f Qz1d0 Qz1029 Qz102a Qz1e3 Qz9b Qz1a0 Qzb0 Qz105b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma builder_after_literal_alloc {F}(s caller:state 64 F) key tail n hp q args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->
let p:=DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail in
lreach p s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists b,reached p s tail b /\lreach tail b q caller /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
globals b=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w n))) /\
w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit.
Proof.
intros M H Cap Small p Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(r & b & Step & Sub)].
{ unfold p in Here;destruct Here as[Bad _];discriminate. }
assert(At:reached p s r b)by(eapply reached_child;[apply reached_root|apply lchild_child,Step]).
unfold p in Step;inversion Step;subst.
match goal with E:entry_call s _ _ ?pc ?ls ?rt |- _ =>
destruct(entry_locals s _ _ pc ls rt _ _ _ [ValWord(n2w n)] (proj1 M) alloc_lookup_fields E eq_refl)as(-> & ->) end.
match goal with R:evaluate(_,?en)=(Some(panSem.Return ?val),?z) |- _ =>
destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl R)as(ptr & Ptr & Room & Limit & -> & Mem & G);
pose proof(mapped_preserved _ _ _ _ R M)as Map end.
change(heap_ptr_at s ptr)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Cap);rewrite w2n_n2w,N.mod_small in Room by exact Small.
eexists;exact(conj At(conj Sub(conj Map(conj eq_refl(conj Mem(conj G(conj Room Limit))))))).
Qed.
End Qz105c.

Module Qz105d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qz1e Qz8e Qz30f Qz1d0 Qz1029 Qz102a Qz1e3 Qz9b Qz1a0 Qzb0 Qz105b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz105c Qza1d Qza18 Qz3b0 Qz1033 Qz2c0 Qz96 Qzc4 Qz1038 Qz2bf Qz12c.
Theorem reached_header_alloc_before_builder {F}(s caller:state 64 F) si pl hp site args:
mapped s ->has_word s(strlit "si")si ->memory s si=panSem.Word pl ->
heap_ptr_at s hp ->8<=w2n hp ->w2n hp<=w2n heap_limit ->
lreach payload_header_body s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,reached payload_header_body s header_ommer_alloc u /\lreach header_ommer_alloc u site caller /\mapped u /\has_word u(strlit "h")hp /\has_word u(strlit "pl")pl /\
globals u=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 248))) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\w2n hp+248<=w2n(heap_next hp(n2w 248)) /\w2n(heap_next hp(n2w 248))<=w2n heap_limit.
Proof.
intros M Si Obj Ptr Low Cap Path Here.
change(lreach(Dec(strlit "pl")One(header_load(strlit "si")0)header_raw_decl)s site caller)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & Read & Sub)];[contradiction|].
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W).
unfold has_word in X,Si;rewrite Si in X;injection X as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Sub)as[(-> & _)|(raw & ReadRaw & Tail)];[contradiction|].
destruct(builder_after_literal_alloc (set_var(strlit "raw")raw(set_var(strlit "pl")(ValWord pl)s)) caller (strlit "h") header_record_fields 248 hp site args M Ptr Cap eq_refl Tail Here)
as(b & First & R & Mb & L & Mem & G & Room & Fit).
assert(H:has_word b(strlit "h")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(P:has_word b(strlit "pl")pl)by(unfold has_word;rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(header_stores_before_builder F b caller site args hp Mb H Low ltac:(pose proof(w2n_lt(heap_next hp(n2w 248)));lia) R Here)
as(u & Stores & Lex & Mu & Lu & Gu & Words).
assert(V:exists w,raw=ValWord w)by(exact(scalar_load_word _ _ _ ReadRaw)).
destruct V as(w & ->).
exists u;split.
{ eapply reached_trans;[|exact Stores];eapply reached_trans;[|exact First].
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|reflexivity]]|eapply dec_run;[exact ReadRaw|reflexivity]]. }
split;[exact Lex|split;[exact Mu|]];unfold has_word in *;rewrite Lu,Gu,G.
split;[exact H|split;[exact P|split;[reflexivity|split;[|auto]]]].
intros a Below;rewrite Words,Mem by exact Below;reflexivity.
Qed.
End Qz105d.

Module Qz105e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qza17 Qz105b Qz102a Qz1d0 Qz30f Qz1029 Qzd Qzf Qz1033 Qz3b0 Qzb Qz8e Qz644 Qz641 Qz9d Qz1d1 Qz844 Qz1e3 Qz1e Qz197 Qz1df.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition copy_before_builder(p:prog 64):=forall F(s caller:state 64 F)h pl q args,
mapped s ->has_word s(strlit "h")h ->has_word s(strlit "pl")pl ->w2n h+248<=dimword 64 ->
lreach p s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists u,reached p s limit_store_tail u /\lreach limit_store_tail u q caller /\mapped u /\has_word u(strlit "h")h /\has_word u(strlit "pl")pl /\
forall a,w2n a<w2n h ->memory u a=memory s a.
Local Lemma copy_here:copy_before_builder limit_store_tail.
Proof. intros F s caller h pl q args M H P Fit R C;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma copy_store addr val off tail:fixed_offset(strlit "h")addr=Some off ->off<248 ->copy_before_builder tail ->
copy_before_builder(Seq(Store addr val)tail).
Proof.
intros O B Tail F s caller h pl q args M H P Fit R C.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ R C eq_refl)as(u & S & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ S))as L.
assert(Hu:has_word u(strlit "h")h)by(unfold has_word;rewrite L;exact H).
assert(Pu:has_word u(strlit "pl")pl)by(unfold has_word;rewrite L;exact P).
destruct(Tail F u caller h pl q args (mapped_preserved _ _ _ _ S M) Hu Pu Fit Rest C)
as(v & At & Lex & Mv & Hv & Pv & Keep).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo.
exact(proj1(record_store _ 248 addr val off O B F s u None h a M H Fit Lo S)).
Qed.
Local Lemma copy_alloc k sh xs tail:k<>strlit "h" ->k<>strlit "pl" ->copy_before_builder tail ->
copy_before_builder(DecCall k sh(strlit "alloc")xs tail).
Proof.
intros D E Tail F s caller h pl q args M H P Fit R C.
destruct(lreach_first _ _ _ _ R)as[(-> & _)|(t & b & Step & Rest)];[destruct C as[Bad _];discriminate|].
assert(Atb:reached (DecCall k sh(strlit "alloc")xs tail)s t b)by(eapply reached_child;[apply reached_root|apply lchild_child,Step]).
inversion Step;subst.
match goal with Enter:entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(panSem.Return _),_) |- _ =>
destruct Enter as(vs & A & Look & _);rename Run into Call end.
rewrite(proj1 M)in Look.
pose proof(allocating_call_memory _ _ _ _ (dec_clock s) _ _ Look (proj1 M) Call)as Same.
lazymatch type of Rest with lreach _ ?u _ _=>set(b:=u)in * end.
assert(Hb:has_word b(strlit "h")h)by(apply bind_other;assumption).
assert(Pb:has_word b(strlit "pl")pl)by(apply bind_other;assumption).
destruct(Tail F b caller h pl q args (mapped_preserved _ _ _ _ Call M) Hb Pb Fit Rest C)as(v & At & Lex & Mv & Hv & Pv & Keep).
exists v;split;[exact(reached_trans _ _ _ _ _ _ Atb At)|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo;unfold b;cbn[set_var set_locals memory];now rewrite Same.
Qed.
Theorem copy_fields_before_builder:copy_before_builder after_ommers_hash.
Proof.
unfold after_ommers_hash,byte_tail,marked_tail;cbn[prefix_target byte_prefix payload_header_body function_body guestFn_payload_header body].
repeat first[exact copy_here|eapply copy_store;[reflexivity|vm_compute;reflexivity|]|apply copy_alloc;[discriminate|discriminate|]].
Qed.
End Qz105e.

Module Qz105f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105e Qza19 Qz105b Qza17 Qz3b0 Qz1d5 Qz648 Qzd5 Qz11 Qz428 Qz2bf Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem hash_before_builder {F}(s caller:state 64 F) q args hdr pl tmp oh st pad frontier:
mapped s ->has_word s(strlit "h")hdr ->has_word s(strlit "pl")pl ->has_word s(strlit "tmp")tmp ->has_word s(strlit "oh")oh ->
keccak_scratch_layout s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->
w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->
lreach(Seq byte_command byte_tail)s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists pre,reached(Seq byte_command byte_tail)s limit_store_tail pre /\lreach limit_store_tail pre q caller /\mapped pre /\
has_word pre(strlit "h")hdr /\has_word pre(strlit "pl")pl /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H P Tmp Out (St & Pad & As & Ap & Bst & Bp) Fit Bt Bo Of Path C.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Path C eq_refl)as(b & Byte & More).
destruct(byte_write_range (loc "tmp") (panLang.Const(n2w 192)) s b tmp (w2n tmp) 1 Tmp ltac:(lia) Byte)as(LocB & GlB & ByteMem).
rewrite ommers_hash_site in More;destruct(reached_call_after_sequence _ _ _ _ _ _ _ More C eq_refl)as(c & Hash & Rest).
pose proof(mapped_preserved _ _ _ _ Byte M)as Mb;pose proof(mapped_preserved _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(discard_call_locals _ _ _ _ Hash)as LocC.
assert(Hc:has_word c(strlit "h")hdr)by(unfold has_word;rewrite LocC,LocB;exact H).
assert(Pc:has_word c(strlit "pl")pl)by(unfold has_word;rewrite LocC,LocB;exact P).
destruct(copy_fields_before_builder F c caller hdr pl q args Mc Hc Pc Fit Rest C)as(pre & At & Lex & Mp & Hp & Pp & Mem).
exists pre;split.
- eapply reached_trans;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite <-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Lex|split;[exact Mp|split;[exact Hp|split;[exact Pp|]]]].
intros a Low Below;rewrite Mem by lia.
rewrite(keccak_preserves_low_cell b c (loc "tmp")(panLang.Const(n2w 1))(loc "oh") st pad oh (n2w 1) a (proj1 Mb)
ltac:(rewrite GlB;exact St) ltac:(rewrite GlB;exact Pad) O eq_refl As Ap ltac:(lia) ltac:(lia) ltac:(lia) Of Hash).
apply ByteMem;left;lia.
Qed.
End Qz105f.

Module Qz1060.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem header_metadata_before_builder {F}(s caller:state 64 F) q args hdr si pl st pad:
mapped s ->has_word s(strlit "si")si ->memory s si=panSem.Word pl ->heap_ptr_at s hdr ->8<=w2n hdr ->
w2n hdr<=w2n heap_limit ->sponge_block_table s hdr ->keccak_scratch_layout s st pad sponge_frontier ->
lreach payload_header_body s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists pre,reached payload_header_body s limit_store_tail pre /\lreach limit_store_tail pre q caller /\mapped pre /\
has_word pre(strlit "h")hdr /\has_word pre(strlit "pl")pl /\allocated_through(w2n hdr)(globals pre) /\sponge_block_table pre hdr /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(reached_header_alloc_before_builder s caller si pl hdr q args M Si Obj Ptr Low Cap Path C)
as(u & ToU & Rest & Mu & H & P & G & Old & Room & Fit).
set(oh:=heap_next hdr(n2w 248))in *.
assert(Hu:heap_ptr_at u oh)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(builder_after_literal_alloc u caller (strlit "oh") header_tmp_alloc 32 oh q args Mu Hu Fit eq_refl Rest C)
as(d & ToD & Rd & Md & Ld & Memd & Gd & Second & Cap2).
set(tmp:=heap_next oh(n2w 32)) in *.
assert(Hd:heap_ptr_at d tmp)by(unfold heap_ptr_at;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(builder_after_literal_alloc d caller (strlit "tmp") (Seq byte_command byte_tail) 8 tmp q args Md Hd Cap2 eq_refl Rd C)
as(e & ToE & Re & Me & Le & Meme & Ge & Third & Cap3).
assert(He:has_word e(strlit "h")hdr)by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;exact H).
assert(Pe:has_word e(strlit "pl")pl)by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;exact P).
assert(Oe:has_word e(strlit "oh")oh)by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:has_word e(strlit "tmp")tmp)by(unfold has_word;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:keccak_scratch_layout e st pad sponge_frontier)by(unfold keccak_scratch_layout;rewrite Ge,Gd,G,!FLOOKUP_UPDATE;exact Layout).
destruct(hash_before_builder e caller q args hdr pl tmp oh st pad sponge_frontier Me He Pe Te Oe Ke
ltac:(pose proof(w2n_lt oh);lia) ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt tmp);lia) Re C)
as(pre & ToPre & Lex & Mp & Hp & Pp & Same).
assert(At:reached payload_header_body s limit_store_tail pre)
by(eapply reached_trans;[exact ToU|];eapply reached_trans;[exact ToD|];eapply reached_trans;[exact ToE|exact ToPre]).
assert(W:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a)
by(intros a Bot Top;rewrite Same,Meme,Memd,Old by assumption;reflexivity).
exists pre;refine(conj At(conj Lex(conj Mp(conj Hp(conj Pp(conj _ (conj _ W))))))).
- eapply header_copy_heap_floor;[exact(proj1 M)|exists hdr;exact(conj Ptr(conj (N.le_refl _) Cap))|exact At].
- apply(sponge_block_table_frame s pre hdr hdr Table (N.le_refl _));[| |exact W].
+ assert(Key:keeps_key(strlit "bs")after_init_name payload_header_body=true)by(vm_compute;reflexivity).
exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ pre (proj1 M) Key At)).
+ rewrite(proj2 M),(proj2 Mp);reflexivity.
Qed.
End Qz1060.

Module Qz1061.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz355 Qza21 Qz1d1 Qz9d Qz1df Qz1d5 Qz197 Qz105b Qz102a.
Definition builder_length_prefix p:=forall F(s t:state 64 F) site args hdr,
mapped s ->has_word s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->allocated_through(w2n hdr)(globals s) ->
lreach p s site t ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,reached p s header_length_binding u /\lreach header_length_binding u site t /\
has_word u(strlit "h")hdr /\allocated_through(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma builder_length_done:builder_length_prefix header_length_binding.
Proof. intros F s t site args hdr M H Fit Floor E C;exists s;split;[apply reached_root|auto 8]. Qed.
Lemma builder_length_store a v q off:fixed_offset(strlit "h")a=Some off ->off<248 ->builder_length_prefix q ->builder_length_prefix(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t site args hdr M H Fit Floor E C.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ E C eq_refl)as(z & W & Run).
destruct(store_keeps_bindings _ _ _ _ W)as(L & G).
destruct(More F z t site args hdr (mapped_preserved _ _ _ _ W M) ltac:(unfold has_word;rewrite L;exact H) Fit ltac:(rewrite G;exact Floor) Run C)as(u & At & End & Hu & Credit & Keep).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(header_store_frame a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma builder_length_decl k sh e q:k<>strlit "h" ->builder_length_prefix q ->builder_length_prefix(Dec k sh e q).
Proof.
intros Ne More F s t site args hdr M H Fit Floor E C.
destruct(lreach_first _ _ _ _ E)as[(-> & _)|(r & u & Edge & Run)];[contradiction|].
assert(At:reached(Dec k sh e q)s r u)by(eapply reached_child;[apply reached_root|apply lchild_child,Edge]).
inversion Edge;subst.
destruct(More F (set_var k val s) t site args hdr M (bind_other s k val _ hdr Ne H) Fit Floor Run C)as(z & Site & End & Hz & Credit & Keep).
exists z;split;[eapply reached_trans;[exact At|exact Site]|auto 8].
Qed.
Lemma builder_length_alloc k n q:k<>strlit "h" ->n<dimword 64 ->builder_length_prefix q ->
builder_length_prefix(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t site args hdr M H Fit (hp & Hp & Low & Hi) E C.
destruct(builder_after_literal_alloc s t k q n hp site args M Hp Hi Small E C)
as(b & At & Run & Mb & L & Mem & G & Space & Lim).
assert(Hb:has_word b(strlit "h")hdr)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:allocated_through(w2n hdr)(globals b))by(exists(heap_next hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b t site args hdr Mb Hb Fit Credit Run C)as(z & Site & End & Hz & Cz & Keep).
exists z;split;[eapply reached_trans;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.

Lemma builder_length_zero_alloc name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->builder_length_prefix q ->
builder_length_prefix(DecCall(strlit name) One(strlit "alloc")[panLang.Const(n2w n)](Seq(dynamic_clear(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t site args hdr M H Fit (hp & Hp & Low & Hi) E C.
destruct(builder_after_literal_alloc s t (strlit name) _ n hp site args M Hp Hi ltac:(lia) E C)
as(b & At & Run & Mb & L & Mem & G & Space & Lim).
assert(Hb:has_word b(strlit "h")hdr)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:has_word b(strlit name)hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Run C eq_refl)as(z & Clear & Tail).
destruct(dynamic_clear_range b z (loc name)(panLang.Const(n2w n)) hp n (proj1 Mb) K eq_refl Small ltac:(pose proof(w2n_lt(heap_next hp(n2w n)));lia) Clear)as(Lz & Gz & Same).
assert(Credit:allocated_through(w2n hdr)(globals z))by(exists(heap_next hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z t site args hdr (mapped_preserved _ _ _ _ Clear Mb) ltac:(unfold has_word;rewrite Lz;exact Hb) Fit Credit Tail C)as(u & Site & End & Hz & Cz & Keep).
exists u;split;[eapply reached_trans;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell (or_introl Enough)),Mem;reflexivity.
Qed.
Theorem metadata_before_builder_length:builder_length_prefix limit_store_tail.
Proof.
unfold limit_store_tail,Qz3b0.copy_tail;cbn[marked_tail prefix_target payload_header_body function_body guestFn_payload_header body].
repeat first[exact builder_length_done|eapply builder_length_store;[reflexivity|vm_compute;reflexivity|]|apply builder_length_decl;[discriminate|]|
apply builder_length_zero_alloc;[discriminate|vm_compute;reflexivity|]|apply builder_length_alloc;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qz1061.

Module Qz1062.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1060 Qzb4c Qz1061 Qza21 Qza26 Qz1e2 Qz105b Qz102a Qz2c0 Qzb66 Qz2ef.
Lemma builder_binding_step {F} k sh name xs tail(s caller:state 64 F)site args:
name<>strlit "build_mpt_indexed" ->lreach(DecCall k sh name xs tail)s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists b ls rt val fin,entry_call s name xs b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),fin) /\
shape_of val=sh /\let u:=set_var k val(set_locals(locals s)fin)in reached(DecCall k sh name xs tail)s tail u /\lreach tail u site caller.
Proof.
intros Diff R C;destruct(lreach_first _ _ _ _ R)as[(-> & _)|(p & u & E & Rest)].
{ destruct C as[Bad _];congruence. }
assert(At:reached(DecCall k sh name xs tail)s p u)by(eapply reached_child;[apply reached_root|apply lchild_child,E]).
inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|auto]]].
Qed.
Theorem header_transaction_words {F}(s caller:state 64 F) q args hdr si pl st pad:
mapped s ->has_word s(strlit "si")si ->memory s si=panSem.Word pl ->heap_ptr_at s hdr ->8<=w2n hdr ->
w2n hdr<=w2n heap_limit ->sponge_block_table s hdr ->keccak_scratch_layout s st pad sponge_frontier ->
lreach payload_header_body s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists pre,reached payload_header_body s indexed_transactions pre /\lreach indexed_transactions pre q caller /\mapped pre /\
has_word pre(strlit "pl")pl /\allocated_through(w2n hdr)(globals pre) /\sponge_block_table pre hdr /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(header_metadata_before_builder s caller q args hdr si pl st pad M Si Obj Ptr Low Cap Table Layout Path C)
as(m & ToM & Rest & Mm & H & P & Floor & Tm & Old).
destruct(metadata_before_builder_length F m caller q args hdr Mm H
ltac:(change(w2n hdr+248<=18446744073709551616);change(w2n hdr<=2952790016)in Cap;lia) Floor Rest C)
as(en & ToEn & Ren & Hen & (base & Hb & Below & Fit) & Kept).
pose proof(path_mapped _ _ _ _ Mm ToEn)as Me.
rewrite header_size_call in Ren.
destruct(builder_binding_step _ _ (strlit "block_rlp_length") _ _ _ _ _ _ ltac:(discriminate) Ren C)
as(body0 & ls & rt & val & fin & (vs & A & Look & _) & Run & Shape & ToGuard & Guard).
assert(Fn:FLOOKUP guest_table(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(function_body guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn Look)as ->.
lazymatch type of Run with evaluate(_,?st0)=_=>destruct(block_rlp_length_frame st0 fin base _ Me Hb Fit Run)as(Hf & Same)end.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Guard C eq_refl)as(pre & Pass & Sub).
apply if_raise_none in Pass as Eq;subst pre.
lazymatch type of Sub with lreach _ ?u _ _=>set(pre:=u)in * end.
assert(Step:reached (Seq reject_size indexed_transactions) pre indexed_transactions pre).
{ destruct(reached_call_after_sequence _ _ _ _ _ _ _ Guard C eq_refl)as(z & Passed & _).
pose proof(if_raise_none _ _ _ _ _ Passed)as ->;eapply reached_child;[apply reached_root|apply seq_right_run,Passed]. }
assert(At:reached payload_header_body s indexed_transactions pre).
{ eapply reached_trans;[exact ToM|];eapply reached_trans;[exact ToEn|];rewrite header_size_call.
eapply reached_trans;[exact ToGuard|exact Step]. }
pose proof(path_mapped _ _ _ _ M At)as Mp.
assert(W:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a).
{ intros a Bot Top;change(memory fin a=memory s a);rewrite Same by lia;change(memory en a=memory s a);rewrite Kept,Old by lia;reflexivity. }
exists pre;refine(conj At(conj Sub(conj Mp(conj (header_trie_payload_slot s pre si pl M Si Obj At)(conj _ (conj _ W)))))).
- exists base;exact(conj Hf(conj Below Fit)).
- apply(sponge_block_table_frame s pre hdr hdr Table (N.le_refl _));[|rewrite(proj2 M),(proj2 Mp);reflexivity|exact W].
assert(Key:keeps_key(strlit "bs")after_init_name payload_header_body=true)by(vm_compute;reflexivity).
exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ pre (proj1 M) Key At)).
Qed.
End Qz1062.

Module Qz1063.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1060 Qzb4c Qz1061 Qza21 Qza26 Qz1e2 Qz105b Qz102a Qz2c0 Qzb66 Qz2ef.
Import Qz1062 Qza2a Qz1038 Qz105a Qzba4 Qzb67 Qzba5 Qz96 Qz6a7 Qz12c.
Import extra.
Local Example transaction_args_unique:
allcalls(strlit "build_mpt_indexed")after_header_trie=[ [Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")] ].
Proof. vm_compute;reflexivity. Qed.
Lemma first_transaction_caller {F}(pre caller:state 64 F)site:
lreach indexed_transactions pre site caller ->calls_here site(strlit "build_mpt_indexed")header_trie_args ->caller=pre.
Proof.
intros R C;change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie)pre site caller)in R;destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Left|(u & _ & Tail)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & E)|(p & s & Edge & _)];[exact E|inversion Edge].
- pose proof(allcalls_reach _ _ _ _ _ _ Tail C)as In;rewrite transaction_args_unique in In;destruct In as[Impossible|[]];discriminate.
Qed.
Theorem header_transaction_arguments {F}(start en caller:state 64 F)site hdr si pl st pad arr n ls:
mapped en ->has_word en(strlit "si")si ->memory en si=panSem.Word pl ->heap_ptr_at en hdr ->
w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->keccak_scratch_layout en st pad sponge_frontier ->
w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->indexed_descriptor_values en arr hdr n ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")header_trie_args ->
entry_call caller(strlit "build_mpt_indexed")header_trie_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller header_trie_args.
Proof.
intros M Si Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site (vs & Args & Look & Tick).
destruct(header_transaction_words en caller site header_trie_args hdr si pl st pad M Si Obj Ptr ltac:(lia) Cap Table Layout Lex Site)
as(pre & To & Sub & Mp & Pl & (mark & Hp & Grow & Limit) & T & Keep).
pose proof(first_transaction_caller pre caller site Sub Site)as ->.
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len Grow Range)Nz))). }
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(header_load(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(header_load(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(scalar_load_word _ _ _ X)as(wx & ->);destruct(scalar_load_word _ _ _ Y)as(wy & ->).
destruct(local_field_pointer _ _ _ _ X)as(px & Px & Ax);destruct(local_field_pointer _ _ _ _ Y)as(py & Py & Ay).
unfold has_word in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold gas_cell in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as <-;injection Ay as <-.
destruct(eval pre(Var Local(strlit "txr")))as[out|]eqn:O;[|discriminate].
exists hdr,mark,arr,n,out;split;[unfold header_trie_args;cbn[extra.OPT_MMAP];rewrite X,Y,O;reflexivity|].
split;[exact Hp|split;[exact Bound|split;[lia|split;[exact Vpre|split;[intro J;exact(proj2(Ord J))|auto]]]]].
Qed.
End Qz1063.

Module Qz1064.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc81 Qzc7f Qza37 Qzc82 Qz9b0 Qz9af Qz9b1 Qz1e3 Qz1d0 Qz1dd Qz30f Qz248 Qz342 Qz15 Qz9f9 Qz8e Qza2 Qza1 Qzd Qzf Qzb Qz2c0 Qz459 Qz2fc Qz12c Qz1d4 Qz9fa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz351 Qzd55.
Lemma route_after_seq {F} p q ds (s h:state 64 F) target:
follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->
exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b & u & D & E & Rest) Diff;injection D as <-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds (s h:state 64 F) target:
follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->
exists v,eval s e=Some v /\follows_route ds p(set_var k v s)target h.
Proof. intros(b & u & D & E & Rest);injection D as <-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->follows_route header_scan_route initialized_attempt_tail s header_binding h ->
positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan,header_scan_route in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1 & Skip & P1);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v & Read & P2).
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v & ReadN & P3).
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v & [= <-] & P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in * end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid & Scan & Suffix).
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last & End & [_ Eq]);rewrite evaluate_eqn in End;injection End as <-;subst h.
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import SourceSemantics.
Import Qzc7e Qz9fb Qza02 Qz45e Qz1a0 Qz9b Qzba4 Qzb67 Qzba5 Qzc80 Qz26 Qzbe5.
Theorem initialized_header_binding_descriptors input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start header_binding h ->
exists hdr si pl arr n,
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(header_binding_scan_data st h pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qz1064.

Module Qz1065.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1060 Qzb4c Qz1061 Qza21 Qza26 Qz1e2 Qz105b Qz102a Qz2c0 Qzb66 Qz2ef.
Import Qz1062 Qza2a Qz1038 Qz105a Qzba4 Qzb67 Qzba5 Qz96 Qz6a7 Qz12c.
Import extra.
Import SourceSemantics.
Import Qz1063 Qz1064 Qza20 Qz310 Qz248 Qz9f9 Qz342 Qz1dd Qz15 Qz26 Qz45f Qza0.
Local Definition header_fn(f:funname):=bool_decide(f=strlit "payload_header").
Local Definition header_call_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>header_fn f|_=>false end.
Local Example header_origins:
forallb(declaration_origin header_entry_mark header_fn)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent header_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent header_entry_mark(fun _=>false))(fun _=>true)Qz15.entry_call=true /\
guest_sites header_call_site Qz15.entry_call=[header_binding].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma payload_header_binding_entry {F}(start en:state 64 F):
code start=guest_table ->reached Qz15.entry_call start payload_header_body en ->
exists h ls rt,reached Qz15.entry_call start header_binding h /\
Qz1d0.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body ls rt /\en=set_locals ls(dec_clock h).
Proof.
intros C At;destruct header_origins as(D & Ps & X & Sites).
destruct(reached_incoming header_entry_mark(fun _=>false)header_fn D Ps _ start en _ C X eq_refl At eq_refl)
as(p & h & R & Edge & [Bad|(f & args & ls & rt & Name & Call & Enter & Eq)]);[discriminate|].
unfold header_fn in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:header_call_site p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(reached_selected header_call_site _ _ _ _ C R Mark)as Hit;rewrite Sites in Hit;destruct Hit as[<-|[]].
change(strlit "payload_header"=strlit "payload_header" /\[Var Local(strlit "si")]=args)in Call.
destruct Call as[_ <-];exists h,ls,rt;auto.
Qed.
Local Opaque guestAst.
Theorem initialized_header_transaction_inputs input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")header_trie_args ->
Qz1d0.entry_call caller(strlit "build_mpt_indexed")header_trie_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller header_trie_args.
Proof.
intros D start At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(payload_header_scratch_layout start en M (declaration_base _ _ _ D) At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
eapply(header_transaction_arguments start _ caller site hdr si pl sponge_state_address sponge_pad_address arr n ls);
first[exact Me|reflexivity|exact Obj|exact Ptr|exact Cap|exact Table|exact Layout|exact Low|exact Room|exact Arr|exact Count|exact Bound|exact Ord|exact Size|exact Values|exact Lex|exact Site|exact Enter].
Qed.
End Qz1065.

Module Qz1066.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1060 Qzb4c Qz1061 Qza21 Qza26 Qz1e2 Qz105b Qz102a Qz2c0 Qzb66 Qz2ef.
Import Qz1062 Qza2a Qz1038 Qz105a Qzba4 Qzb67 Qzba5 Qz96 Qz6a7 Qz12c.
Import extra.
Import SourceSemantics.
Import Qz1063 Qz1064 Qza20 Qz310 Qz248 Qz9f9 Qz342 Qz1dd Qz15 Qz26 Qz45f Qza0.
Import lemmas.
Import Qzb31 Qzba6 Qzb3d Qzb5f Qzba7 Qzb33 Qz8e Qz5cd Qz1dd Qzc7 Qzb9f Qzb30 Qz1033.
Local Opaque evaluate guest_table guestAst.
Definition withdrawal_args:list(exp 64):=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")].
Theorem header_withdrawal_arguments {F}(start s caller:state 64 F)site hdr n ls:
mapped s ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
lreach after_header_trie s site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz1d0.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller withdrawal_args.
Proof.
intros M (base & Hb & Before & Cap) Table Count Bound Path Here (vs & Args & Look & Tick).
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & V & Rest)];[contradiction|].
change(eval s(header_load(strlit "pl")56)=Some v)in V.
rewrite Count in V;injection V as <-.
set(en:=set_var(strlit "nwd")(ValWord(n2w n))s)in *.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Rest Here eq_refl)as(u & Alloc & Tail).
assert(N:has_word en(strlit "nwd")(n2w n))by reflexivity.
destruct(withdrawal_array_allocated en u base (n2w n) (proj1 M) Hb N Alloc)as(Gu & Lu & Mem & Limit & Room).
set(hp:=heap_next base((n2w n*n2w 16)+n2w 16)%w)in *.
specialize(Room Cap);rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by
(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(i & [= <-] & Phase)];[contradiction|].
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
change(lreach(Seq withdrawals_loop withdrawal_builder_tail)head site caller)in Phase.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Phase Here eq_refl)as(b & Loop & B).
assert(Array:FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_ptr_at head hp)by(unfold head,heap_ptr_at;cbn[set_var set_locals globals];rewrite Gu,!FLOOKUP_UPDATE;reflexivity).
assert(Nn:has_word head(strlit "nwd")(n2w n))by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N).
assert(Mh:mapped head)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(Prefix:withdrawal_prefix head base n 0(w2n hp))by(intros j J;lia).
destruct(withdrawal_loop_descriptors head b base hp 0 n Mh Hp Limit ltac:(lia) Array eq_refl Nn ltac:(lia) Bound Prefix Loop)
as(top & Ht & TRange & Filled & Keys & Older).
change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args)after_withdrawal_trie)b site caller)in B.
destruct(lreach_seq _ _ _ _ _ B)as[(-> & _)|[At|(z & _ & Suffix)]];[contradiction| |exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Suffix Here))].
destruct(lreach_first _ _ _ _ At)as[(_ & ->)|(p & st & Edge & _)];[|inversion Edge].
assert(Arr:FLOOKUP(globals b)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite Keys by discriminate;exact Array).
assert(Num:has_word b(strlit "nwd")(n2w n))by(unfold has_word;rewrite(framed_sound(strlit "nwd")withdrawals_loop eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Tab:sponge_block_table b hdr).
{ apply(sponge_block_table_frame s b hdr hdr Table(N.le_refl _)).
- rewrite Keys by discriminate;change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- rewrite(proj2(mapped_preserved _ _ _ _ Loop Mh)),(proj2 M);reflexivity.
- intros a Bot Fit;rewrite Older by lia;change(memory u a=memory s a);rewrite Mem;reflexivity. }
unfold withdrawal_args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Num in Args.
destruct(FLOOKUP(locals b)(strlit "wr"))as[out|]eqn:Out;[|discriminate].
exists hdr,top,base,n,out;split;[unfold withdrawal_args;cbn[extra.OPT_MMAP eval];rewrite Arr,Num,Out;reflexivity|].
split;[exact Ht|split;[exact Bound|split;[lia|split;[|split;[intro J;left;exact Before|split;[lia|split;[lia|exact Tab]]]]]]].
apply(withdrawal_descriptor_values b base top n Filled);[destruct Table as(bs & tab & _ & _ & Bot & Gap & Fit & _);lia|lia].
Qed.
End Qz1066.

Module Qz1067.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc81 Qzc7f Qza37 Qzc82 Qz9b0 Qz9af Qz9b1 Qz1e3 Qz1d0 Qz1dd Qz30f Qz248 Qz342 Qz15 Qz9f9 Qz8e Qza2 Qza1 Qzd Qzf Qzb Qz2c0 Qz459 Qz2fc Qz12c Qz1d4 Qz9fa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz351 Qzd55.
Import SourceSemantics.
Import Qzc7e Qz9fb Qza02 Qz45e Qz1a0 Qz9b Qzba4 Qzb67 Qzba5 Qzc80 Qz26 Qzbe5.
Import Qz1064 Qzd46 Qzd43 Qz96 Qzd48.
Import Qzd44.
Theorem initialized_header_withdrawal_workspace_pair input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start header_binding h ->heap_ptr_at h hdr ->has_word h(strlit "si")si ->memory h si=Word pl ->
digit_workspace_before start si /\ w2n si+96<=w2n pl /\ exists rows count,remembered_pair h(pl+n2w 48)%w rows count /\w2n count<=2^32 /\
w2n sponge_frontier<=w2n(pl+n2w 48)%w /\w2n(pl+n2w 48)%w+16<=w2n hdr /\descriptor_order start hdr(pl+n2w 48)%w.
Proof.
intros D start Site Ptr Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Site)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(_ & Mem & G & _ & _ & Loc).
unfold has_word in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & _).
unfold has_word in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
unfold heap_ptr_at in Ptr;rewrite G,Hp in Ptr;injection Ptr as <-.
assert(F:w2n(p+n2w 48)%w=w2n p+48)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
split;[exact Digit|split;[exact W|]];exists rows,cnt;split.
- unfold remembered_pair;rewrite Mem;split;[exact R|rewrite <-WORD_ADD_ASSOC,word_add_n2w;exact N].
- split;[change(2^32)with 4294967296;change(w2n hp<=2952790016)in Limit;lia|].
rewrite F;split;[lia|split;[lia|right;intros x Hx;unfold start in Hx;rewrite Key in Hx;injection Hx as <-;rewrite F;lia]].
Qed.

Theorem initialized_header_withdrawal_pair input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start header_binding h ->heap_ptr_at h hdr ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists rows count,remembered_pair h(pl+n2w 48)%w rows count /\w2n count<=2^32 /\
w2n sponge_frontier<=w2n(pl+n2w 48)%w /\w2n(pl+n2w 48)%w+16<=w2n hdr /\descriptor_order start hdr(pl+n2w 48)%w.
Proof. intros D start Site Ptr Si Obj;exact(proj2(proj2(initialized_header_withdrawal_workspace_pair input ctxt s0 k h hdr si pl D Site Ptr Si Obj))). Qed.
End Qz1067.

Module Qz1068.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1060 Qzb4c Qz1061 Qza21 Qza26 Qz1e2 Qz105b Qz102a Qz2c0 Qzb66 Qz2ef.
Import Qzb2d Qzb4a Qzb2f Qzb2e Qz1d1 Qzb4e Qzb0 Qz1033 Qz633 Qz5d6 Qz306 Qz5d7 Qz248 Qza1f.
Definition literal32(sh:shape)(args:list(exp 64)):bool:=match sh,args with One,[panLang.Const z]=>bool_decide(z=n2w 32)|_,_=>false end.
Lemma literal32_sound sh args:literal32 sh args=true ->sh=One /\args=[panLang.Const(n2w 32)].
Proof.
destruct sh,args as[|a rest];try discriminate;destruct a;try discriminate;destruct rest;try discriminate.
intro E;apply bool_decide_spec in E;subst;auto.
Qed.
Fixpoint reaches_alloc32 (mark:prog 64->bool) key (p:prog 64):bool:=
if mark p then false else match p with
|Dec _ _ _ q|Seq _ q=>reaches_alloc32 mark key q
|DecCall k sh f args q=>if (bool_decide(k=key /\f=strlit "alloc") &&literal32 sh args)%bool
then byte_spine_slot mark key q else reaches_alloc32 mark key q
|_=>false end.
Lemma allocated_slot_on_path {F} mark target(pre:state 64 F) p s root(start:state 64 F) key low:
caller_path mark target pre p s ->reaches_alloc32 mark key p=true ->
reached root start p s ->mapped start ->
(forall q t,reached root start (DecCall key One(strlit "alloc")[panLang.Const(n2w 32)]q)t ->allocated_through low(globals t)) ->
exists dst,has_word pre key dst /\low<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros Path;induction Path;intros Test At M Floor;cbn[reaches_alloc32]in Test.
- destruct target;cbn[reaches_alloc32]in Test;rewrite H in Test;discriminate.
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply seq_right_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;destruct(_ && _)%bool eqn:B in Test.
+ apply andb_true_iff in B as(Name & Lit);apply bool_decide_spec in Name;destruct Name as(-> & ->);apply literal32_sound in Lit as(-> & ->).
destruct(Floor q s At)as(dst & Hp & Low & Cap).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(entry_locals s _ _ pc ls rt _ _ _ [ValWord(n2w 32)] (proj1 Ms) alloc_lookup_fields H0 eq_refl)as(-> & ->).
lazymatch type of H1 with evaluate(_,?en)=_=>destruct(heap_alloc_return en mid (n2w 32) v (proj1 Ms) eq_refl H1)
as(ptr & Ptr & Room & Limit & -> & Mem & G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
exists dst;split;[unfold has_word;rewrite(byte_spine_slot_sound _ _ _ _ _ _ Path Test);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
specialize(Room Cap);change(w2n dst+32<=w2n(heap_next dst(n2w 32)))in Room;lia.
+ eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact M|exact Floor].
Qed.
Lemma header_tx_buffer_on_partial_run {F}(en pre:state 64 F)hdr:
mapped en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->reached payload_header_body en Qzb4c.indexed_transactions pre ->
exists dst,has_word pre(strlit "txr")dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M Hp Cap Site;destruct header_trie_single_site as(Closed & Spine).
pose proof(spine_caller_path at_tx_trie header_trie_leaf Closed payload_header_body Spine en pre _ (proj1 M) Site eq_refl)as Path.
assert(Test:reaches_alloc32 at_tx_trie(strlit "txr")payload_header_body=true)by(vm_compute;reflexivity).
apply(allocated_slot_on_path _ _ _ _ _ _ en _ _ Path Test (reached_root _ _) M).
intros q t At;destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body en (w2n hdr) (proj1 M) _ tx_root_binding (proj2(proj2 tx_root_steps)) Marks Pure _ _ t At eq_refl).
- intros p y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj Hp(conj(N.le_refl _)Cap)).
Qed.
End Qz1068.

Module Qz1069.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1060 Qzb4c Qz1061 Qza21 Qza26 Qz1e2 Qz105b Qz102a Qz2c0 Qzb66 Qz2ef.
Import Qz1062 Qza2a Qz1038 Qz105a Qzba4 Qzb67 Qzba5 Qz96 Qz6a7 Qz12c.
Import extra.
Import SourceSemantics.
Import Qz1063 Qz1064 Qza20 Qz310 Qz248 Qz9f9 Qz342 Qz1dd Qz15 Qz26 Qz45f Qza0.
Import Qzd50 Qzd4f Qzd48 Qzbe4 Qzb9e Qzb2c Qza2a Qz1ee Qz7d9 Qz11 Qza4d Qzb2b Qz104d Qzba7 Qz1068 Qz7ca Qza1 Qz9c9 Qzc7.
Local Opaque evaluate guest_table guestAst.
Theorem transaction_call_keeps_pair input ctxt s0 k pre b hdr dst arr (n:N) mark lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start indexed_transactions pre ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args,pre)=(None,b) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->
heap_ptr_at pre mark ->eval pre(header_load(strlit "pl")32)=Some(ValWord arr) ->eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->descriptor_order start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values pre arr mark n ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair pre slot first second ->lower<=clock b ->
allocated_through(w2n hdr)(globals b) /\locals b=locals pre /\sponge_block_table b hdr /\remembered_pair b slot first second.
Proof.
intros D start At Call Floor Table Dest Low Fit Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair Time;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
split;[exact(indexed_call_heap_floor pre b header_trie_args (w2n hdr) C Floor Call)|].
split;[exact(discard_call_locals _ _ _ _ Call)|].
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|exact(seq_left_run (panLang.Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie pre)]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:indexed_descriptor_call entry mark arr n).
{ split;[exact Hp|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(typed_returning_indexed_builder_table input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved (validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order) Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(indexed_builder_keeps_pair input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qz1069.

Module Qz106a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1060 Qzb4c Qz1061 Qza21 Qza26 Qz1e2 Qz105b Qz102a Qz2c0 Qzb66 Qz2ef.
Import Qz1062 Qza2a Qz1038 Qz105a Qzba4 Qzb67 Qzba5 Qz96 Qz6a7 Qz12c.
Import extra.
Import SourceSemantics.
Import Qz1063 Qz1064 Qza20 Qz310 Qz248 Qz9f9 Qz342 Qz1dd Qz15 Qz26 Qz45f Qza0.
Import lemmas.
Import Qz1066 Qz1067 Qz1069 Qz1068 Qz1065 Qzd48 Qz87a Qz87e Qz7ca Qzc7 Qz9c9 Qz1033.
Local Opaque evaluate guest_table guestAst.
Import Qz1038.
Theorem header_withdrawal_count_and_arguments input ctxt s0 k en caller site hdr si pl arr n rows count ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz15.entry_call start payload_header_body en ->
heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->has_word en(strlit "si")si ->memory en si=panSem.Word pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->indexed_descriptor_values en arr hdr n ->
remembered_pair en(pl+n2w 48)%w rows count ->w2n count<=2^32 ->w2n sponge_frontier<=w2n(pl+n2w 48)%w ->
w2n(pl+n2w 48)%w+16<=w2n hdr ->descriptor_order start hdr(pl+n2w 48)%w ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz1d0.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
has_word caller(strlit "nwd")count /\ builder_argument_bounds start caller withdrawal_args.
Proof.
intros D start Sites ToEn Hp Cap Tbl Si Obj Bot Room Arr Num Bound Ord Size Values Pair CountBound Front Fit Order R Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M ToEn)as Me;pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
destruct(header_transaction_words en caller site withdrawal_args hdr si pl _ _ Me Si Obj Hp ltac:(lia) Cap Tbl
(payload_header_scratch_layout start en M Base ToEn) R Here)
as(pre & To & Sub & Mp & Pl & (mark & Hm & Grow & Limit) & T & Keep).
destruct(header_tx_buffer_on_partial_run en pre hdr Me Hp Cap To)as(dst & Dest & Low & End).
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie)pre site caller)in Sub.
destruct(lreach_seq _ _ _ _ _ Sub)as[(-> & _)|[Left|(post & Call & Tail)]];[contradiction| |].
{ destruct(lreach_first _ _ _ _ Left)as[(-> & _)|(p & st & Edge & _)];[destruct Here as[_ Bad];discriminate|inversion Edge]. }
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Num|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(L & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len Grow Range)Nz))). }
assert(P:remembered_pair pre(pl+n2w 48)%w rows count).
{ destruct Pair as[P1 P2];split;[rewrite Keep;[exact P1|exact Front|lia]|rewrite Keep;[exact P2|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]]. }
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & bindings & rt & val & mid & Args & _).
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(header_load(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(header_load(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(scalar_load_word _ _ _ X)as(wx & ->);destruct(scalar_load_word _ _ _ Y)as(wy & ->).
destruct(local_field_pointer _ _ _ _ X)as(px & Px & Ax);destruct(local_field_pointer _ _ _ _ Y)as(py & Py & Ay).
unfold has_word in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold gas_cell in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as <-;injection Ay as <-.
destruct(transaction_call_keeps_pair input ctxt s0 k pre post hdr dst arr n mark 0 (pl+n2w 48)%w rows count D
(reached_trans _ _ _ _ _ _ ToEn To) Call ltac:(exists mark;auto) T Dest Low End Hm X Y (fun J=>proj2(Ord J)) Bound ltac:(lia) Vpre Prior Saved Order Front Fit P (N.le_0_l _))
as(Floor & Loc & Tp & [_ Cnt]).
assert(Seen:eval post(header_load(strlit "pl")56)=Some(ValWord count)).
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(w & Read & _)];[contradiction|].
change(eval post(header_load(strlit "pl")56)=Some w)in Read.
destruct(scalar_load_word _ _ _ Read)as(sw & ->);destruct(local_field_pointer _ _ _ _ Read)as(p & Pp & Cell).
unfold has_word in Pp;rewrite Loc,Pl in Pp;injection Pp as <-.
unfold gas_cell in Cell;rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cnt;change(memory post(pl+n2w 56)%w=panSem.Word count)in Cnt;rewrite Cnt in Cell;injection Cell as <-;exact Read. }
split.
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(v & V & Rest)];[contradiction|].
change(eval post(header_load(strlit "pl")56)=Some v)in V;rewrite Seen in V;injection V as <-.
unfold has_word;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(lreach_lkeep (strlit "nwd") body st site caller eq_refl Rest) end;reflexivity. }
apply(header_withdrawal_arguments start post caller site hdr (w2n count) ls (mapped_preserved _ _ _ _ Call Mp) Floor Tp);try assumption.
rewrite n2w_w2n;exact Seen.
Qed.
End Qz106a.

Module Qz106b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz105d Qz105f Qz105c Qza17 Qza18 Qza1d Qz3b0 Qz428 Qz2bf Qz45e Qz8e Qz1e Qzd Qzf Qzb Qz1d0 Qz30f Qz1029 Qz1e3 Qz1a0 Qz9b Qza1f Qza02 Qz432 Qz257 Qz9fa Qz9af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1060 Qzb4c Qz1061 Qza21 Qza26 Qz1e2 Qz105b Qz102a Qz2c0 Qzb66 Qz2ef.
Import Qz1062 Qza2a Qz1038 Qz105a Qzba4 Qzb67 Qzba5 Qz96 Qz6a7 Qz12c.
Import extra.
Import SourceSemantics.
Import Qz1063 Qz1064 Qza20 Qz310 Qz248 Qz9f9 Qz342 Qz1dd Qz15 Qz26 Qz45f Qza0.
Import Qz1065 Qz1066 Qz106a Qz1067 Qz87e Qz104d.
Local Opaque guestAst.
Import Qzd48 Qzc8c Qzd44 Qzd54 Qz87a Qz7ca Qzc7.
Import lemmas.
Theorem initialized_header_withdrawal_count input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz15.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz1d0.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
(exists si pl count (hdr:word 64),has_word en(strlit "si")si /\memory en si=Word pl /\memory en(pl+n2w 56)%w=Word count /\
has_word caller(strlit "nwd")count /\w2n count<=2^32 /\w2n sponge_frontier<=w2n(pl+n2w 56)%w /\
w2n(pl+n2w 56)%w+8<=w2n hdr /\digit_workspace_before start(pl+n2w 56)%w /\
(forall rv fin,evaluate(payload_header_body,en)=(Some(panSem.Return rv),fin) ->allocated_through(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word count)) /\builder_argument_bounds start caller withdrawal_args.
Proof.
intros D start Sites At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(payload_header_scratch_layout start en M (declaration_base _ _ _ D) At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(initialized_header_withdrawal_workspace_pair input ctxt s0 k h hdr si pl D To Ptr Si Obj)
as(Digit & Gap & rows & count & Pair & CountBound & Front & Fit & Order).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
destruct(header_withdrawal_count_and_arguments input ctxt s0 k _ caller site hdr si pl arr n rows count ls D Sites At
Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair CountBound Front Fit Order Lex Site Enter)as(Num & Bounds).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
assert(Eq56:((pl+n2w 48)+n2w 8)%w=(pl+n2w 56)%w)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
split;[|exact Bounds];exists si,pl,count,hdr;split;[reflexivity|split;[exact Obj|split;[rewrite <-Eq56;exact(proj2 Pair)|]]].
split;[exact Num|split;[exact CountBound|split]].
- rewrite <-Eq56,frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
- assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
pose proof Fit as Numeric;rewrite Off48 in Numeric.
assert(Slot:w2n(pl+n2w 56)%w=w2n pl+56)by(apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
split;[rewrite Slot;lia|split].
+ intros ws W;specialize(Digit ws W);rewrite Slot;lia.
+ intros rv fin Whole;split.
* eapply returning_payload_header_floor;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Whole].
* rewrite <-Eq56.
exact(proj2(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n rv 0 (pl+n2w 48)%w rows count D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair Front Fit Order Prior Saved Whole (N.le_0_l _))).
Qed.
Theorem initialized_header_withdrawal_inputs input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz15.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz1d0.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller withdrawal_args.
Proof.
intros D start Sites At Lex Here Enter;exact(proj2(initialized_header_withdrawal_count input ctxt s0 k en caller site ls D Sites At Lex Here Enter)).
Qed.
End Qz106b.

Module Qz106c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1049 Qz104a Qz104c Qzb9c Qzb9a Qzba5 Qzb67 Qz1a0 Qz9b Qza02 Qz15 Qz1029 Qz1d0 Qz30f Qz1dd Qzd Qzf Qzb Qz45f Qz26 Qz7ca Qza0 Qz1046 Qz102a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F) key dst ls h:
code s=guest_table ->
Qz1d0.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](function_body guestFn_mpt_root)ls One ->
has_word(set_locals ls(dec_clock s))(strlit "m")h ->has_word s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(entry_locals s _ _ _ _ _ _ _ _ [v;out] C (proj2(proj2 wrapper_decls)) Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold has_word in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Import Qz1059 Qz1058 Qz105a Qz106b Qz1065 Qz1066 Qz104d Qz3b0 Qz87a Qz87e Qz1e.
Definition execution_index_entries {F}(start:state 64 F):=forall en site caller args ls,
reached Qz15.entry_call start(function_body guestFn_execute_block)en ->lreach(function_body guestFn_execute_block)en site caller ->
calls_here site(strlit "build_mpt_indexed")args ->Qz1d0.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
In args execute_builder_args ->execution_index_inputs start(set_locals ls(dec_clock caller)).
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->separated_index_rows start ->execution_index_entries start ->
reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
exists mark,has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_builder_owner start entry (proj1 M) At)as(body0 & u & q & c & xs & ls & To & Lex & Here & Enter & Eq & Cases).
destruct Cases as[(-> & Args)|(-> & A)].
- assert(Facts:builder_argument_bounds start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(initialized_header_transaction_inputs input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(initialized_header_withdrawal_inputs input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(builder_input_from_arguments start c xs ls (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Lex) Enter Facts)as F.
rewrite <-Eq in F;destruct F as(hdr & mark & arr & n & Fields & Order & Low & Cap & Table).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exists mark;exact(indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table (N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite <-Eq in F.
destruct F as(mark & arr & n & Fields & Order & Cap);exists mark.
exact(execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem mixed_fill_layout_cases input ctxt s0 k fill:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->separated_index_rows start ->execution_index_entries start ->
reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)fill ->
exists h node,has_word fill(strlit "node")node /\node<>n2w 0 /\
(typed_encoding_root fill h node \/exists en site caller args,
reached Qz15.entry_call start(function_body guestFn_compute_state_root)en /\
lreach(function_body guestFn_compute_state_root)en site caller /\calls_here site(strlit "mpt_root")args /\
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) /\
state_frame caller=state_frame fill /\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(fill_origin_layout start fill C Visit)as(root & h & node & Root & H & Dom & LoadNode & N & Nd & Frame & Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(reached_root_owner start root C Root)as(body & en & site & caller & args & ls & At & Path & Call & Enter & -> & Cases).
destruct Cases as[(-> & ->)|(-> & Cases)].
- left;apply Typed;destruct(reached_builder_root_handle input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark & Mark & Handle).
pose proof(lreach_code _ _ _ _ (path_code _ _ C _ _ At) Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold has_word in Bound;rewrite Mark in Bound;injection Bound as <-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _ (conj (eq_sym Frame) LoadNode))))).
pose proof(lreach_code _ _ _ _ (path_code _ _ C _ _ At) Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End Qz106c.

Module Qz106d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1045 Qz104d Qz104e Qz1042 Qz15 Qz1d0 Qz30f Qz1029 Qzd Qzf Qzb Qza0 Qz1e Qz45f Qz26 Qz87a Qz87e Qz7ca.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1049 Qz1051 Qz1052 Qz1053 Qz1055.
Import Qz1057 Qz106c Qz1058.
Theorem measured_walk_from_mixed_roots input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
separated_index_rows start ->execution_index_entries start ->
state_root_disjoint_pools start ->measured_finish_sites Qz15.entry_call start.
Proof.
intros D start Pairs Row Entries Witness.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Pairs))as[Prior Saved].
apply(measured_from_dv_roots start (proj1 M)).
{ intros fill At;destruct(reached_fill_setup start fill M Base Prior Saved At)as(Map & Arenas & _ & Layout).
exact(conj Map(conj Arenas Layout)). }
intros fill At.
destruct(mixed_fill_layout_cases input ctxt s0 k fill D Pairs Row Entries At)
as(h & node & Node & Non & [Typed|(en & site & caller & args & En & Path & Call & Args & Eq & Word)]).
- left;exists h,node;exact(conj Node Typed).
- right;right.
destruct(reached_fill_cache_misses start fill (proj1 M) At)as(root & handle & n & _ & _ & _ & _ & _ & N & _ & _ & Tag & _ & Miss & _ & Digest).
unfold has_word in N;rewrite Node in N;injection N as <-.
assert(Same:memory caller=memory fill)by exact(f_equal memory Eq).
destruct(Witness node h en site caller args En Path Call Args Word Non ltac:(now rewrite Same)
ltac:(now rewrite Same) ltac:(now rewrite Same))as(hp & live & kinds & Pool & In).
exists node,hp,live,kinds;exact(conj Node(conj Tag(conj(dv_pool_state_frame caller fill hp live kinds Eq Pool)In))).
Qed.

Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qz71c Qzd Qz11c Qz45f Qz26 Qz37a Qz87e Qz1e Qz11d Qz1d0 Qz139 Qz77f Qz751 Qzf Qze73 Qz8e2 Qz15 Qz0 Qz746 Qz73f.

Open Scope N_scope.

Import Qz1056.
Import Qz104d.
End Qz106d.

Module Qz106e.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import Qzbab Qzbb0 Qzb9d Qzb9c Qz926 Qz936 Qz8e3 Qzb.
Open Scope N_scope.
Local Opaque evaluate.
Theorem tracked_publish_full_index_handle `{pair_check : DescriptorPairCheck} {F}
(s t:state 64 F) h root ret arr n:
has_word s(strlit "m")h ->has_word s(strlit "root")root ->typed_returned_node s h root ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->
typed_root_handle t h /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(tracked_publish_typed_indexed_root s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply join_indexed_root_fields;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(pool_returned_root s h root)).
destruct Node as(hp & live & kinds & Pool & _ & In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End Qz106e.

Module Qz106f.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qza53 Qza2a Qza52 Qza02 Qz2ef Qz26 Qz15 Qz432 Qz45f Qz8a0 Qz8d2.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qza5a Qz9c9 Qzc7 Qz303 Qz1e2.
Import Qza5f Qza5d Qza51 Qz923 Qz926 Qz8e0 Qz22 Qzb1.
Local Opaque guestAst guest_table evaluate.
Import Qza7b Qza7a Qz7ca Qza60.

Import Qzbaa Qzbac Qzbae Qzb9d Qzb48 Qzb9c Qzba4 Qza5c Qz8d9 Qzb9e Qza52.
Import Qz1058 Qzbe3.
Local Opaque guestAst.
Definition separated_setter_effect `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,
reached Qz15.entry_call start setter_body s ->has_word s(strlit "m")h ->typed_root_handle s h ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->(indexed_value_range h ptr len /\len<>n2w 0) ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
typed_root_handle t h /\tracked_indexed_descriptor_values t arr h n.
Theorem separated_rows_via_setter input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
@separated_setter_effect positive_descriptor_check _ start ->separated_index_rows start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values (key & Key & Safe) Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
destruct(paths_at_set_call start row st h (n2w i) M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:Qz1d0.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz15.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path (path_code _ _(proj1 M)_ _ Seen) Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:has_word st(strlit "slice_arr")arr)by(unfold has_word;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:has_word st(strlit "i")(n2w i))by(unfold has_word;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key (n2w i)n (path_code _ _(proj1 M)_ _ Seen) Ix Key Safe Room Values
Typed Path)as(Fst & Vst & Gl).
destruct(after_startup_index_hash_order start row trie_row M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(indexed_setter_value st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
exact(Effect (set_locals ls(dec_clock st)) mid h arr n ptr len v Visit Hin (join_indexed_root_fields st h Owned Fst) Ptr Len Good Vst Room Ord Call).
Qed.
End Qz106f.

Module Qz1070.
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
Import Parameters.
Import Qzf Qz2c1 Qzb Qz89b Qzbab Qz45e Qz8e8 Qz925 Qz8e7 Qzb48 Qzb9d Qz509 Qz1d1 Qz1e Qzbe3 Qz106e Qzbb0 Qz1dd Qz8b6 Qz1d0 Qz99 Qz106f Qz8e9 Qzbb2 Qzbb3 Qz8b3 Qz8b4 Qz15 Qzbbf Qzb9c Qzbdf Qzb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition internal_index_insertion `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall (s t:state 64 F) h node vp vl arr count,
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
typed_root_handle s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Theorem separated_typed_setter_arm `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_update_arm s ->
has_word s(strlit "m")h ->has_word s(strlit "root")old ->memory s h=Word old ->encoded_index_paths s h ->typed_root_handle s h ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->indexed_value_range h ptr len ->len<>n2w 0 ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->internal_index_insertion start ->
evaluate(setter_update_arm,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec (w2n len) 0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite <-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_ & Lo & _);change(w2n sponge_frontier<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t))in Run;
assert(G:eval s guard=Some(ValWord(n2w 0))) end.
{ cbn [eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn [ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(take_false _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp & r & live & kinds & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _) & (_ & _ & Edges) & Stored & Member).
rewrite Cell in Stored;injection Stored as <-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[trie_block_tag]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem separated_descriptor_setter `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->internal_index_insertion start ->separated_setter_effect start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len (Valid & Nz) V Size (out & dst & O & D & OL & DL) E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(returning_binding_route _ _ _ _ _ _ _ _ E)as(en & last & Edge & Tail & ->).
pose proof(indexed_path_key_binding start s en h M B At H Own Edge)as(Hm & Data).
pose proof(setter_hash_above_sponge start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:key_workspace_end out<=w2n arr)by(unfold key_workspace_end;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields & Ven).
assert(Args:has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")len).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _(proj1 M)_ _ At) Edge) as(pc & ls & rt & val & z & _ & _ & ->).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge) as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & end_ & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail) as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read) as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(returning_sequence p q st end_ ret eq_refl Rest) as(before & Step & Store) end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _)) as Site.
assert(Data':encoded_index_paths(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv & o0 & d0 & root & sec & live & kinds & key & sz & Graph & Pair & More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:has_word (set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:has_word (set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE & LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in *.
assert(Args':has_word row(strlit "vptr")ptr /\has_word row(strlit "vlen")len)by(unfold row,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(separated_typed_setter_arm start row before h arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h (encoded_index_paths_valid row h Data') Fields) (proj1 Args') (proj2 Args') Valid Nz Ven Size Internal Step)as(r & Hafter & Rafter & Node & Vafter).
exact(tracked_publish_full_index_handle before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End Qz1070.

Module Qz1071.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1070 Qz106f Qz1058 Qzbe1 Qzbde Qzbab Qz1e Qz15 Qzf Qzb Qz26 Qz45f Qz30f Qza3a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem execution_internal_index_insertion `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):
internal_index_insertion start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(framed_tracked_typed_internal_insert_update false start s t h node vp vl arr count (n2w 0)
M B At H Old Own Cell Nz Tags Typed P L Range Values Room (N.le_0_l _) I
(framed_tracked_typed_extension_rows_closed false start h (n2w 0) arr count M B) Run).
Qed.

Theorem initialized_execution_index_rows input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
separated_index_rows(set_clock k s0).
Proof.
intros D;apply(separated_rows_via_setter input ctxt s0 k D).
apply separated_descriptor_setter.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
- exact(declaration_base _ _ _ D).
- apply execution_internal_index_insertion.
Qed.
End Qz1071.

Module Qz1072.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz257 Qz1d0 Qzf Qz9af Qz9f9 Qz3ce Qzb31.
Definition published_withdrawals_key:=strlit "wd_rlp_slices".
Local Definition after_publication f:=after_init_name f && negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:
forallb(entry_ok published_withdrawals_key after_publication)(functions guestAst)=true /\
keeps_key published_withdrawals_key after_publication withdrawal_builder_tail=true /\
keeps_key published_withdrawals_key after_publication (binding_continuation header_binding)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem execution_withdrawal_pointer {F}(header last resumed caller:state 64 F) r site:
code header=guest_table -> code resumed=guest_table ->
evaluate(withdrawal_builder_tail,header)=(r,last) ->
FLOOKUP(globals resumed)published_withdrawals_key=FLOOKUP(globals last)published_withdrawals_key ->
reached(binding_continuation header_binding)resumed site caller ->
FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals header)published_withdrawals_key.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed & Tail & Cont).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(run_keeps_key _ _ Closed (_,header) C Tail _ _ Run).
Qed.
End Qz1072.

Module Qz1073.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d0 Qz9b0 Qzd55 Qz342 Qz9f9 Qzf Qz15 Qz2c1 Qz248 Qz1072 Qzc99 Qz2ef Qz1e2 Qza16 Qz3b0 Qz1dd Qza15 Qz459.
Local Definition at_execute(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:
guest_sites header_bind_mark Qz15.entry_call=[header_binding] /\
forallb(cut_entry header_bind_mark at_execute (fun _=>true))(functions guestAst)=true /\
before_cut header_bind_mark at_execute (fun _=>true) Qz15.entry_call=true /\
before_cut header_bind_mark at_execute (fun _=>true) exec_call=false /\
forallb(excluded_entry at_execute outside_system)(functions guestAst)=true /\
excludes_site at_execute outside_system payload_header_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.





Import Qz311 Qzb2e Qzb31 Qzb2f Qza1.
Local Definition at_withdrawal_builder(p:prog 64):=match p with
|Seq(Call _ f (Var Global k::_)) _=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices")
|_=>false end.
Local Definition header_children f:=header_trie_leaf f && negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:
forallb(excluded_entry at_withdrawal_builder header_children)(functions guestAst)=true /\
checked_spine at_withdrawal_builder header_children payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem execution_uses_published_pointer {F}(en rows caller h fin:state 64 F) ret site:
code en=guest_table ->reached payload_header_body en withdrawal_builder_tail rows ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->
FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path at_withdrawal_builder header_children Closed payload_header_body Spine en rows withdrawal_builder_tail C At eq_refl)as P.
destruct(evaluate(withdrawal_builder_tail,rows))as[result last]eqn:E.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E)as(t & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
unfold memory_globals in Same;injection Same as Mem G.
eapply (execution_withdrawal_pointer rows last (set_var(strlit "hdr")ret(set_locals(locals h)fin)) caller _ site);[exact(path_code _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|exact E| |exact Path].
change(FLOOKUP(globals fin)published_withdrawals_key=FLOOKUP(globals last)published_withdrawals_key);rewrite G;reflexivity.
Qed.
Import Qz754 Qz5cd Qzc7.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q
|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None
|_=>None end.
Lemma returned_tail_sound {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u /\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as <-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v & last & _ & _ & R & E & _).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qzc7.seq_return_after p1 p2 st fin ret (fun x y v E=>byte_flow_sound p1 Fall x y _ E) Run)as(mid & A & B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & b & ls & rt & val & z & last & _ & _ & _ & _ & R & E & _).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:
returned_tail at_withdrawal_builder payload_header_body=Some withdrawal_builder_tail.
Proof. vm_compute;reflexivity. Qed.



Import Qz208 Qz257 Qz1e.
End Qz1073.

Module Qz1074.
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
Import Qz1072 Qz1073 Qzb31 Qz1066 Qz106b Qz105a Qz208 Qz1e Qz26 Qz45f Qz1dd Qz1d0 Qz15 Qz1029 Qz1d1 Qzb2e Qz87e Qzc7 Qz2c1 Qz9c9 Qzb33 Qz1e2 Qz3b0 Qz1e3 Qzd Qzf Qz45e Qz1a0 Qz9b Qzba4 Qzb67 Qza02.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma caller_spine_lexical {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End Qz1074.

Module Qz1075.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.

Import Qza17 Qz1df.
Import Qza29 Qza1a Qz1d1 Qza2a Qza1f Qz3b0 Qz2ef.
Import Qzb2e Qzb2d Qzb2f.
Import Qzb4a Qzb61 Qz1073 Qz7d2 Qz7b4 Qz5d5 Qz381 Qzb31 Qz1066 Qz26 Qzb.
Local Definition at_withdrawal_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:
prefix_target at_withdrawal_count [strlit "wr"] withdrawal_root_body=Some after_header_trie /\
output_tail_floor_check withdrawal_root_body=true /\
forallb(excluded_entry at_withdrawal_count Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem header_withdrawal_array_apart {F}(s t rows:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
reached payload_header_body s withdrawal_builder_tail rows ->
exists dst arr,has_word rows(strlit "wr")dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n heap_limit.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ withdrawal_root_binding Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (strlit "wr") withdrawal_root_body 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct withdrawal_count_path as(WP & Flow & Obs).
destruct(checked_prefix _ _ _ _ WP withdrawal_root_body bound bound fin ret (reached_root _ _) Tail)
as(post & last & Path & Slots & E).
assert(W:has_word post(strlit "wr")dst)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next dst(n2w 32)).
assert(Hp:heap_ptr_at bound next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(observed_output_floor at_withdrawal_count withdrawal_root_body bound post after_header_trie (w2n next) Obs (proj1 Mb) Flow
(ex_intro _ next (conj Hp(conj(N.le_refl _)Limit))) Path eq_refl)as HpPost.
destruct(header_withdrawal_builder_state post last next dst ret (path_mapped _ _ _ _ Mb Path) HpPost W E)
as(arr & top & count & u & end_ & Pub & Phase & Count & Arr & Nwd & Wr & _ & Fits & CapTop & _).
assert(U:u=rows).
{ destruct Qz1073.withdrawals_spine as(Cl & Sp).
apply(spine_site_unique _ _ Cl payload_header_body s u rows withdrawal_builder_tail Sp (proj1 M) eq_refl);
[exact(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in *;lia]].
Qed.
End Qz1075.

Module Qz1076.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qzf Qzb Qz87e Qz12c.
Import Ast.
Import SourceSemantics.
Import Qzd4f Qzba5 Qzd Qz1d0 Qz15 Qz7ca Qzb67 Qz1a0 Qza02 Qz432 Qz45e Qzba4 Qz6a7 Qzd48 Qz96 Qz2c0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem builder_preserves_input_descriptors input ctxt s0 k s t hdr dst lower ret mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
indexed_descriptor_call s mark arr n ->(0<n ->descriptor_order start hdr arr) ->
(0<n ->w2n sponge_frontier<=w2n arr) ->allocated_through(w2n hdr)(globals s) ->
sponge_block_table s hdr ->has_word s(strlit "out")dst ->
(w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->indexed_descriptor_values t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_ & _ & _ & _ & Room & Values).
destruct(Values j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply frame_slot_offset;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=tx_length_cell arr j).
{ unfold tx_length_cell,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:descriptor_order start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(indexed_builder_keeps_separate_pair input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len
D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia) ltac:(lia)
(conj P (eq_ind_r (fun a=>memory s a=Word len) L Len)) Alloc Tab Out ltac:(lia) Fit Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qz1076.

Module Qz1077.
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
Import Qz1072 Qz1073 Qzb31 Qz1066 Qz106b Qz105a Qz208 Qz1e Qz26 Qz45f Qz1dd Qz1d0 Qz15 Qz1029 Qz1d1 Qzb2e Qz87e Qzc7 Qz2c1 Qz9c9 Qzb33 Qz1e2 Qz3b0 Qz1e3 Qzd Qzf Qz45e Qz1a0 Qz9b Qzba4 Qzb67 Qza02.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1074 Qz1075 Qz1076 Qz1064 Qz1065 Qz87a Qz311 Qzba5 Qz102a Qz2ef Qz1038 Qz12c Qz26 Qz45f Qzb.
Theorem returning_header_withdrawal_values input ctxt s0 k en rows ret last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz15.entry_call start payload_header_body en ->
reached payload_header_body en withdrawal_builder_tail rows ->evaluate(withdrawal_builder_tail,rows)=(Some(panSem.Return ret),last) ->
exists after hdr mark arr n,reached Qz15.entry_call start withdrawal_builder_tail rows /\
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr) /\
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args,rows)=(None,after) /\
reached Qz15.entry_call start after_withdrawal_trie after /\heap_ptr_at rows mark /\ has_word rows(strlit "nwd")(n2w n) /\ w2n sponge_frontier<=w2n arr /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\indexed_descriptor_values after arr mark n /\
(0<n ->descriptor_order start hdr arr) /\sponge_block_table rows hdr /\w2n mark<=w2n heap_limit.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ En)as Ce.
destruct Qz1073.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail Ce Hit eq_refl)as P.

destruct(caller_path_exit_memory _ _ _ _ _ P _ _ Run)as(fin & Whole & Same).
destruct(payload_header_binding_entry start en (proj1 M) En)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:heap_ptr_at en base)by(rewrite Eq;exact Base).
destruct(header_withdrawal_array_apart en fin rows base ret (path_mapped _ _ _ _ M En) BaseEn Cap0 Whole Hit)
as(dst & array & Dest & Array & Dlow & Apart & End).
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args).
change(evaluate(Seq call after_withdrawal_trie,rows)=(Some(panSem.Return ret),last))in Run.
destruct(returning_sequence call _ rows last ret eq_refl Run)as(mid & Called & _).
destruct(ordinary_call_exit _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=guest_table)by exact(path_code _ _ Ce _ _ Hit).
assert(Entry:Qz1d0.entry_call rows(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(returned_discard_has_clock _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex (l_seql call after_withdrawal_trie rows))as CallSite.
destruct(initialized_header_withdrawal_inputs input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity) Entry)
as(hdr & mark & arr & n & out & A & Hp & Bound & Room & Values & Order & Low & Cap & Table).

assert(ArgVals:arr=array /\out=ValWord dst /\ has_word rows(strlit "nwd")(n2w n)).
{ unfold withdrawal_args in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold has_word;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [-> Nwd]].
pose proof(reached_trans _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached Qz15.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=function_body guestFn_build_mpt_indexed /\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_ && _)%bool;split;congruence. }
destruct B as[-> ->].
destruct(entry_locals rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_ & EqLs);subst ls.
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
assert(Front:w2n sponge_frontier<=w2n array)by(destruct Tab0 as(bs & tab & _ & _ & Bot & Gap & Fit & _);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold indexed_descriptor_values;cbn[set_locals memory].
eapply(builder_preserves_input_descriptors input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold indexed_descriptor_call;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
- exact Order.
- auto.
- exists mark;exact(conj Hp(conj Low Cap)).
- exact Table.
- reflexivity.
- right;exact Apart.
- pose proof(w2n_lt heap_limit);lia.
- exact Body.
- lia.
Qed.
End Qz1077.

Module Qz1078.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import list.
Import Qzb52 Qz1a0 Qz99.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qza02 Qz428 Qz1d1 ProtectedGlobal Qz258 Qz2bf Qzc7.
Import Qzc87 Qzb53 Qz648 Qz3c6 Qz422 Qz424.
Theorem header_request_hash_memory {F}(s t:state 64 F) base hp n dst hdr:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->w2n sponge_frontier<=w2n base ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\forall a,above_sha_before hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
Ltac param st := unfold st,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(request_hash_outside entry z base hp n dst hdr rv M SG H Cap ltac:(param entry) ltac:(param entry) ltac:(param entry)
Small Before Room ltac:(lia) Fit Prefix Run)as(G & W).
exact(conj G W).
Qed.
Theorem header_final_keccak_memory {F}(s t:state 64 F) dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\forall a,w2n sponge_frontier<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Fit E.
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
split;[exact H|intros a Above Apart].
apply(word_keccak_call_frame s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n (proj1 M) St Pad Dst Len As Ap ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia) Fit Hash (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn[word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qz1078.

Module Qz1079.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qzb5e.
Import Qzb33 Qzb62 Qza14.
Import Qzb64 Qzb3e.
Definition after_request_encoding:=match after_withdrawal_trie with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz1078 Qzb53 Qzc87 Qzc84 Qzc85 Qzb46 Qzb42 Qzb45 Qz428 Qzba4 Qz6a7 Qzba5 Qz96 Qzc7 Qz8e.
Theorem withdrawal_header_suffix {F}(start s t:state 64 F) mark arr nwd rh bh ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start after_withdrawal_trie s ->
allocated_through(w2n mark)(globals s) ->w2n sponge_frontier<=w2n arr ->w2n arr+16*nwd<=w2n mark ->
has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->
indexed_descriptor_values s arr mark nwd ->evaluate(after_withdrawal_trie,s)=(Some(panSem.Return ret),t) ->
indexed_descriptor_values t arr mark nwd.
Proof.
intros M0 Base At (base & Hp & Low & Limit) Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(framed_request_array en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.

pose proof(reached_trans _ _ _ _ _ _ At Site)as Pub.
pose proof(request_hash_sha_globals start u M0 Base Pub)as SG.
pose proof(request_hash_keccak_layout start u M0 Base Pub)as Layout.
assert(R:has_word u(strlit "rh")rh)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:has_word u(strlit "bh")bh)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak u fin ret eq_refl Tail)as(y & SHA & Kec).
destruct(header_request_hash_memory u y base top n rh mark (path_mapped _ _ _ _ M0 Pub) SG Hz (proj2 Range)
eq_refl R Bound Low (proj1 Range) ltac:(pose proof(w2n_lt arr);lia) Pref ltac:(lia) SHA)as(G & Wsha).
assert(By:has_word y(strlit "bh")bh)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ SHA);exact B).
assert(Ly:keccak_scratch_layout y sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
destruct(header_final_keccak_memory y fin bh ret (mapped_preserved _ _ _ _ SHA (path_mapped _ _ _ _ M0 Pub))
Ly By ltac:(pose proof(w2n_lt arr);lia) Kec)as(_ & Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by (try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(indexed_descriptor_values fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr & len & P & L & Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia.
Qed.
End Qz1079.

Module Qz107a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.

Import Qza17 Qz1df.
Import Qza29 Qza1a Qz1d1 Qza2a Qza1f Qz3b0 Qz2ef.
Import Qzb2e Qzb2d Qzb2f.
Import Qzb4a Qzb61 Qz1073 Qz7d2 Qz7b4 Qz5d5 Qz381 Qzb31 Qz1066 Qz26 Qzb.
Import Qz1075 Qzc89 Qz953 Qz1038 Qz1074 Qz1029.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:
prefix_target at_count [digest_key which] (digest_body which)=Some after_header_trie /\
output_tail_floor_check (digest_body which)=true /\
forallb(excluded_entry at_count Qz5d5.writer_family)(functions guestAst)=true /\
returned_tail Qz1073.at_withdrawal_builder after_header_trie=Some withdrawal_builder_tail /\
checked_spine Qz1073.at_withdrawal_builder Qz1073.header_children after_header_trie=true /\
keeps_local (digest_key which) after_header_trie && nobind (digest_key which) after_header_trie=true /\
keeps_local (strlit "wr") after_header_trie && nobind (strlit "wr") after_header_trie=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.

Theorem late_digest_before_withdrawals {F} which(s t rows:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
reached payload_header_body s withdrawal_builder_tail rows ->
exists dst arr,has_word rows(digest_key which)dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n heap_limit.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which) as(A & B & Closed).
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
destruct(reached_literal_allocation s entry z payload_header_body (digest_key which) (digest_body which) 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct(digest_count_path which)as(WP & Flow & Obs & RP & Sp0 & Keep & KeepWr).
destruct(checked_prefix _ _ _ _ WP (digest_body which) bound bound fin ret (reached_root _ _) Tail)
as(post & last & Path & Slots & E).
assert(W:has_word post(digest_key which)dst)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=heap_next dst(n2w 32)).
assert(Hp:heap_ptr_at bound next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(observed_output_floor at_count (digest_body which) bound post after_header_trie (w2n next) Obs (proj1 Mb) Flow
(ex_intro _ next (conj Hp(conj(N.le_refl _)Limit))) Path eq_refl)as HpPost.
destruct Qz1073.withdrawals_spine as(Cl & Sp).
assert(Unique:forall u,reached after_header_trie post withdrawal_builder_tail u ->u=rows).
{ intros u Pub;apply(spine_site_unique _ _ Cl payload_header_body s u rows withdrawal_builder_tail Sp (proj1 M) eq_refl);
[exact(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(returned_tail_sound _ _ _ RP _ post post last ret (reached_root _ _) E)as(again & fin2 & Pub & _).
pose proof(spine_caller_path _ _ Cl after_header_trie Sp0 post again withdrawal_builder_tail (proj1(path_mapped _ _ _ _ Mb Path)) Pub eq_refl)as P.
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
pose proof(lreach_lkeep _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(lreach_lkeep _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(header_withdrawal_array_apart s t rows hdr ret M H Cap Run Hit)as(wd & arr & Wr & Arr & Dlow & Apart & End).
assert(Wpost:has_word post(strlit "wr")wd)by(unfold has_word in *;rewrite <-WrEq;exact Wr).
destruct(header_withdrawal_builder_state post last next wd ret (path_mapped _ _ _ _ Mb Path) HpPost Wpost E)
as(arr2 & top & count & u & end_ & Pub2 & _ & _ & Arr2 & _ & _ & _ & Fits & _).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as <-.
exists dst,arr;split;[unfold has_word;rewrite KeyEq;exact W|split;[exact Arr|unfold next in *;lia]].
Qed.
End Qz107a.

Module Qz107b.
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
Import Qz1072 Qz1073 Qzb31 Qz1066 Qz106b Qz105a Qz208 Qz1e Qz26 Qz45f Qz1dd Qz1d0 Qz15 Qz1029 Qz1d1 Qzb2e Qz87e Qzc7 Qz2c1 Qz9c9 Qzb33 Qz1e2 Qz3b0 Qz1e3 Qzd Qzf Qz45e Qz1a0 Qz9b Qzba4 Qzb67 Qza02.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1074 Qz311 Qz2ef Qz1038 Qz102a Qz12c Qzb Qz432 Qzd44.
Definition published_count_at_return {F}(start en fin:state 64 F)(n:N):=
exists si pl (hdr:word 64),has_word en(strlit "si")si /\memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\
w2n sponge_frontier<=w2n(pl+n2w 56)%w /\w2n(pl+n2w 56)%w+8<=w2n hdr /\digit_workspace_before start(pl+n2w 56)%w /\
allocated_through(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem matched_header_withdrawal_count input ctxt s0 k en fin ret rows after n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz15.entry_call start payload_header_body en ->
reached payload_header_body en withdrawal_builder_tail rows ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args,rows)=(None,after) ->
has_word rows(strlit "nwd")(n2w n) ->published_count_at_return start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ En)as Ce.
destruct Qz1073.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail Ce Hit eq_refl)as P.
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args).
destruct(ordinary_call_exit _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=guest_table)by exact(path_code _ _ Ce _ _ Hit).
assert(Entry:Qz1d0.entry_call rows(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(returned_discard_has_clock _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex (l_seql call after_withdrawal_trie rows))as CallSite.
destruct(initialized_header_withdrawal_count input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity) Entry)
as[(si & pl & count & hdr & Si & Obj & Original & Nwd & _ & Front & Room & Digit & Kept) _].
unfold has_word in Num,Nwd;rewrite Num in Nwd;injection Nwd as <-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End Qz107b.

Module Qz107c.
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
Import Qz1072 Qz1073 Qzb31 Qz1066 Qz106b Qz105a Qz208 Qz1e Qz26 Qz45f Qz1dd Qz1d0 Qz15 Qz1029 Qz1d1 Qzb2e Qz87e Qzc7 Qz2c1 Qz9c9 Qzb33 Qz1e2 Qz3b0 Qz1e3 Qzd Qzf Qz45e Qz1a0 Qz9b Qzba4 Qzb67 Qza02.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1074 Qz1075 Qz1076 Qz1065 Qz87a Qz311 Qzba5 Qz102a Qz2ef Qz1038 Qz12c Qz26 Qz45f Qzb.
Import Qz1077 Qz1079 Qz107a Qzc89 Qz7d2 Qz5d5 Qz5d6 Qz432 Qz11 Qzc8c Qz306 Qzc81 Qz9af Qz257 Qz7b4 Qza1 Qz248 Qz1064 Qz8e.
Local Definition at_requests(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:
forallb(excluded_entry at_requests Qz5d5.writer_family)(functions guestAst)=true /\
output_tail_floor_check withdrawal_builder_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz107b.
Theorem returned_header_count_and_descriptors input ctxt s0 k en fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz15.entry_call start payload_header_body en ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists rows arr n hdr mark,reached payload_header_body en withdrawal_builder_tail rows /\
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\
(0<n ->descriptor_order start hdr arr) /\sponge_block_table rows hdr /\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\allocated_through(w2n mark)(globals fin) /\(indexed_descriptor_values fin arr mark n /\ published_count_at_return start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(returned_tail_sound _ _ _ Qz1073.withdrawals_on_return _ en en fin ret (reached_root _ _) Run)
as(rows & last & Hit & E).
destruct(returning_header_withdrawal_values input ctxt s0 k en rows ret last D Sites En Hit E)
as(after & hdr & mark & arr & n & Rows & Addr & Called & After & Hp & Num & Front & Bound & Room & Values & Order & Table & Cap).
destruct Qz1073.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail (proj1 Me) Hit eq_refl)as P.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E)as(z & Whole & Same);rewrite Run in Whole;injection Whole as <-.
unfold memory_globals in Same;injection Same as Mem G.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:heap_ptr_at en base)by(rewrite Eq;exact Base).
destruct(late_digest_before_withdrawals true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh & arr1 & R & A1 & RhBase & Rlow & _).
destruct(late_digest_before_withdrawals false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh & arr2 & B & A2 & _ & Blow & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as <-;injection A2 as <-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args)in *.
assert(FinHeap:allocated_through(w2n mark)(globals fin)).
{ rewrite G;eapply(returning_marked_heap_floor withdrawal_builder_tail rows last (w2n mark) ret (path_code _ _ (proj1 Me) _ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call after_withdrawal_trie,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached withdrawal_builder_tail rows after_withdrawal_trie after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs & Flow).
pose proof(observed_output_floor at_requests withdrawal_builder_tail rows after after_withdrawal_trie (w2n mark) Obs
(path_code _ _ (proj1 Me) _ _ Hit) Flow (ex_intro _ mark (conj Hp(conj(N.le_refl _)Cap))) Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(discard_call_locals _ _ _ _ Called).
assert(Rh:has_word after(strlit "rh")rh)by(unfold has_word;rewrite Local;exact R).
assert(Bh:has_word after(strlit "bh")bh)by(unfold has_word;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs & tab & B0 & _ & _ & Gap & Fit & _).
exists bs;split;[|lia].
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(matched_header_withdrawal_count input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold indexed_descriptor_values;rewrite Mem;exact(withdrawal_header_suffix start after last mark arr n rh bh ret M
(declaration_base _ _ _ D) After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End Qz107c.

Module Qz107d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Local Definition exec_marker(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(excluded_entry exec_marker outside_system)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition execution_route_through(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=guest_table ->reached from s exec_call sys ->
exists t,follows_route ds from s target t /\reached target t exec_call sys.
Lemma execution_route_seq ds a b target:exec_marker(Seq a b)=false ->excludes_site exec_marker outside_system a=true ->
execution_route_through ds b target ->execution_route_through(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:exec_marker exec_call=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists; eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma execution_route_bound ds key sh f args q target:outside_system f=true ->
execution_route_through ds q target ->execution_route_through(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(excluded_reach _ _ outside_constructor _ _ _ _ (child_code _ _ _ _ C Edge) No Tail);discriminate.
- destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma execution_route_stop p:execution_route_through [] p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem execution_crosses_versioned:execution_route_through to_versioned block_hash_allocation vvh_site.
Proof. unfold to_versioned;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]|apply execution_route_bound;[reflexivity|]]. Qed.
Theorem execution_crosses_validation:execution_route_through vvh_to_header vvh_site validation_site.
Proof. unfold vvh_to_header;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]|apply execution_route_bound;[reflexivity|]]. Qed.
End Qz107d.

Module Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qz45e Qzcad Qzcae Qzcaf Qza02 Qz7ca Qz7cc Qz30c Qzcb6.
Import Qz107d Qz2c1.
Theorem execution_versioned_memory {F}(start s sys:state 64 F)(hdr:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start block_hash_allocation s ->
reached block_hash_allocation s exec_call sys ->
allocated_through(w2n hdr)(globals s) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz15.entry_call start vvh_site t /\reached block_hash_allocation s vvh_site t /\reached vvh_site t exec_call sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys (floor & Ptr & Low & Cap) Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(execution_crosses_versioned F s sys (proj1 Ms) Sys)as(t & Path & End).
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
[rewrite(Qz258.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz258.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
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
+ exact(conj Si Keep).
Qed.
End Qz107e.

Module Qz107f.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz107d Qzcad Qz459 Qz107e Qz2c1 Qza15.
Theorem execution_validation_memory {F}(start b sys:state 64 F)(hdr:word 64):
mapped start ->reached Qz15.entry_call start vvh_site b ->reached vvh_site b exec_call sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->
exists s,reached Qz15.entry_call start validation_site s /\reached vvh_site b validation_site s /\reached validation_site s exec_call sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys (hp & fp & sp & Ptr & Order) (floor & Hp & Low & High);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(execution_crosses_validation F b sys (proj1 Mb) Sys)as(s & Steps & End).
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
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import Qz87a Qz87e Qz45f Qz1065.

Import Qz7ca.
Theorem execution_constructor_to_validation_cut {F}(start resumed before:state 64 F)(floor:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock before ->
reached Qz15.entry_call start constructor_tail resumed ->reached constructor_tail resumed exec_call before ->
allocated_through(w2n floor)(globals resumed) ->
exists v,reached Qz15.entry_call start validation_site v /\reached constructor_tail resumed validation_site v /\reached validation_site v exec_call before /\
guest_arenas v /\allocated_through(w2n floor)(globals v) /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip block_hash_allocation)resumed exec_call before)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
assert(S:reached Qz15.entry_call start block_hash_allocation resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(execution_versioned_memory start resumed before floor lower M Base S Tail Heap Pr Sv Cut)
as(b & V & ToB & Next & A & H & _ & W).
destruct(execution_validation_memory start b before floor M V Next A H)
as(v & Valid & ToV & Path' & Av & Hv & _ & W').
assert(From:reached constructor_tail resumed block_hash_allocation resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(reached_trans _ _ _ _ _ _ From (reached_trans _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.

Theorem execution_constructor_to_validation {F}(start resumed before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz15.entry_call start constructor_tail resumed ->reached constructor_tail resumed exec_call before ->
allocated_through(w2n floor)(globals resumed) ->
exists v,reached Qz15.entry_call start validation_site v /\reached constructor_tail resumed validation_site v /\reached validation_site v exec_call before /\
guest_arenas v /\allocated_through(w2n floor)(globals v) /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exact(execution_constructor_to_validation_cut start resumed before floor 0 M Base Prior Saved (N.le_0_l _) At Path Heap).
Qed.
End Qz107f.
