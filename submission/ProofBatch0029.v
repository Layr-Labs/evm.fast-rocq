From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0002 ProofBatch0003 ProofBatch0004 ProofBatch0023 ProofBatch0025 ProofBatch0008 ProofBatch0027 ProofBatch0022 ProofBatch0021 ProofBatch0016 ProofBatch0011 ProofBatch0006 ProofBatch0028 ProofBatch0026 ProofBatch0014 ProofBatch0024 ProofBatch0007 ProofBatch0012 ProofBatch0005 ProofBatch0010 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz3a0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1 Qz25 Qz19.
Open Scope N_scope.


Import Qz42.
Definition slot_shape {F} (s:state 64 F) key:=option_map (@shape_of 64) (FLOOKUP(locals s)key).
Definition keeps_slot_shape {F} key (p:prog 64) := forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> resumes r -> slot_shape t key=slot_shape s key.
Lemma while_keeps_slot_shape {F} key g b : @keeps_slot_shape F key b -> @keeps_slot_shape F key (While g b).
Proof.
intros body s;remember (clock s) as k;revert s Heqk;induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[|injection E as <- <-;reflexivity].
destruct (clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as spent;cbn [clock set_clock dec_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (body _ _ _ B Logic.I)|
rewrite (IH (clock u) ltac:(lia) u eq_refl t r E ok);exact (body _ _ _ B Logic.I)].
Qed.
Fixpoint shape_checked (p:prog 64) : bool :=
match p with
| Assign Local name _=>true
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>shape_checked b
| Seq a b | If _ a b=>shape_checked a && shape_checked b
| Call (Some(None,None)) _ _=>true
| Call (Some(Some(Local,name),None)) _ _=>true
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| _=>false end.
Lemma restored_shape {F} key name (s u t:state 64 F) :
slot_shape u key=slot_shape t key ->
(key<>name -> slot_shape t key=slot_shape s key) ->
option_map (@shape_of 64)(FLOOKUP (res_var (locals u) (name,FLOOKUP (locals s) name)) key)=slot_shape s key.
Proof. intros E same;unfold slot_shape in *;rewrite FLOOKUP_pan_res_var_thm;destruct (decide _) as [->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma checked_slot_update {F} key name (st:state 64 F) value:
is_valid_value st Local name value=true ->slot_shape(set_var name value st)key=slot_shape st key.
Proof.
unfold is_valid_value,slot_shape;cbn [lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [->|];[|reflexivity].
destruct(FLOOKUP(locals st)key);[|discriminate];intro H;apply bool_decide_spec in H;cbn;congruence.
Qed.
Lemma shape_checked_sound {F} key p : shape_checked p=true -> @keeps_slot_shape F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply while_keeps_slot_shape,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_shape key m st u);[exact (IHp C _ _ _ B ok)|].
intros D;unfold slot_shape;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (eval st e);[|injection E as <- <-;contradiction];destruct (is_valid_value _ _ _ _) eqn:V;[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[apply checked_slot_update,V|reflexivity].
- destruct (eval st e) as [[[w]|xs|nm xs]|],(eval st e0);try solve [injection E as <- <-;contradiction].
destruct (mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[res|] u] eqn:U.
+ injection E as <- <-;exact (IHp1 A _ _ _ U ok).
+ rewrite (IHp2 B _ _ _ E ok);exact (IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[exact (IHp1 A _ _ _ E ok)|exact (IHp2 B _ _ _ E ok)].
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction];
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct (evaluate(b,_)) as [[res|] u];[destruct res|];try solve [injection E as <- <-;contradiction];
destruct (negb _);[injection E as <- <-;contradiction|].
+ destruct (is_valid_value _ _ _ _) eqn:V;[|injection E as <- <-;contradiction];injection E as <- <-.
exact(checked_slot_update key name st v V).
+ injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction].
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z];[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
eapply (restored_shape key m st u);[exact (IHp C _ _ _ U ok)|].
intros D;unfold slot_shape;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;contradiction];destruct (_ && _)%bool;injection E as <- <-;contradiction.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;contradiction.
Qed.
End Qz3a0.

Module Qz3a1.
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
Definition measure_compact_tail:=match compact_length_pair with Seq _ p=>p|_=>panLang.Skip end.
Lemma measure_tail_readonly {F}:@preserves_data F measure_compact_tail.
Proof.
apply(arithmetic_body_sound (arithmetic_function 5)(arithmetic_functions_sound 5));vm_compute;reflexivity.
Qed.
Definition outside_compact_heap (base cell:word 64):=w2n cell+8<=w2n base \/ w2n heap_limit<=w2n cell.
Theorem prepared_key_footprint {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(extend_prepare,s)=(None,t) ->
forall a,outside_compact_heap hp a ->memory t a=memory s a.
Proof.
intros Code Hp Fit Run;destruct(normal_decl _ _ _ _ _ _ Run) as (n & u & Read & R1 & ->).
destruct(scalar_load_word _ _ _ Read) as (nw & ->).
destruct(seq_done _ _ _ _ R1) as (allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(reserve_compact,entry)=(None,allocated)) in Alloc.
assert(Nlen:has_word entry(strlit "nlen")nw) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(reserved_compact entry allocated hp nw Code Hp Fit Nlen Alloc) as (Buf & Same & Space & Nfit).
destruct(normal_decl _ _ _ _ _ _ R2) as (leaf & last & _ & R3 & ->).
destruct(seq_done _ _ _ _ R3) as (mid & Mark & Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st) in *;set(mark:=p) in * end.
assert(CodeA:code allocated=guest_table) by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc) Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst (read_only_sound _ Qz56.no_reads_sound mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark) CodeA).
assert(Bm:has_word mid(strlit "cbuf")hp).
{ unfold has_word;rewrite(framed_sound(strlit "cbuf") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:has_word mid(strlit "nlen")nw).
{ unfold has_word;rewrite(framed_sound(strlit "nlen") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(framed_sound(strlit "nlen") reserve_compact eq_refl _ _ _ Alloc I);exact Nlen. }
destruct(seq_done _ _ _ _ Pair) as (encoded & Compact & Measure).
pose proof(compact_call_range mid encoded hp nw CodeM Bm Nm Nfit ltac:(pose proof(w2n_lt heap_limit);lia) Compact) as Range.
assert(C:code encoded=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compact)CodeM).
pose proof(f_equal fst(measure_tail_readonly encoded last None C Measure)) as After.
intros a Away;change(memory last a=memory s a);change(memory last=memory encoded) in After;rewrite After,Range.
- rewrite Mem;change(memory allocated a=memory s a);rewrite Same;reflexivity.
- unfold outside_compact_heap in Away;lia.
Qed.
End Qz3a1.

Module Qz3a2.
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
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz398 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Definition child_begin_tail:=match fill_push_tail with Seq _ (Seq _ (Seq _ tail))=>tail|_=>panLang.Skip end.
Definition child_header (parent node:word 64):field_writes:=[(0,parent);(8,node);(16,n2w 0)].
Lemma header_store {F} (s t:state 64 F) key q off e v:
has_word s key q ->eval s e=Some(ValWord v) ->
evaluate(panLang.Store(increment key(n2w off))e,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\
forall a,memory t a=if decide(a=(q+n2w off)%w) then panSem.Word v else memory s a.
Proof.
intros Base Value Run;pose proof(stored_word s t _ e _ v (increment_eval s key q (n2w off) Base) Value Run) as (_ & Cell & Away).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(increment_eval _ _ _ _ Base),Value in Run.
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _);[|discriminate].
injection Run as <-;split;[reflexivity|split;[reflexivity|]];intro a;destruct(decide _) as [->|N];auto.
Qed.
Theorem child_header_installed {F} (s t:state 64 F) q parent node:
has_word s(strlit "cf")q ->has_word s(strlit "top")parent ->has_word s(strlit "child")node ->
evaluate(fill_push_tail,s)=(None,t) ->
exists u,evaluate(child_begin_tail,u)=(None,t) /\ locals u=locals s /\ globals u=globals s /\ code u=code s /\
forall a,memory u a=written_value q(child_header parent node)a(memory s a).
Proof.
intros Cf Top Node Run.
destruct(seq_done _ _ _ _ Run) as (x & A & R1);destruct(seq_done _ _ _ _ R1) as (y & B & R2);
destruct(seq_done _ _ _ _ R2) as (u & D & Tail).
destruct(header_store s x _ q 0 (Var Local(strlit "top")) parent Cf Top A) as (Lx & Gx & Mx).
assert(Cx:has_word x(strlit "cf")q) by(unfold has_word;rewrite Lx;exact Cf).
assert(Nx:has_word x(strlit "child")node) by(unfold has_word;rewrite Lx;exact Node).
destruct(header_store x y _ q 8 (Var Local(strlit "child")) node Cx Nx B) as (Ly & Gy & My).
assert(Cy:has_word y(strlit "cf")q) by(unfold has_word;rewrite Ly,Lx;exact Cf).
destruct(header_store y u _ q 16 (panLang.Const(n2w 0)) (n2w 0) Cy eq_refl D) as (Lu & Gu & Mu).
exists u;split;[exact Tail|split;[congruence|split;[congruence|split]]].
- exact(eq_trans(evaluate_code_invariant _ _ _ _ D)(eq_trans(evaluate_code_invariant _ _ _ _ B)(evaluate_code_invariant _ _ _ _ A))).
-
intro a;rewrite Mu,My,Mx;reflexivity.
Qed.

Import Qz2d2.


Lemma header_outside q parent node a old:w2n q+48<=dimword 64 ->(w2n a<w2n q \/w2n q+48<=w2n a) ->
written_value q(child_header parent node)a old=old.
Proof.
intros Room Away;cbn [child_header written_value];repeat match goal with |-context[decide ?p]=>destruct(decide p) as [Eq|?];[subst a;rewrite frame_slot_offset in Away by lia;lia|] end;reflexivity.
Qed.
Lemma begin_lookup_fields:FLOOKUP guest_table(strlit "_node_rlp_begin")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_begin,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End Qz3a2.

Module Qz3a3.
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
Lemma surviving_scalar {F} (s t:state 64 F) p key w:
shape_checked p=true ->has_word s key w ->evaluate(p,s)=(None,t) ->exists v,has_word t key v.
Proof.
intros Q W Run;pose proof(shape_checked_sound key p Q s t None Run I) as Shape;unfold slot_shape in Shape;rewrite W in Shape.
destruct(FLOOKUP(locals t) key) as [[[v]| |]|] eqn:V;try discriminate Shape;exists v;exact V.
Qed.
Lemma begin_scalar_writes {F} (s t:state 64 F) fr buf len pay ret:
has_word s(strlit "fr")fr ->has_word s(strlit "cbuf")buf ->has_word s(strlit "clen")len ->has_word s payload_key pay ->
evaluate(begin_stores,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E;destruct(return_after_store _ _ _ _ _ _ E) as (u & A & E1).
destruct(return_after_store _ _ _ _ _ _ E1) as (v & B & E2).
destruct(return_after_store _ _ _ _ _ _ E2) as (z & D & Ret).
pose proof(return_zero_state _ _ _ Ret) as ->.
destruct(header_store s u _ fr 24 (Var Local(strlit "cbuf")) buf Fr Buf A) as (Lu & Gu & Mu).
assert(FrU:has_word u(strlit "fr")fr) by(unfold has_word;rewrite Lu;exact Fr).
assert(L:has_word u(strlit "clen")len) by(unfold has_word;rewrite Lu;exact Len).
destruct(header_store u v _ fr 32 (Var Local(strlit "clen")) len FrU L B) as (Lv & Gv & Mv).
assert(FrV:has_word v(strlit "fr")fr) by(unfold has_word;rewrite Lv;exact FrU).
assert(P:has_word v payload_key pay) by(unfold has_word;rewrite Lv,Lu;exact Pay).
destruct(header_store v z _ fr 40 (Var Local payload_key) pay FrV P D) as (_ & Gz & Mz).
split;[change(globals z=globals s);congruence|intros a N1 N2 N3;change(memory z a=memory s a);rewrite Mz,Mv,Mu;repeat destruct(decide _);congruence].
Qed.
Theorem begin_preserves_separated {F} (s t:state 64 F) hp fr ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "fr")fr ->evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
forall a,outside_compact_heap hp a ->a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr E;destruct(returned_decl _ _ _ _ _ _ _ E) as (tag & u & Read & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A) as (x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C) as (cl & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;set(choose:=p) in *;
destruct(seq_return_after choose _ _ _ _ (fun a b v R=>ordinary_or_raise_sound choose eq_refl a b (Some(panSem.Return v)) R) Run) as (mid & Prepare & Stores) end.
assert(Initial:has_word entry(strlit "cbuf")(n2w 0) /\has_word entry(strlit "clen")(n2w 0) /\has_word entry payload_key(n2w 0)).
{ unfold entry,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Initial as (Buf & Len & Pay).
destruct(surviving_scalar entry mid choose _ _ eq_refl Buf Prepare) as (b & Wb);
destruct(surviving_scalar entry mid choose _ _ eq_refl Len Prepare) as (l & Wl);
destruct(surviving_scalar entry mid choose _ _ eq_refl Pay Prepare) as (p & Wp).
assert(Fm:has_word mid(strlit "fr")fr).
{ unfold has_word;rewrite(framed_sound(strlit "fr") choose eq_refl _ _ _ Prepare I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
destruct(begin_scalar_writes mid last fr b l p _ Fm Wb Wl Wp Stores) as [_ Writes].
intros a Away N1 N2 N3;change(memory last a=memory s a);rewrite Writes by assumption.
destruct(if_or_skip _ _ entry mid Prepare) as [(w & _ & _ & Exec)| ->];[exact(prepared_key_footprint entry mid hp M Hp Fit Exec a Away)|reflexivity].
Qed.
End Qz3a3.

Module Qz3a4.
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
Theorem initialized_child_links {F} (s t:state 64 F) q parent node hp:
code s=guest_table ->has_word s(strlit "cf")q ->has_word s(strlit "top")parent ->has_word s(strlit "child")node ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit -> w2n heap_limit<=w2n q ->w2n q+48<=dimword 64 ->
evaluate(fill_push_tail,s)=(None,t) ->
has_word t(strlit "top")q /\
memory t q=panSem.Word parent /\memory t(q+n2w 8)%w=panSem.Word node /\
forall a,outside_compact_heap hp a ->w2n a<w2n q \/w2n q+48<=w2n a ->memory t a=memory s a.
Proof.
intros C Cf Top Node Hp Bounded High Fit E;destruct(child_header_installed s t q parent node Cf Top Node E) as (u & Tail & Lu & Gu & Cu & Mu).
destruct(seq_done _ _ _ _ Tail) as (v & Call & Assign).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & p & ls & sh & ret & z & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "cf");Var Local(strlit "child")]=Some vs) in Args;
cbn [extra.OPT_MMAP eval] in Args;rewrite Lu,Cf,Node in Args;injection Args as <-.
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord q;ValWord node]=Some(p,(ls,sh))) in Look.
unfold lookup_code in Look;rewrite Cu,C,begin_lookup_fields in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Fr:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu;exact Hp).
pose proof(begin_preserves_separated entry z hp q ret (eq_trans Cu C) H Bounded (proj1 Fr) Run) as Rest.
destruct(assignment_state _ _ _ _ Assign) as (value & Val & ->).
change(FLOOKUP(locals u)(strlit "cf")=Some value) in Val;rewrite Lu,Cf in Val;injection Val as <-.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Cells:forall off,off=0 \/off=8 ->memory z(q+n2w off)%w=written_value q(child_header parent node)(q+n2w off)%w(memory s(q+n2w off)%w)).
{ intros off Alt;rewrite Rest;try (unfold outside_compact_heap;right;rewrite frame_slot_offset by lia;lia);try (intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia);apply Mu. }
assert(Valid:List.Forall(fun iw:N*word 64=>fst iw<dimword 64)(child_header parent node)) by repeat constructor.
split;[specialize(Cells 0 (or_introl eq_refl));rewrite read_written_offset in Cells by (exact Valid || (vm_compute;reflexivity));rewrite(proj1 WORD_ADD_0) in Cells;exact Cells|split].
- specialize(Cells 8 (or_intror eq_refl));rewrite read_written_offset in Cells by (exact Valid || (vm_compute;reflexivity));exact Cells.
- intros a Outside Away;change(memory z a=memory s a);rewrite Rest;try exact Outside;try (intro Eq;subst a;rewrite frame_slot_offset in Away by lia;lia);change(memory u a=memory s a);rewrite Mu;apply header_outside;assumption.
Qed.

Import Qz35c.
End Qz3a4.

Module Qz3a5.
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
Import Parameters.
Import Qz35c.
Fixpoint packed_rlp_links (m:word 64->word_lab 64) low (frames:list(word 64)):Prop:=match frames with
|[]=>low<=scratchEnd
|q::rest=>low<=w2n q /\q<>n2w 0 /\m q=panSem.Word(parent_of rest) /\packed_rlp_links m(w2n q+48)rest end.
Lemma packed_rlp_space m low frames:packed_rlp_links m low frames ->low+48*N.of_nat(List.length frames)<=scratchEnd.
Proof.
revert low;induction frames as [|q rest IH];intros low Links;[change(low+0<=scratchEnd);rewrite N.add_0_r;exact Links|].
destruct Links as (Base & _ & _ & Tail);specialize(IH _ Tail);cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition walk_slots sp:=(sp-scratchStart)/48.
Definition walk_rank (sp:word 64) (frames:list(word 64)):=1+2*walk_slots(w2n sp)+N.of_nat(List.length frames).
Definition scratch_walk_limit:=1+2*walk_slots scratchEnd.


Definition packed_walk {F} (s:state 64 F) sp frames:=
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s top_key(parent_of frames) /\packed_rlp_links(memory s)(w2n sp)frames.
Lemma packed_walk_rank {F} (s:state 64 F) sp frames:packed_walk s sp frames ->0<walk_rank sp frames<=scratch_walk_limit.
Proof.
intros(_ & Low & _ & Chain);pose proof(packed_rlp_space _ _ _ Chain);unfold walk_rank,scratch_walk_limit,walk_slots;lia.
Qed.
Definition push_or_pop (sp next:word 64)(before after:list(word 64)):Prop:=
(exists q,after=q::before /\w2n next+48<=w2n sp) \/
(exists q,before=q::after /\w2n next<=w2n sp).
Lemma walk_move_decreases sp next before after:scratchStart<=w2n next ->
push_or_pop sp next before after -> walk_rank next after<walk_rank sp before.
Proof.
intros Low [(q & -> & Drop)|(q & -> & Drop)];unfold walk_rank,walk_slots;cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition scratch_walk_sites {F} root (start:state 64 F):=
(forall s,reached root start (While stack_guard rlp_walk) s ->mapped s ->exists sp frames,packed_walk s sp frames) /\
(forall s t sp frames,reached root start (While stack_guard rlp_walk) s ->mapped s ->
packed_walk s sp frames ->trie_loop_on stack_guard s ->clock s<>0 ->evaluate(rlp_walk,dec_clock s)=(None,t) ->
trie_loop_on stack_guard t ->exists next after,packed_walk t next after /\push_or_pop sp next frames after).
Theorem scratch_walk_work {F} root (start:state 64 F):scratch_walk_sites root start ->
reached_budget root start (While stack_guard rlp_walk)
(4+(4+segment_price rlp_walk fill_step_ticks)*scratch_walk_limit).
Proof.
intros (Entry & Step) s r t k Site M Run Good Work;destruct(Entry s Site M) as (sp & frames & Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While stack_guard rlp_walk)st /\mapped st /\
((~trie_loop_on stack_guard st /\j=0) \/exists ptr chain,packed_walk st ptr chain /\j=walk_rank ptr chain)).
eapply N.le_trans with (m:=4+(4+segment_price rlp_walk fill_step_ticks)*walk_rank sp frames);
[|pose proof(packed_walk_rank _ _ _ Layout);nia].
eapply(ranked_fine_work statement_steps stack_guard rlp_walk inv (segment_price rlp_walk fill_step_ticks));
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u (Here & Map & View) Guard NZ Clock Body NT.
assert(On:trie_loop_on stack_guard st) by(exists w;auto).
destruct View as [(Off & _)|(ptr & chain & Stack & ->)];[contradiction|].
split;[intros h H;exact(fill_fine_row (dec_clock st) res u h Map Body NT H)|].
pose proof(packed_walk_rank _ _ _ Stack) as B;destruct res as [exit|];[destruct exit|];try lia.
- exfalso;exact(row_free_sound rlp_walk eq_refl F _ _ Body).
- assert(Next:reached root start(While stack_guard rlp_walk)u) by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(mapped_preserved _ _ _ _ Body Map) as Mu;destruct(classical_dec(trie_loop_on stack_guard u)) as [Active|Off].
+ destruct(Step st u ptr chain Here Map Stack On ltac:(lia) Body Active) as (next & after & Packed & Move).
exists(walk_rank next after);split;[apply walk_move_decreases;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+ exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
End Qz3a5.

Module Qz3a6.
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
Example push_tail_global:call_global_check (strlit "scratch_ptr")(preserves_key (strlit "scratch_ptr") 16) fill_push_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma packed_link_frame m m' frames low lower:lower<=low ->
packed_rlp_links m low frames ->(forall a,low<=w2n a ->m' a=m a) ->
packed_rlp_links m' lower frames.
Proof.
revert low lower;induction frames as [|p rest IH];intros low lower Le Chain Same.
- cbn [packed_rlp_links] in *;lia.
- destruct Chain as (Base & NZ & Link & More);cbn [packed_rlp_links];split;[lia|split;[exact NZ|split;[rewrite Same by lia;exact Link|]]].
apply(IH (w2n p+48));[lia|exact More|intros;apply Same;lia].
Qed.
Theorem packed_child_push {F} (s t:state 64 F) sp fp hp node frames:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
has_word s top_key (parent_of frames) ->packed_rlp_links(memory s)(w2n sp) frames ->
has_word s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n fp ->
evaluate(fill_push_arm,s)=(None,t) ->
exists q,w2n fp<=w2n q /\ w2n q+48<=w2n sp /\ has_word t top_key q /\
packed_walk t q (q::frames) /\
memory t(q+n2w 8)%w=panSem.Word node /\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros C Sp Fp Range Top Stack Child Hp Fit Ordered Run;rewrite fill_push_code in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply(scratch_sized_return (n2w 48) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 48)sp) in *;specialize(Room(proj2 Range));change(w2n q+48<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(strlit "cf")q /\has_word entry top_key (parent_of frames) /\has_word entry(strlit "child")node).
{ unfold entry,top_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(M:memory entry=memory s) by exact Mem.
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }
destruct(initialized_child_links entry u q (parent_of frames) node hp (eq_trans Cz C) (proj1 Q) (proj1(proj2 Q))(proj2(proj2 Q)) H Fit ltac:(lia) ltac:(pose proof(w2n_lt sp);lia) Fill)
as (New & Link & Node & Away).
assert(Outside:forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Away;[rewrite M;reflexivity|unfold outside_compact_heap;lia|lia]. }
exists q;split;[exact Above|split;[exact Room|split;[apply leave_word;[discriminate|exact New]|]]].
split;[|exact(conj Node Outside)].
assert(G:FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals entry)(strlit "scratch_ptr")) by(exact(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 16) fill_push_tail push_tail_global entry u _ (eq_trans Cz C) Fill)).
unfold packed_walk;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[change scratchStart with 2952790016;change(w2n heap_limit) with 2952790016 in Ordered;lia|].
split;[apply leave_word;[discriminate|exact New]|].
change(packed_rlp_links(memory u)(w2n q)(q::frames));split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0) in Above;lia|split;[exact Link|]]].
apply(packed_link_frame (memory s) (memory u) frames (w2n sp) (w2n q+48) Room Stack);intros;apply Outside;auto.
Qed.
End Qz3a6.

Module Qz3a7.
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
Import Qz397 Qz394 Qz393.
Import lemmas.
Definition prepend_header:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local payload_key]fill_buffer.
End Qz3a7.

Module Qz3a8.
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
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz398 Qz38b Qz55 Qz30a.
Definition scan_choices:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq p _))))=>p|_=>panLang.Skip end.
Definition needs_readers:=[strlit "_node_needs_rlp"].
Lemma scan_readonly {F} p (s t:state 64 F) r:arithmetic_body (reader_env needs_readers) p=true ->
code s=guest_table ->evaluate(p,s)=(r,t) ->memory t=memory s.
Proof.
intros Q C E;refine(f_equal fst(arithmetic_body_sound _ (checked_readers_sound needs_readers _) p Q s t r C E));vm_compute;reflexivity.
Qed.
Lemma scan_returns_index {F} (s t:state 64 F):
evaluate(While child_guard child_step,s)=(None,t) ->exists i,has_word t(strlit "i")i.
Proof.
remember(clock s) as fuel eqn:Fuel;revert s t Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t Fuel E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s child_guard) as [[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0))) eqn:Active.
- destruct(clock s=?0) eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s)) as [[r|] mid] eqn:Step.
{ pose proof(ordinary_or_raise_sound child_step eq_refl _ _ _ Step) as Ordinary;destruct r;contradiction || discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step) as Bound;cbn [clock dec_clock set_clock] in Bound.
exact(IH (clock mid) ltac:(lia) mid t eq_refl E).
- injection E as <-;unfold child_guard,truth_word,child_limit in G;cbn [local_arg eval extra.OPT_MMAP] in G.
destruct(FLOOKUP(locals s)(strlit "i")) as [[[i]| |]|] eqn:L;try discriminate G;exists i;exact L.
Qed.

Theorem scan_frame_cell {F} (s t:state 64 F) top a:
code s=guest_table ->has_word s(strlit "top")top ->a<>(top+n2w 16)%w ->
evaluate(scan_choices,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Top Away E.
destruct(if_normal_side _ _ _ _ _ E) as [Ext|Other].
- destruct(if_normal_side _ _ _ _ _ Ext) as [Take|Skip];[|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity].
destruct(seq_done _ _ _ _ Take) as (u & Store & Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(scan_readonly p u t None eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Store) Code) Tail) end.
exact(proj2(proj2(stored_word s u _ (panLang.Const(n2w 1)) _ (n2w 1) (increment_eval s _ top (n2w 16) Top) eq_refl Store)) a Away).
- destruct(if_normal_side _ _ _ _ _ Other) as [Take|Skip];[|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity].
destruct(normal_decl _ _ _ _ _ _ Take) as (v & u & Read & Run & ->).
destruct(seq_done _ _ _ _ Run) as (mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(While child_guard child_step,entry)=(None,mid)) in Loop.
destruct(scan_returns_index entry mid Loop) as (i & Idx).
assert(T:has_word mid(strlit "top")top).
{ unfold has_word;rewrite(framed_sound (strlit "top")(While child_guard child_step) eq_refl _ _ _ Loop I).
unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
change(memory u a=memory s a);rewrite(proj2(proj2(stored_word mid u _ (Var Local(strlit "i")) _ i (increment_eval mid _ top (n2w 16) T) Idx Store)) a Away).
rewrite(scan_readonly (While child_guard child_step) entry mid None eq_refl Code Loop);reflexivity.
Qed.

Import Qz35c Qz4a Qz51.
End Qz3a8.

Module Qz3a9.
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
Import Qz395.
Import Qz19 Qz1c Qz39a Qz2d2 Qz3a8 Qz93.
Lemma finish_lookup_fields:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.



Definition branch_select:=match scan_choices with If _ _ p=>p|_=>panLang.Skip end.
End Qz3a9.

Module Qz3aa.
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
Import Qz397.
Definition offset_key:=strlit "off".


Definition reference_write_loop:=match fill_buffer with
|DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Seq (If _ _ (Dec _ _ _ (Seq p _))) _)))=>p|_=>panLang.Skip end.
Definition write_guard:=Cmp Less(named "j")(panLang.Const(n2w 16)):exp 64.
Definition reference_write_step:=match reference_write_loop with While _ p=>p|_=>panLang.Skip end.
Lemma offset_add {F} (s t:state 64 F) key n m:has_word s offset_key(n2w n) ->has_word s key(n2w m) ->
evaluate(Assign Local offset_key(Op Add[Var Local offset_key;Var Local key]),s)=(None,t) ->
has_word t offset_key(n2w(n+m)).
Proof.
intros Nn Mm E;destruct(assignment_state _ _ _ _ E) as (v & A & ->).
cbn [eval extra.OPT_MMAP] in A;rewrite Nn,Mm in A.
change(Some(@ValWord 64(n2w n+(n2w m+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0),word_add_n2w in A;injection A as <-.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz3aa.

Module Qz3ab.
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
Import Qz3aa.
Definition allocated_through (low:N)(gs:fmap varname(v 64)):=exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\low<=w2n hp<=w2n heap_limit.
Lemma unrelated_heap_floor low gs k v:safe_destination Global k=true ->allocated_through low gs ->allocated_through low(gs |+ (k,v)).
Proof.
intros Safe (hp & H & B);exists hp;split;[|exact B];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma allocator_heap_floor {F} low:@credit_env(allocated_through low) F allocator_only.
Proof.
intros f OK vs pc ls sh L s t value M (hp & Hp & Below & Upper) E;apply bool_decide_spec in OK;subst f.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n value (proj1 M) Arg E) as (p & G & Room & Fit & _ & _ & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in G;rewrite Hp in G;injection G as <-.
exists(heap_next hp n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
Qed.
Lemma helper_heap_floor {F} low:@credit_env(allocated_through low) F fill_credit_table.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) fill_helpers allocator_only (allocator_heap_floor low)). Qed.
Definition workspace_layout {F} (s:state 64 F) floor st pad:=allocated_through floor(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad).
Example reference_preserves_workspaces key:In key[strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key(preserves_key key 16)reference_write_step=true.
Proof. intros [<-|[<-|[]]];vm_compute;reflexivity. Qed.
Example reference_step_checked:arena_check fill_credit_table reference_write_step=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reference_workspace_step {F} (s t:state 64 F) floor st pad:mapped s ->workspace_layout s floor st pad ->
evaluate(reference_write_step,s)=(None,t) ->workspace_layout t floor st pad.
Proof.
intros M (H & S & P) E;split.
- exact(credit_check_sound _ (unrelated_heap_floor floor) _ (helper_heap_floor floor) reference_write_step reference_step_checked s t None M H E Logic.I).
- assert(G:forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) by
(intros key InK;exact(full_globals_sound _ _ (preserves_key_sound _ 16) _ (reference_preserves_workspaces key InK) s t None (proj1 M) E)).
split;rewrite G by(cbn;auto);assumption.
Qed.
End Qz3ab.

Module Qz3ac.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz63.
Open Scope N_scope.

Import Qz197 Qz4f Qz2df Qz2ef Qz2f1 Qz2f0 Qz2db Qz81.
Local Opaque evaluate guest_table.
Import Qz2f2 Qz333 Qz31c Qz319 Qz3ab.
Definition above_floor low (value:option(panSem.v 64)):=exists hp,value=Some(ValWord hp) /\low<=w2n hp<=w2n heap_limit.
Lemma release_above_floor {F} low (s t:state 64 F) w v:has_word s(strlit "m")w ->
low<=w2n w<=w2n heap_limit ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return v),t) ->pointer_property(above_floor low) t.
Proof.
intros W B R;unfold function_body in R;cbn [guestFn_heap_release body] in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body eval lookup_kvar] in R;unfold has_word in W;rewrite W in R.
destruct(is_valid_value _ _ _ _) in R;[|discriminate R];rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R.
destruct(_<=?_) in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn [globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma exception_above_floor {F} low (s t:state 64 F) f ps p rt tag v:
List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code s=guest_table ->pointer_property(above_floor low) s ->
evaluate(p,s)=(Some(Exception tag v),t) ->pointer_property(above_floor low) t.
Proof.
intros In Decl C (hp & Ptr & Range) E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f arena_functions) by(cbv [heap_writers arena_functions List.map List.In] in *;tauto).
apply forallb_forall with(x:=f) in T;[|exact Member];unfold exception_fields in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr") in T;[|left;reflexivity].
exists hp;split;[rewrite(before_exception_sound _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Lemma writer_above_floor {F} low lower f args b ls sh (s:state 64 F):
List.In f heap_writers ->f<>strlit "mem_init" ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->low<=w2n w<=w2n heap_limit) ->
pointer_post(above_floor low) lower b(set_locals ls s).
Proof.
intros In Init Lookup C Marks r t E Ok Threshold Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(writer_exit_sound body false (writer_exits f ps body rt In D) _ _ _ E) as Exits.
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- cbn [heap_writers List.map List.In] in In;destruct In as [<-|[<-|[<-|[]]]];[contradiction| |].
+ assert(A:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ A Lookup) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n v C Arg E) as (hp & P & Room & Fit & _ & _ & G).
destruct Range as (w & Ptr & Below & Upper);rewrite P in Ptr;injection Ptr as ->.
exists(heap_next w n);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
+ destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry Lookup) as (w & _ & W & ->).
refine(release_above_floor low (set_locals ls s) t w v W (Marks _ eq_refl w W) E).
pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock s) in Bound;lia.
- exact(exception_above_floor low (set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Qz3ac.

Module Qz3ad.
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
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Definition heap_observer (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::heap_writers).
Example observer_table:forallb(excluded_entry heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f heap_writers ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate guest_table.
Import Qz333.
Section ReachProperty.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N)(property:option(panSem.v 64)->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis ApplyWriter:forall p s q u,reached root start p s ->enters_heap_writer p s q u ->pointer_post property lower q u.
Theorem pointer_run_post x:reached root start (fst x)(snd x) ->writes_other_heap(fst x)=true ->pointer_post property lower(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ Code _ _ Site) as CurrentCode;apply(pointer_step_post property lower p s CurrentCode Normal).
intros q u Edge;destruct(heap_child_class p s q u Edge CurrentCode Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(ApplyWriter _ _ _ _ Site W).
Qed.
Let Valid p (s:state 64 F):=writes_other_heap p=true /\(lower<=clock s ->pointer_property property s).
Variable observer:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observer writer_family)(functions guestAst)=true.
Let Closed p:=excludes_site observer writer_family p=true.
Lemma pointer_earlier_post p s q u:reached root start p s ->writes_other_heap p=true ->child_run p s q u ->
pointer_post property lower q u.
Proof.
intros Site Pure Edge;destruct(heap_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(pointer_run_post (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(ApplyWriter p s q u Site Writer).
Qed.
Lemma pointer_child p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->pointer_property property u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(pointer_earlier_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem reached_pointer_property:pointer_property property start ->writes_other_heap root=true ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->pointer_property property s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(pointer_child _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observer writer_family Table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step observer writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observer writer_family Table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End ReachProperty.
End Qz3ad.

Module Qz3ae.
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
Import Qz197 Qz2db Qz2f0 Qz1e.
Import Qz2f1 Qz2f2 Qz17b.
Import Qz31b Qz3ac Qz333 Qz3ad Qz31c Qz31e Qz332 Qz318 Qz63.
Import Parameters.
Import Qz319 Qz2ef Qz4f.
Section Floor.
Context {F:Type} (root:prog 64) (start:state 64 F) (low:N).
Definition saved_floor_from lower:=forall p s args b ls sh w,
reached root start p s ->heap_release_call p args ->lower<=clock s ->
Qz81.entry_call s(strlit "heap_release")args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->low<=w2n w<=w2n heap_limit.
Definition captured_floor_from lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[] tail)s ->lower<=clock s ->pointer_property(above_floor low)s.
Lemma saved_floor_follows_capture lower:code start=guest_table ->check_marks [] root=true ->
captured_floor_from(lower+1) ->saved_floor_from lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:captured_before root start(clock s)(ValWord w)).
{ destruct p;cbn [heap_release_call] in Release;try contradiction;destruct Release as [-> ->].
- eapply reached_release_argument;eassumption.
- eapply reached_bound_release_argument;eassumption. }
destruct Old as(st & k & mark_shape & tail & Earlier & Before & Ptr).
destruct(Capt _ _ _ _ Earlier ltac:(lia)) as(hp & P & Bounds).
rewrite P in Ptr;injection Ptr as ->;exact Bounds.
Qed.
Theorem all_saved_floors:
code start=guest_table ->check_marks [] root=true ->
(forall lower,saved_floor_from lower ->captured_floor_from lower) ->
saved_floor_from 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->saved_floor_from lower).
{ induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(path_clock_bound _ _ _ _ Site);lia.
- apply(saved_floor_follows_capture lower C Check);apply Propagate.
apply(IH (fuel-1) ltac:(lia) (lower+1));lia. }
apply(R (clock start+1) 0);lia.
Qed.
Hypothesis Code:code start=guest_table.
Hypothesis NoInit:forall p s args,reached root start p s ->calls_here p(strlit "mem_init")args ->False.
Lemma reachable_floor_writer lower (Saved:saved_floor_from lower) p s q u:
reached root start p s ->enters_heap_writer p s q u ->pointer_post(above_floor low) lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(path_code _ _ Code _ _ Site) as C;pose proof L as Lookup;rewrite C in Lookup.
refine(writer_above_floor low lower f vs q ls sh (dec_clock s) In _ Lookup C _).
- intros ->;exact(NoInit p s args Site Here).
- intros Low -> w M;refine(Saved p s args q ls sh w Site _ _ _ M).
+ destruct p;exact Here.
+ change(lower<=clock s-1) in Low;lia.
+ exists vs;auto.
Qed.
Theorem runtime_heap_floor observer:
forallb(excluded_entry observer writer_family)(functions guestAst)=true ->
check_marks [] root=true ->writes_other_heap root=true ->pointer_property(above_floor low)start ->
forall p s,reached root start p s ->observer p=true ->pointer_property(above_floor low)s.
Proof.
intros Table Marks Pure Init.
assert(Saved:saved_floor_from 0).
{ apply(all_saved_floors Code Marks);intros lower Old k sh tail s Site Bound.
exact(reached_pointer_property root start lower (above_floor low) Code (reachable_floor_writer lower Old)
heap_observer observer_table Init Pure _ _ Site ltac:(reflexivity) Bound). }
intros p s Site Mark;exact(reached_pointer_property root start 0 (above_floor low) Code
(reachable_floor_writer 0 Saved) observer Table Init Pure p s Site Mark (N.le_0_l _)).
Qed.
End Floor.
End Qz3ae.

Module Qz3af.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz380 Qz55 Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Definition mark_output_tail:=copy_fields [(80,208);(88,224)] (panLang.Return(Var Local(strlit "out"))).


Lemma copy_snapshot_cell {F} (s t:state 64 F) di si tail out frame value ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->gas_cell s frame si=panSem.Word value ->
evaluate(copy_fields [(di,si)]tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\gas_cell u out di=panSem.Word value /\
forall addr,addr<>(out+n2w di)%w ->memory u addr=memory s addr.
Proof.
intros O Frame Cell R;destruct(return_after_store _ _ _ _ _ _ R) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & Read);pose proof(known_result_load s frame si v value Frame Cell Read) as ->.
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ out (n2w di) O) Read Store) as (_ & V & Keep).
exists u;exact(conj Tail(conj(proj1(store_keeps_bindings _ _ _ _ Store))(conj V Keep))).
Qed.
Theorem publish_output_marks {F} (s t:state 64 F) out frame scratch saved ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(mark_output_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out /\gas_cell t out 80=panSem.Word scratch /\
exists published,gas_cell t out 88=panSem.Word published /\safe_frame_mark scratch published.
Proof.
intros O Frame S Fm Align Safe Run.
destruct(copy_snapshot_cell s t 80 208 _ out frame scratch ret O Frame S Run) as (u & Tail & L & SS & Keep).
assert(U:has_word u(strlit "out")out) by(unfold has_word;rewrite L;exact O).
assert(B:has_word u(strlit "frame")frame) by(unfold has_word;rewrite L;exact Frame).
assert(V:exists word,gas_cell u frame 224=panSem.Word word /\safe_frame_mark scratch word).
{ destruct(decide((frame+n2w 224)%w=(out+n2w 80)%w)) as [E|D].
- exists scratch;split;[unfold gas_cell;rewrite E;exact SS|].
destruct Safe as (Lo & Hi & _);unfold safe_frame_mark;repeat split;try assumption;lia.
- exists saved;unfold gas_cell;rewrite Keep by exact D;auto. }
destruct V as (word & Cell & Valid).
destruct(copy_snapshot_cell u t 88 224 _ out frame word ret U B Cell Tail) as (last & End & Loc & Mem & Rest).
change(evaluate(panLang.Return(Var Local(strlit "out")),last)=(Some(panSem.Return ret),t)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Loc,U in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|split;[|exists word;exact(conj Mem Valid)]];change(memory last(out+n2w 80)%w=panSem.Word scratch).
rewrite Rest;[exact SS|intro Eq;pose proof(proj1(offset_equal out 80 88 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))Eq);discriminate].
Qed.
End Qz3af.

Module Qz3b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz55 Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Definition before_output_marks:=match result_suffix with Seq a(Seq b _) =>Seq a b|_=>panLang.Skip end.
Example mark_prefix_checked:all_returns(fun _=>false)before_output_marks=true /\writes_local_slots(strlit "out")[72;16;24;8]before_output_marks=true /\
framed(strlit "frame")before_output_marks=true /\framed(strlit "out")before_output_marks=true.
Proof. vm_compute;auto. Qed.
Lemma output_mark_path {F} (s t:state 64 F) ret:evaluate(result_suffix,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(before_output_marks,s)=(None,u) /\ evaluate(mark_output_tail,u)=(Some(panSem.Return ret),t).
Proof.
destruct mark_prefix_checked as (Flow & _);unfold before_output_marks in Flow.
lazymatch eval hnf in result_suffix with Seq ?a(Seq ?b ?q)=>
change(all_returns(fun _=>false)(Seq a b)=true) in Flow;cbn [all_returns] in Flow;apply andb_true_iff in Flow as [Fa Fb];
intro E;change(evaluate(Seq a(Seq b mark_output_tail),s)=(Some(panSem.Return ret),t)) in E;
destruct(seq_return_after a _ s t ret (all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) a Fa) E) as (v & A & Last);
destruct(seq_return_after b _ v t ret (all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) b Fb) Last) as (u & B & Tail);
exists u;split;[change(evaluate(Seq a b,s)=(None,u));rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B|exact Tail] end.
Qed.
Lemma suffix_output_marks {F} (s t:state 64 F) out frame scratch saved ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(result_suffix,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out /\gas_cell t out 80=panSem.Word scratch /\
exists published,gas_cell t out 88=panSem.Word published /\safe_frame_mark scratch published.
Proof.
intros O Fm V M Sep Align Order Run;destruct(output_mark_path _ _ _ Run) as (u & Prefix & End).
destruct mark_prefix_checked as (_ & Foot & Frame & Out).
assert(Keep:forall i,List.In i[208;224] ->gas_cell u frame i=gas_cell s frame i).
{ intros i In;exact(proj2(local_slots_sound _ _ _ Foot s u None out _ O (fun j J=>Sep i j In J) (or_introl eq_refl) Prefix)). }
apply(publish_output_marks u t out frame scratch saved ret).
- unfold has_word;rewrite(framed_sound _ _ Out _ _ _ Prefix I);exact O.
- unfold has_word;rewrite(framed_sound _ _ Frame _ _ _ Prefix I);exact Fm.
- rewrite Keep by (left;reflexivity);exact V.
- rewrite Keep by (right;left;reflexivity);exact M.
- exact Align.
- exact Order.
- exact End.
Qed.
End Qz3b0.

Module Qz3b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Definition output_marks {F} (s:state 64 F) out scratch ret:=
ret=ValWord out /\gas_cell s out 80=panSem.Word scratch /\exists published,gas_cell s out 88=panSem.Word published /\safe_frame_mark scratch published.
Lemma after_result_mark_copies {F} (s t:state 64 F) out frame scratch saved ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(after_copies,s)=(Some(panSem.Return ret),t) ->output_marks t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe E;rewrite(proj1(proj2 result_shape)) in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & value & mid & u & _ & Look & Body & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look) as ->.
assert(M:memory mid=memory s).
{ pose proof(@read_only_sound F (fun _=>false) ltac:(intros f H;discriminate H) (function_body guestFn_frame_state_gas_used) eq_refl
(set_locals ls(dec_clock s)) mid _ C Body) as MG;exact(f_equal fst MG). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(U:has_word entry(strlit "out")out /\has_word entry(strlit "frame")frame)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;assumption).
assert(Cell:forall i,gas_cell entry frame i=gas_cell s frame i) by(intro i;unfold gas_cell;change(memory mid (frame+n2w i)%w=memory s (frame+n2w i)%w);rewrite M;reflexivity).
exact(suffix_output_marks entry u out frame scratch saved ret (proj1 U)(proj2 U) (eq_trans(Cell _)S)(eq_trans(Cell _)A) Sep Align Safe Tail).
Qed.
Lemma copies_leave_marks {F} rows q (s t:state 64 F) out ret:has_word s(strlit "out")out ->
evaluate(copy_fields rows q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(q,u)=(Some(panSem.Return ret),t) /\code u=code s /\locals u=locals s /\
forall a,(forall d i,List.In(d,i)rows ->a<>(out+n2w d)%w) ->memory u a=memory s a.
Proof.
revert s;induction rows as [|[d i] rows IH];intros s O Run.
- exists s;repeat split;auto.
- destruct(return_after_store _ _ _ _ _ _ Run) as (mid & W & T).
destruct(stored_value _ _ _ _ W) as (x & Read);destruct(scalar_load_word s _ x Read) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ out (n2w d) O) Read W) as (_ & _ & Keep).
pose proof(proj1(store_keeps_bindings _ _ _ _ W)) as L.
assert(Out:has_word mid(strlit "out")out) by(unfold has_word;rewrite L;exact O).
destruct(IH mid Out T) as (u & Q & C & Loc & Other).
exists u;split;[exact Q|split;[exact(eq_trans C(evaluate_code_invariant _ _ _ _ W))|split;[exact(eq_trans Loc L)|]]].
intros addr Away;rewrite Other;[apply Keep;exact(Away d i (or_introl eq_refl))|intros j n In;exact(Away j n(or_intror In))].
Qed.
Theorem completed_message_marks {F} (s t:state 64 F) out frame scratch saved ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(frame_results,s)=(Some(panSem.Return ret),t) ->output_marks t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe R;rewrite(proj1 result_shape) in R.
destruct(copies_leave_marks _ _ _ _ _ _ O R) as (u & Tail & Cu & Lu & Kept).
assert(Keep:forall i,List.In i[208;224] ->gas_cell u frame i=gas_cell s frame i).
{ intros i I;apply Kept;intros d a In;apply(Sep _ _ I).
cbn [result_copies List.In] in In;repeat destruct In as [E|In];try contradiction;injection E as <- <-;lia. }
apply(after_result_mark_copies u t out frame scratch saved ret (eq_trans Cu C));try (unfold has_word;rewrite Lu;assumption).
- rewrite Keep by (left;reflexivity);exact S.
- rewrite Keep by (right;left;reflexivity);exact A.
- intros i j I J;apply(Sep i j I);cbn [List.In] in J;lia.
- exact Align.
- exact Safe.
- exact Tail.
Qed.
End Qz3b1.

Module Qz3b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz2c2 Qz4a.
Definition collision_stores:=match create_branch with DecCall _ _ _ _ (Seq(If _ p _) _)=>p|_=>Skip end.
Fixpoint write_output (rows:list(N*exp 64)) :prog 64:=match rows with
|[]=>panLang.Return(Var Local(strlit "out"))
|(d,e)::rest=>Seq(Store(increment(strlit "out")(n2w d))e)(write_output rest) end.
Definition collision_rows:list(N*exp 64):=[
(32,Const(n2w 12));(56,panLang.Load One(increment(strlit "msg")(n2w 48)));
(64,panLang.Load One(increment(strlit "msg")(n2w 40)));(40,Var Global(strlit "evm_empty"))].
Example collision_writes:collision_stores=write_output collision_rows.
Proof. reflexivity. Qed.
Lemma output_scalar_writes {F} rows (s t:state 64 F) base ret:
has_word s(strlit "out")base ->empty_word s ->
(forall d e,List.In(d,e)rows ->scalar_field [] e) ->
evaluate(write_output rows,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base /\forall a,(forall d e,List.In(d,e)rows ->a<>(base+n2w d)%w) ->memory t a=memory s a.
Proof.
revert s;induction rows as [|[d e] rest IH];intros s Out Empty Fields Run.
- cbn [write_output] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Out in Run;destruct(_<=?_) in Run;[injection Run as <- <-;auto|discriminate].
- destruct(return_after_store _ _ _ _ _ _ Run) as (mid & W & Tail).
destruct(stored_value _ _ _ _ W) as (v & V).
destruct(scalar_field_value [] s e v ltac:(intros k H;contradiction) Empty (Fields d e(or_introl eq_refl)) V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w d) Out) V W) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ W) as (L & G).
destruct(IH mid ltac:(unfold has_word;rewrite L;exact Out) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(intros j x H;apply(Fields j x(or_intror H))) Tail) as (Ret & Keep).
split;[exact Ret|intros a Away;rewrite Keep;[apply Other;exact(Away d e(or_introl eq_refl))|intros j x H;exact(Away j x(or_intror H))]].
Qed.
Theorem collision_output_marks {F} (s t:state 64 F) base ret :
has_word s(strlit "out")base ->empty_word s ->w2n base+96<=dimword 64 ->
evaluate(collision_stores,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base /\forall i,List.In i[80;88] ->gas_cell t base i=gas_cell s base i.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e H;cbn [collision_rows List.In] in H;repeat destruct H as [E|H];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes _ _ _ _ _ Out Empty Flds Run) as (Ret & Keep).
split;[exact Ret|intros i I;apply Keep;intros d e D Eq].
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn [collision_rows List.In] in D;repeat destruct D as [E|D];try contradiction;injection E as <- <-;auto. }
apply(f_equal w2n) in Eq;cbn [List.In] in I;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz3b2.

Module Qz3b3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz380 Qz55 Qz67 Qz8f Qzf7 Qze7.
Import extra.
Import option.
Import Qz5c Qz381 Qz1da Qze0 Qz320 Qzf7 Qz81 Qz173 Qzc Qz10 Qz11 Qzfc Qz2b Qzc3 Qze3 Qz18.
Import Qz42 Qzdf Qz382 Qz4d Qz67 Qz4f Qzde Qz63 Qz4a.
Import Parameters.
Fixpoint returns_local (key:mlstring) (p:prog 64):bool:=match p with
|panLang.Return(Var Local k)=>bool_decide(k=key)
|Dec k _ _ b|DecCall k _ _ _ b=>bool_decide(k<>key)&&returns_local key b
|Seq p q=>framed key p &&returns_local key p &&returns_local key q
|If _ a b=>returns_local key a && returns_local key b
|_=>all_returns(fun _=>false)p end.
Lemma returns_local_sound {F} key p:returns_local key p=true ->forall (s t:state 64 F) ret out,
has_word s key out ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord out.
Proof.
induction p;cbn [returns_local];intro Q;intros st t ret out Ptr E;
try solve [exfalso;lazymatch type of E with evaluate(?p,_)=_=>exact(@all_returns_sound F (fun _=>false) (fun _=>False) ltac:(intros expr Impossible;discriminate Impossible) p Q st t ret E) end].
- apply Bool.andb_true_iff in Q as (D & B);apply bool_decide_spec in D.
destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & _ & Tail & _);eapply(IHp B);[|exact Tail].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Ptr.
- apply Bool.andb_true_iff in Q as (A & B);apply Bool.andb_true_iff in A as (K & A).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [[r|] u] eqn:Part;[injection E as -> ->;eapply(IHp1 A);eassumption|].
eapply(IHp2 B);[|exact E];unfold has_word;rewrite(framed_sound key p1 K st u None Part Logic.I);exact Ptr.
- apply Bool.andb_true_iff in Q as (A & B);rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply(IHp1 A)|eapply(IHp2 B)];eassumption.
- apply Bool.andb_true_iff in Q as (D & B);apply bool_decide_spec in D.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & x & z & u & _ & _ & _ & Tail & _);eapply(IHp B);[|exact Tail].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Ptr.
- destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Ptr in E;destruct(_<=?_) in E;[injection E as <- _;reflexivity|discriminate E].
Qed.

Definition allocated_result_body:=match message_wrapper with Seq _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example wrapper_allocation:message_wrapper=Seq panLang.Skip (DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)] allocated_result_body) /\
returns_local(strlit "out") allocated_result_body=true.
Proof. vm_compute;auto. Qed.
Theorem message_buffer_allocated {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(message_wrapper,s)=(Some(panSem.Return ret),t) ->
exists out,ret=ValWord out /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) /\
(w2n out<=scratchStart ->w2n out+96<=scratchStart).
Proof.
intros C Run;rewrite(proj1 wrapper_allocation) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & value & mid & u & Args & Look & Call & Tail & _).
change(Some [ValWord(n2w 96:word 64)]=Some vs) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry (strlit "n")(n2w 96)) by reflexivity.
destruct(heap_alloc_return entry mid (n2w 96) value C N Call) as (out & Heap & Room & Hi & -> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>assert(Ptr:has_word st (strlit "out")out) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) end.
pose proof(returns_local_sound _ _ (proj2 wrapper_allocation) _ _ _ out Ptr Tail) as Ret.
exists out;split;[exact Ret|split;[exact Heap|intro Low]].
specialize(Room Low);change(w2n out+96<=w2n(heap_next out(n2w 96))) in Room;exact(N.le_trans _ _ _ Room Hi).
Qed.
End Qz3b3.

Module Qz3b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz380 Qz55 Qz67 Qz8f Qzf7 Qze7.
Import extra.
Import option.
Import Qz5c Qz381 Qz1da Qze0 Qz320 Qzf7 Qz81 Qz173 Qzc Qz10 Qz11 Qzfc Qz2b Qzc3 Qze3 Qz18.
Import Qz42 Qzdf Qz382 Qz4d Qz67 Qz4f Qzde Qz63 Qz4a.
Import Parameters.
Import Qz3b3.
Definition keeps_return {F} key (p:prog 64):=forall (s t:state 64 F) r w,has_word s key w ->
evaluate(p,s)=(r,t) ->match r with None=>has_word t key w|Some(panSem.Return v)=>v=ValWord w|_=>True end.

Lemma catch_keeps_return {F} key tag name h f args:key<>name ->@keeps_return F key h ->
@keeps_return F key (Call(Some(None,Some(tag,(name,h))))f args).
Proof.
intros D IH s t r w P E;destruct r as [res|];[destruct res;try exact Logic.I|].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all:destruct(extra.OPT_MMAP _ _);[|discriminate E].
all:destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E].
all:destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(pc,_)) as [[out|] z] eqn:B;[destruct out|];try discriminate E.
all:try solve[destruct(negb _) in E;try discriminate E;injection E as <-;exact P].
all:destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
all:lazymatch type of E with evaluate(_,?st)=(?r,_)=>apply(IH st t r w);[|exact E] end;
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P.
Qed.
Fixpoint checked_return depth key (p:prog 64):bool:=
if returns_local key p && framed key p then true else
match depth with O=>false|S d=>match p with
|Seq a b|If _ a b=>checked_return d key a && checked_return d key b
|Dec k _ _ q|DecCall k _ _ _ q=>bool_decide(key<>k)&&checked_return d key q
|Call(Some(None,Some(_,(k,q)))) _ _=>bool_decide(key<>k)&&checked_return d key q
|_=>false end end.
Lemma checked_return_sound {F} depth key p:checked_return depth key p=true ->@keeps_return F key p.
Proof.
revert p;induction depth as [|d IH];intros p;cbn [checked_return];destruct(returns_local key p && framed key p)%bool eqn:Fast.
1,3:intros _ st t r w P Run;apply Bool.andb_true_iff in Fast as (A & B);destruct r as [res|];[destruct res;try exact Logic.I;eapply returns_local_sound;eassumption|unfold has_word;rewrite(framed_sound _ _ B _ _ _ Run Logic.I);exact P].
- discriminate.
- destruct p;try discriminate.
+ intros Q;apply Bool.andb_true_iff in Q as (D & Q);apply bool_decide_spec in D.
intros st t r w P Run;destruct r as [res|];[destruct res;try exact Logic.I|].
* destruct(returned_decl _ _ _ _ _ _ _ Run) as (newval & u & _ & R & _);eapply(IH _ Q _ _ (Some(panSem.Return _)) w);[|exact R].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
* destruct(normal_decl _ _ _ _ _ _ Run) as (newval & u & _ & R & ->);apply leave_word;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
+ intros Q;apply Bool.andb_true_iff in Q as (A & B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [[o|] u] eqn:L;[injection Run as <- <-;exact(IH _ A _ _ _ _ P L)|exact(IH _ B _ _ _ _ (IH _ A _ _ None _ P L) Run)].
+ intros Q;apply Bool.andb_true_iff in Q as (A & B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e) as [[[b]| |]|];try solve[injection Run as <- <-;exact Logic.I].
destruct(negb _);[exact(IH _ A _ _ _ _ P Run)|exact(IH _ B _ _ _ _ P Run)].
+ destruct o as [[[dst|][[tag [name h]]|]]|];try discriminate;intro Q;apply Bool.andb_true_iff in Q as (D & Q);apply catch_keeps_return;[apply bool_decide_spec in D;exact D|apply IH,Q].
+ intro Q;apply Bool.andb_true_iff in Q as (D & Q);apply bool_decide_spec in D;intros st t r w P Run.
destruct r as [res|];[destruct res;try exact Logic.I|].
* destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & newval & z & u & _ & _ & _ & R & _);eapply(IH _ Q _ _ (Some(panSem.Return _)) w);[|exact R].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
* destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & newval & z & u & _ & _ & _ & R & ->);apply leave_word;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
Qed.

Definition opened_child_tail:=match function_body guestFn_frame_open with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition process_child_tail:=match process_body with Seq _ (Seq _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ q))))=>q|_=>panLang.Skip end.
Example child_return_checks:checked_return 12 (strlit "child") opened_child_tail=true /\checked_return 12 (strlit "child") process_child_tail=true.
Proof. vm_compute;auto. Qed.
Definition frame_arena {F} (s:state 64 F):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\w2n fp<=w2n sp /\w2n sp<=scratchEnd.
Lemma open_returns_record {F} (s t:state 64 F) ret:
code s=guest_table ->frame_arena s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists frame,ret=ValWord frame /\frame_record frame.
Proof.
intros C (fp & sp & Fp & Sp & Low & Order & High) E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & z & _ & Bind & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & rt & v & mid & u & _ & Look & Call & Tail & _).
assert(D:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(mapped_body st _ _ _ _ _ _ _ _ C D Look) as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
destruct(frame_new_record en mid fp sp v C Fp Sp Low Order High Call) as (frame & -> & Record & _).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(checked_return_sound 12 (strlit "child") opened_child_tail
(proj1 child_return_checks) st u (Some(panSem.Return ret)) frame ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) end.
Qed.

Theorem process_returns_record {F} (s t:state 64 F) ret:code s=guest_table ->frame_arena s ->
evaluate(process_body,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame /\frame_record frame.
Proof.
intros C Arena E;cbv [process_body function_body guestFn_process_message body] in E;lazymatch type of E with evaluate(Seq ?p _,_) = _=>set(gate:=p) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(gate,s)) as [[r|] a] eqn:Guard.
{ injection E as -> ->;exfalso;exact(@all_returns_sound F (fun _=>false) (fun _=>False) ltac:(intros expr Bad;discriminate Bad) gate eq_refl s t ret Guard). }
unfold gate in Guard;rename E into Next.
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard.
lazymatch type of Guard with context[eval s ?g]=>destruct(eval s g) as [[[w]| |]|] eqn:Test;try discriminate Guard end.
destruct(negb _) in Guard.
{ rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;repeat match type of Guard with context [match ?x with _=>_ end]=>destruct x eqn:? in Guard end;discriminate Guard. }
rewrite(evaluate_eqn panLang.Skip) in Guard;injection Guard as <-.
rewrite evaluate_eqn in Next;cbn [evaluate_body] in Next;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Next.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (pv & z & _ & B & _).
destruct(returned_decl _ _ _ _ _ _ _ B) as (cv & z' & _ & Bind & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & rt & v & mid & u & _ & Look & Call & Tail & _).
assert(D:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by (vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(mapped_body st _ _ _ _ _ _ _ _ C D Look) as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
destruct(open_returns_record en mid v C Arena Call) as (frame & -> & Record).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(checked_return_sound 12 (strlit "child") process_child_tail
(proj2 child_return_checks) st u (Some(panSem.Return ret)) frame ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) end.
Qed.
End Qz3b4.

Module Qz3b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz3b4 Qzef Qzde.
Definition child_binding (name:mlstring)(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "child" /\f=name)|_=>false end.
Definition creation_body:=function_body guestFn_process_create_message.
Definition lookup_child name root:=match prefix_target(child_binding name)[] root with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition creation_child_tail:=lookup_child(strlit "process_message") creation_body.
Example creation_child_site:prefix_target(child_binding(strlit "process_message"))[]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.
Example creation_returns_child:checked_return 12(strlit "child") creation_child_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma returning_bind_shape {F} key fn es q (s t:state 64 F) ret vs pc ls rt v z:
evaluate(DecCall key One fn es q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=One.
Proof.
intros E A L B;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,B in E;destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as (X & Y);apply bool_decide_spec in X,Y;auto.
Qed.
Lemma bind_tail_memory {F} k sh fn args q (s t:state 64 F) ret vs b ls rt val mid last:
evaluate(DecCall k sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(q,set_var k val(set_locals(locals s)mid))=(Some(panSem.Return ret),last) ->memory t=memory last.
Proof.
intros E A L B Q;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs2 & b2 & l2 & r2 & v2 & m2 & u & A2 & L2 & B2 & Q2 & ->).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-;rewrite Q in Q2;injection Q2 as <-;reflexivity.
Qed.
Theorem message_child_origin {F} root (start s t:state 64 F) p name args ps callee tail ret:
code s=guest_table ->reached root start p s ->
prefix_target(child_binding name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP guest_table name=Some(ps,(callee,One)) ->checked_return 12(strlit "child") tail=true ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists child entry mid body_start last,ret=ValWord child /\reached root start callee entry /\
evaluate(callee,entry)=(Some(panSem.Return(ValWord child)),mid) /\reached root start tail body_start /\
memory body_start=memory mid /\evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C Site Prefix D Check Run;destruct(checked_prefix_path _ _ _ _ Prefix _ _ _ _ _ Site Run) as (b & end_ & P & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E) as (post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E) as (vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
assert(Cb:code b=guest_table) by (rewrite(reached_code _ _ _ _ At),<-(reached_code _ _ _ _ Site);exact C).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb D L) as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body)) as (child & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(body_start:=st) in * end.
pose proof(checked_return_sound 12(strlit "child") tail Check body_start last (Some(panSem.Return ret)) child ltac:(unfold body_start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Exec) as Eq.
exists child,(set_locals ls(dec_clock b)),mid,body_start,last;split;[exact Eq|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Exec|]]]]]].
pose proof(f_equal fst Data) as M;change(memory t=memory end_) in M;rewrite M.
exact(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
End Qz3b5.

Module Qz3b6.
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
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz32b.
Definition parent_cont_bind:=Dec(strlit "parent_cont") One (Var Global(strlit "cur_cont")) root_open.
Definition parent_bind:=Dec(strlit "parent") One (Var Global(strlit "ev")) parent_cont_bind.
Definition guarded_open:=Seq panLang.Skip parent_bind.
Definition depth_guard:=Cmp asm.Lower (Const(n2w 1024))(panLang.Load One(Op asm.Add [loc "msg";Const(n2w 128)])).
Definition depth_guard_command:=If depth_guard (Raise(strlit "EvmErr")(Const(n2w 7))) panLang.Skip.
Definition root_open_header(p:prog 64):=match p with DecCall _ _ f [_;Const w] _=>bool_decide(f=strlit "frame_open") &&bool_decide(w=n2w 0)|_=>false end.
Definition cont_header(p:prog 64):=match p with Dec _ _ _ b=>root_open_header b|_=>false end.
Definition parent_header(p:prog 64):=match p with Dec _ _ _ b=>cont_header b|_=>false end.
Definition guard_header(p:prog 64):=match p with Seq panLang.Skip b=>parent_header b|_=>false end.
Example root_parent_chain:
sole_parent root_open_header parent_cont_bind /\sole_parent cont_header parent_bind /\
sole_parent parent_header guarded_open /\sole_parent guard_header process_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque root_open.
Lemma depth_guard_state {F}(s t:state 64 F):evaluate(depth_guard_command,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [depth_guard_command evaluate_body];destruct(eval s depth_guard) as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn [evaluate_body eval];intro E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v in E end;congruence.
Qed.
End Qz3b6.

Module Qz3b7.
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
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Definition invokes_name fn (p:prog 64):=match p with Call _ f _ | DecCall _ _ f _ _=>bool_decide(f=fn)|_=>false end.
Definition message_named fn (f:funname):=bool_decide(f=fn).
Definition process_header(p:prog 64):=match p with Seq(If (Cmp asm.Lower (Const w) _) (Raise _ _) _) (Seq panLang.Skip (Dec k _ _ _))=>
bool_decide(w=n2w 1024) &&bool_decide(k=strlit "parent")|_=>false end.
Definition creation_header(p:prog 64):=match p with DecCall k _ f [] (Dec d _ _ (Seq (Call _ g _) _))=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&bool_decide(d=strlit "target") &&bool_decide(g=strlit "destroy_storage")|_=>false end.
Definition route_header(p:prog 64):=match p with Seq panLang.Skip (DecCall k _ f [Const n] (Seq (Call _ g _) (Dec d _ _ _)))=>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) &&bool_decide(g=strlit "memzero") &&bool_decide(d=strlit "frame")|_=>false end.
Definition plain_route f:=Call(Some(Some(Local,strlit "frame"),None))f[loc "msg"].
Definition create_route:=DecCall(strlit "child")One(strlit "process_message")[loc "msg"]creation_child_tail.
Definition system_route:=match prefix_target process_message_binding [] (function_body guestFn_process_unchecked_system_transaction) with Some q=>q|None=>panLang.Skip end.
Definition route_sites fn:=guest_sites(invokes_name fn) Qz1e.entry_call.
Definition caller_catalogue mark fn body (arg:mlstring) (sites:list(prog 64)):=
origins_checked mark no_origin (message_named fn) /\mark body=true /\mark Qz1e.entry_call=false /\
excludes_site(disallowed_parent mark no_origin)(fun _=>true) Qz1e.entry_call=true /\
FLOOKUP guest_table fn=Some([(strlit "msg",One)],(body,One)) /\route_sites fn=sites /\
List.Forall(fun site=>calls_here site fn [Var Local arg])sites.
Example process_callers:caller_catalogue process_header (strlit "process_message") process_body (strlit "msg") [create_route;plain_route(strlit "process_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example creation_callers:caller_catalogue creation_header (strlit "process_create_message") creation_body (strlit "msg") [plain_route(strlit "process_create_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example route_callers:caller_catalogue route_header (strlit "process_message_call") (function_body guestFn_process_message_call) (strlit "m") [system_route;invoke_message].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Local Opaque guest_table guestAst.
End Qz3b7.

Module Qz3b8.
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
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz32b.
Inductive lexical_edge:=seq_first|seq_second|conditional_yes|conditional_no|declaration_tail|binding_tail.
Definition descend (d:lexical_edge)(p:prog 64):option(prog 64):=match d,p with
|seq_first,Seq a _|seq_second,Seq _ a|conditional_yes,If _ a _|conditional_no,If _ _ a
|declaration_tail,Dec _ _ _ a|binding_tail,DecCall _ _ _ _ a=>Some a|_,_=>None end.
Fixpoint path_mark (ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):=match ds with
|[]=>mark p|d::rest=>match descend d p with Some q=>path_mark rest mark q|None=>false end end.
Fixpoint unique_route (ds:list lexical_edge)(mark:prog 64->bool)(p goal:prog 64):Prop:=match ds with
|[]=>p=goal /\mark goal=true
|d::rest=>match descend d p with Some q=>sole_parent (path_mark rest mark) p /\unique_route rest mark q goal|None=>False end end.
Fixpoint follows_route {F} (ds:list lexical_edge)(p:prog 64)(entry:state 64 F)(q:prog 64)(last:state 64 F):Prop:=match ds with
|[]=>p=q /\ entry=last
|d::rest=>exists b u,descend d p=Some b /\child_run p entry b u /\follows_route rest b u q last end.
Lemma unique_mark ds mark p goal:unique_route ds mark p goal ->path_mark ds mark p=true.
Proof.
revert p;induction ds as[|d rest IH];intros p H;cbn [unique_route path_mark] in *;[destruct H as[-> M];exact M|].
destruct(descend d p);[apply IH;exact(proj2 H)|contradiction].
Qed.
Theorem recover_route {F} ds mark body goal(start last:state 64 F):
unique_route ds mark body goal ->code start=guest_table ->reached Qz1e.entry_call start goal last ->
exists entry,reached Qz1e.entry_call start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn [unique_route] in H;destruct(descend d p) as[b|] eqn:Child;[|contradiction].
destruct H as(Parents & Tail).
destruct(IH b Tail C R) as(u & At & Steps).
destruct(recover_sole_parent _ _ _ _ _ Parents C At (unique_mark _ _ _ _ Tail)) as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
End Qz3b8.

Module Qz3b9.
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
Definition cell_nat {F} (s:state 64 F) (p:word 64) off:=
match gas_cell s p off with panSem.Word w=>w2n w end.
Definition runnable_bit {F} (s:state 64 F) ev rec:=
if ((cell_nat s rec 32 =? 0) && negb(cell_nat s ev 104 =? 0))%bool then 1 else 0.
Definition frame_weight {F} (s:state 64 F) (f:word 64*word 64):=
cell_nat s (fst f) 64+cell_nat s (fst f) 192+1+runnable_bit s (fst f) (snd f).
Definition chain_weight {F} (s:state 64 F) fs:=fold_right (fun f n=>frame_weight s f+n) 0 fs.
Inductive spill_chain {F} (s:state 64 F):word 64->word 64->list(word 64*word 64)->Prop:=
| spill_root ev rec:gas_cell s rec 16=panSem.Word(n2w 0) ->spill_chain s ev rec [(ev,rec)]
| spill_child ev rec parent prev kind msg tail: kind<>n2w 0 ->frame_link s rec parent prev kind msg ->
spill_chain s parent prev tail ->spill_chain s ev rec ((ev,rec)::tail).
Definition gas_potential {F} (s:state 64 F) n:=exists ev rec chain,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
spill_chain s ev rec chain /\ n=chain_weight s chain.
Lemma chain_determined {F} (s:state 64 F) ev rec xs:spill_chain s ev rec xs ->
forall ys,spill_chain s ev rec ys ->xs=ys.
Proof.
intro A;induction A;intros ys B;inversion B;subst;unfold frame_link in *;try congruence.
all: repeat match goal with H:_ /\ _ |- _=>destruct H end;try congruence.
f_equal;eapply IHA;repeat match goal with H:memory s _=_, K:memory s _=_ |- _=>rewrite H in K;injection K as <- end.
match goal with H:spill_chain s ?p ?v ?tail |- spill_chain s ?p2 ?v2 ?tail =>replace p2 with p by congruence;replace v2 with v by congruence;exact H end.
Qed.
Lemma potential_determined {F} (s:state 64 F) x y:gas_potential s x ->gas_potential s y ->x=y.
Proof.
intros (a & b & fs & A & B & C & ->) (p & q & gs & P & Q & D & ->).
rewrite A in P;injection P as <-;rewrite B in Q;injection Q as <-;rewrite(chain_determined s _ _ fs C gs D);reflexivity.
Qed.


Lemma potential_positive {F} (s:state 64 F) n:gas_potential s n ->0<n.
Proof.
intros (ev & rec & fs & _ & _ & H & ->);inversion H;subst;
cbn [chain_weight List.fold_right];unfold frame_weight;lia.
Qed.
End Qz3b9.

Module Qz3ba.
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
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Definition selects_frame f (p:prog 64):=match p with Call(Some(Some(Local,k),None))g _=>bool_decide(k=strlit "frame")&&bool_decide(g=f)|_=>false end.
Definition selects_child(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit "child")&&bool_decide(g=strlit "process_message")|_=>false end.
Definition to_dispatch:=[seq_second;binding_tail;seq_second;declaration_tail;seq_first].
Definition to_ordinary:=to_dispatch++[conditional_no].
Definition to_create:=to_dispatch++[conditional_yes;binding_tail;seq_second].
Definition to_child:=[binding_tail;declaration_tail;seq_second;seq_second;seq_second].
Definition route_body:=function_body guestFn_process_message_call.
Example ordinary_route_checked:unique_route to_ordinary (selects_frame(strlit "process_message")) route_body (plain_route(strlit "process_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_route_checked:unique_route to_create (selects_frame(strlit "process_create_message")) route_body (plain_route(strlit "process_create_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example child_route_checked:unique_route to_child selects_child creation_body create_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz3ba.

Module Qz3bb.
Import Base Classical.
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
Import Qzfd Qz50.
Definition clear_store byte k:prog 64:=if byte:bool then StoreByte(copy_address k)(panLang.Const(n2w 0)) else Store(copy_address k)(panLang.Const(n2w 0)).
Inductive clear_block (d:N):prog 64->Prop:=
| clear_advance:clear_block d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| clear_write byte k tail:k<d -> clear_block d tail -> clear_block d (Seq(clear_store byte k) tail).
Lemma clear_block_writes {F} d p:clear_block d p -> forall (s t:state 64 F) dst x size,
has_word s (strlit "dst") dst -> has_word s (strlit "i") (n2w x) -> x+d<=size ->
w2n dst+size<=dimword 64 -> evaluate(p,s)=(None,t) -> unchanged_around_bytes s t (w2n dst) size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct (assignment_state _ _ _ _ E) as (? & _ & ->);intros a R;reflexivity.
- destruct (seq_done _ _ _ _ E) as (u & Put & Tail).
pose proof (copy_address_eval s dst x k D X) as A.
assert (Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by (rewrite frame_slot_offset by lia;lia).
assert (Post:locals u=locals s /\ unchanged_around_bytes s u (w2n dst) size).
{ destruct byte;cbn [clear_store] in Put.
- destruct (byte_write_range _ _ _ _ _ _ _ A Inside Put) as (L & _ & O);auto.
- split;[exact(proj1(store_keeps_bindings _ _ _ _ Put))|intros a R].
destruct(stored_word _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) A eq_refl Put) as (_ & _ & Other);apply Other;intros ->;lia. }
destruct Post as (L & O);assert (Du:has_word u (strlit "dst") dst) by (unfold has_word;rewrite L;exact D).
assert (Xu:has_word u (strlit "i") (n2w x)) by (unfold has_word;rewrite L;exact X).
intros a Range;rewrite (IHclear_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_clear_block:=first [apply clear_advance|
lazymatch goal with |-clear_block _ (Seq (StoreByte (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (clear_write _ true k)
| |-clear_block _ (Seq (StoreByte _ _) _)=>apply (clear_write _ true 0)
| |-clear_block _ (Seq (Store (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (clear_write _ false k)
| |-clear_block _ (Seq (Store _ _) _)=>apply (clear_write _ false 0) end;[lia|check_clear_block]].
Lemma clear_loop_segment {F} dst size full d p :
clear_block d p -> store_body p=true -> counter_effect (strlit "i") p=Some d ->
counter_effect (strlit "dst") p=Some 0 -> counter_effect (strlit "n") p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+size<=dimword 64 ->
@copy_segment F dst size (While (chunk_guard (strlit "i") (strlit "n") d full) p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t (x & Bound & Cur & D).
remember (size-x) as rem;revert x Heqrem s t Bound Cur D.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite (chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct (N.leb_spec (x+d) size) as [Go|Done].
2:{ injection E as <-;split;[exists x;auto|intros a R;reflexivity]. }
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof (stores_finish p (dec_clock s) Ordinary) as R;rewrite B in R;destruct r;contradiction || discriminate E. }
destruct Cur as [I Narg];pose proof (clear_block_writes d p Shape (dec_clock s) u dst x size D I Go Cap B) as Mem.
pose proof (counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
pose proof (counter_effect_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B in D';cbn [effect_post] in D';rewrite (proj1 WORD_ADD_0) in D'.
pose proof (counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B in N';cbn [effect_post] in N';rewrite (proj1 WORD_ADD_0) in N'.
destruct (IH (size-(x+d)) ltac:(lia) (x+d) eq_refl u t Go (conj I' N') D' E) as (C & M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Lemma cleared_range {F} (s t:state 64 F) dst size ret :
has_word s (strlit "dst") dst -> has_word s (strlit "n") (n2w size) ->
size+32<dimword 64 -> w2n dst+size<=dimword 64 ->
evaluate(function_body guestFn_memzero,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n dst) size.
Proof.
intros D Len Fit Room E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Run & ->).
set (start:=set_var (strlit "i") (ValWord(n2w 0)) s) in Run.
assert (C:copy_cursor start dst size) by (exists 0;split;[lia|];unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (unchanged_around_bytes start last (w2n dst) size).
eapply (copy_prefix_tail dst size);[| |exact C|exact Run].
2:{ apply copy_prefix_tail;[|apply copy_prefix_tail;[|intros st en v _ R;rewrite (return_zero_state _ _ _ R);intros a H;reflexivity]].
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (clear_loop_segment dst size true 8)|apply (clear_loop_segment dst size false 1)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room]. }
apply copy_prefix_if,copy_prefix_seq.
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (clear_loop_segment dst size true 32)|apply (clear_loop_segment dst size true 8)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End Qz3bb.

Module Qz3bc.
Import Base Classical.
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
Import Qzfd Qz50.
Import Qz3bb Qza1 Qz16a Qz86 Qz156.
Import Qz54.
Lemma memzero_keeps_globals {F}:@Qz86.global_frame F (function_body guestFn_memzero).
Proof. apply global_frame_decl;repeat first[apply global_frame_seq|apply global_frame_if|apply (@while_preserves_observation F _ globals)|apply elementary_globals;reflexivity]. Qed.
Definition dynamic_clear dst len:prog 64:=Call(Some(None,None))(strlit "memzero")[dst;len].
Lemma dynamic_clear_range {F} (s t:state 64 F) dst len base size:
code s=guest_table ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n base+size<=dimword 64 ->evaluate(dynamic_clear dst len,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n base) size.
Proof.
intros C D N Fit Room E;rewrite evaluate_eqn in E;cbn [dynamic_clear evaluate_body extra.OPT_MMAP] in E;rewrite D,N in E.
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite C,memzero_lookup_region in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_memzero,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as <-].
split;[reflexivity|split].
- exact(memzero_keeps_globals entry u _ C R).
- exact(cleared_range entry u base size _ eq_refl eq_refl Fit Room R).
Qed.
End Qz3bc.

Module Qz3bd.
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
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz1b3 Qz1bd Qz54 Qz2c Qzc Qz40.
Local Opaque guest_table evaluate.
Lemma charge_return_domain {F} (s t:state 64 F) ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Ev E;destruct(classical_dec(memaddrs s(ev+n2w 64)%w)) as [Dom|Bad];[exact Dom|].
assert(G:eval s(gas_load(strlit "ev")64)=None).
{ unfold gas_load;cbn [eval];rewrite(gas_address_eval s _ _ _ Ev);cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold function_body in E;cbn [guestFn_charge_gas body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;match type of E with context [eval s ?x]=>change x with (gas_load(strlit "ev")64) in E end;rewrite G in E;discriminate.
Qed.
Theorem returned_jump_domain {F} (s t:state 64 F) ev j:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
event_step(dec_clock s)t(opcode_returned(n2w 91)j) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Code Ev (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(dispatch_route_sound _ _ _ jumpdest_route en Op) as (_ & Route & _);rewrite Route in Run.
destruct(nullary_leaf_returns _ _ en z rv Code jumpdest_lookup Run) as (r & u & Body & _).
unfold function_body in Body;cbn [guestFn_op_jumpdest body] in Body.
destruct(literal_call_then_return _ _ _ _ _ _ (set_locals FEMPTY (dec_clock en)) _ _ Code (proj1 jumpdest_lookups) Body) as (v & mid & Debit & _).
exact(charge_return_domain _ mid ev v (Ev:FLOOKUP(globals(set_locals (one_arg "amount") (dec_clock(set_locals FEMPTY(dec_clock en)))))(strlit "ev")=Some(ValWord ev)) Debit).
Qed.
End Qz3bd.

Module Qz3be.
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
Import Qz2e2 Qz2ea.
Import Qz3b9 Qz2ec Qzf2 Qzd4.
Definition record_offsets:list N:=[0;8;16;32;40].
Definition gas_offsets:list N:=[64;104;192].
Definition protected_offsets (p:word 64) (offsets:list N) (P:word 64->Prop):=
forall i,List.In i offsets ->P (p+n2w i)%w.
Definition frame_footprint (f:word 64*word 64) (P:word 64->Prop):=
protected_offsets(fst f) gas_offsets P /\ protected_offsets(snd f) record_offsets P.
Definition chain_footprint fs P:=forall f,List.In f fs ->frame_footprint f P.
Lemma weight_footprint {F} (s t:state 64 F) f P:frame_footprint f P ->
(forall a,P a ->memory t a=memory s a) ->frame_weight t f=frame_weight s f.
Proof.
intros [E C] Safe;unfold frame_weight,runnable_bit,cell_nat,gas_cell.
repeat rewrite Safe by(first [apply E|apply C];cbv [gas_offsets record_offsets List.In];tauto);reflexivity.
Qed.
Lemma total_footprint {F} (s t:state 64 F) fs P:chain_footprint fs P ->
(forall a,P a ->memory t a=memory s a) ->chain_weight t fs=chain_weight s fs.
Proof.
induction fs as [|f fs IH];intros Cells Safe;[reflexivity|].
change(frame_weight t f+chain_weight t fs=frame_weight s f+chain_weight s fs).
rewrite(weight_footprint s t f P (Cells f (or_introl eq_refl)) Safe);f_equal.
apply IH;[intros p I;exact(Cells p (or_intror I))|exact Safe].
Qed.
Lemma transport_spill_chain {F} (s t:state 64 F) ev rec fs P:
spill_chain s ev rec fs ->
(forall f,List.In f fs ->protected_offsets (snd f) record_offsets P) ->
(forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold gas_cell in *;rewrite Safe;[assumption|exact(Fields (ev,rec)(or_introl eq_refl) 16 ltac:(cbv [record_offsets List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f (or_intror I))|exact Safe]].
unfold frame_link,gas_cell in *;specialize(Fields (ev,rec) (or_introl eq_refl));cbn [snd] in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite (proj1 WORD_ADD_0) in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv [record_offsets List.In];tauto);assumption.
Qed.
End Qz3be.

Module Qz3bf.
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
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz2e2 Qz1b3 Qz1bd Qz81 Qz18 Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Definition inside_frame_effect {F} (s t:state 64 F) (ev:word 64):=
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\
(forall addr,outside_live_frame ev addr ->memory t addr=memory s addr).


Theorem stop_frame_effect {F} (s t:state 64 F) ev k:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->
event_step(dec_clock s)t(opcode_returned(n2w 0) k) ->inside_frame_effect s t ev.
Proof.
intros C Ev Room E;destruct(stop_event_cells s t k ev C Ev E) as (G & Safe).
split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|]].
intros addr Out;apply Safe;intros i [<-|[<-|[]]];apply separated_live_slot;try assumption;reflexivity.
Qed.
Theorem jump_frame_effect {F} (s t:state 64 F) ev k:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->
event_step(dec_clock s)t(opcode_returned(n2w 91) k) ->inside_frame_effect s t ev.
Proof.
intros C Ev Room E;pose proof(returned_jump_domain s t ev k C Ev E) as Dom.
destruct E as (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(gas_cell s ev 64) as [reg] eqn:R.
destruct(jump_dispatch_footprint en z ev reg rv k C Op Ev (frame_slot_read en ev 64 reg Ev Dom R) Run Work)
as (after & New & Debit & Cap & Active & Pointer & Writes).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
pose proof(f_equal (@globals 64 F) End) as G;change(globals t=globals z) in G.
split;[rewrite G,Active,Ev;reflexivity|split;[rewrite G;exact Pointer|]].
intros addr Out;rewrite M;apply Writes;intros i [<-|[<-|[<-|[]]]];apply separated_live_slot;try assumption;reflexivity.
Qed.
End Qz3bf.
