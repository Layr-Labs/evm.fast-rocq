From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0005 ProofBatch0028 ProofBatch0004 ProofBatch0009 ProofBatch0021 ProofBatch0002 ProofBatch0025 ProofBatch0012 ProofBatch0023 ProofBatch0026 ProofBatch0008 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0007 ProofBatch0029 ProofBatch0027 ProofBatch0020 ProofBatch0013 ProofBatch0010 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz3c0.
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

Import Qz3c Qz0 Qz22 Qz14.

Import Qz74.
Import Qza3 Qz387 Qz8c Qz75 Qz131 Qz2a0 Qz49 Qz3e Qz2a.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Import Qz2 Qza4 Qz46 Qz1b Qz4d Qz60.
Lemma compact_write_step {F} (s t:state 64 F) dst o len:
has_word s(strlit "dst")dst ->has_word s(strlit "o")o ->w2n o<len ->w2n dst+len<=dimword 64 ->
evaluate(compact_step,s)=(None,t) ->unchanged_around_bytes s t (w2n dst) len.
Proof.
intros D O Below Room Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Addr:eval s(Op Add[Var Local(strlit "dst");Var Local(strlit "o")])=Some(ValWord(dst+o)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite D,O;change(Some(ValWord(dst+(o+n2w 0))%w)=Some(ValWord(dst+o)%w));rewrite (proj1 WORD_ADD_0);reflexivity. }
assert(At:w2n(dst+o)%w=w2n dst+w2n o) by(rewrite <-(n2w_w2n o) at 1;apply frame_slot_offset;lia).
destruct(byte_write_range _ _ s u (dst+o)%w (w2n dst) len Addr ltac:(lia) Store) as (_ & _ & Keep).
destruct(seq_done _ _ _ _ Tail) as (v & A & B).
destruct(assignment_state _ _ _ _ A) as (x & _ & ->);destruct(assignment_state _ _ _ _ B) as (y & _ & ->);exact Keep.
Qed.
Lemma compact_step_counter {F} key delta (s t:state 64 F) w:counter_effect key compact_step=Some delta ->
has_word s key w ->evaluate(compact_step,s)=(None,t) ->has_word t key(w+n2w delta)%w.
Proof. intros Check W Run;pose proof(counter_effect_sound key compact_step _ Check s w W) as Next;rewrite Run in Next;exact Next. Qed.
Lemma compact_write_loop {F} (s t:state 64 F) dst n i o:
has_word s(strlit "dst")dst ->has_word s(strlit "n")n ->has_word s(strlit "i")i ->
has_word s(strlit "o")o ->2*w2n o<=w2n i+2 ->w2n n+2<dimword 64 ->
w2n dst+(w2n n/2+2)<=dimword 64 ->
evaluate(While compact_guard compact_step,s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
remember(clock s) as fuel;revert s t i o Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i o Fuel D Nn I0 O Count Fit Space Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s compact_guard) as [[[w]| | ]|] eqn:G;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0))) eqn:Active;[|injection Run as <-;intros a _;reflexivity].
destruct(lower_true s _ _ _ G ltac:(intro Z;subst w;discriminate Active)) as (idx & lim & Ix & Nx & Less).
unfold has_word in Ix;rewrite I0 in Ix;injection Ix as <-;change(FLOOKUP(locals s)(strlit "n")=Some(ValWord lim)) in Nx;rewrite Nn in Nx;injection Nx as <-.
destruct(clock s=?0) eqn:Empty;[discriminate Run|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in Run.
destruct(evaluate(compact_step,dec_clock s)) as [[r|] mid] eqn:Step;
[pose proof(byte_assign_exit compact_step eq_refl _ _ _ Step);destruct r;contradiction || discriminate Run|].
assert(Off:w2n o<w2n n/2+2) by lia.
pose proof(compact_write_step (dec_clock s) mid dst o _ D O Off Space Step) as First.
pose proof(compact_step_counter (strlit "i") 2 (dec_clock s) mid i eq_refl I0 Step) as NextI.
pose proof(compact_step_counter (strlit "o") 1 (dec_clock s) mid o eq_refl O Step) as NextO.
pose proof(compact_step_counter (strlit "n") 0 (dec_clock s) mid n eq_refl Nn Step) as NextN.
pose proof(compact_step_counter (strlit "dst") 0 (dec_clock s) mid dst eq_refl D Step) as NextD.
rewrite (proj1 WORD_ADD_0) in NextD,NextN.
pose proof(evaluate_clock _ _ _ _ Step) as Clock;cbn [clock dec_clock set_clock] in Clock.
assert(Ratio:2*w2n(o+n2w 1)%w<=w2n(i+n2w 2)%w+2) by(rewrite !frame_slot_offset by lia;lia).
pose proof(IH (clock mid) ltac:(lia) mid t _ _ eq_refl NextD NextN NextI NextO Ratio Fit Space Run) as Later.
intros a Away;rewrite Later by exact Away;exact(First a Away).
Qed.

Import Qz33d Qz199.
Definition compact_first_byte:=match compact_body with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Lemma first_compact_byte {F} (s t:state 64 F) dst len:
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w 0) ->0<len ->
evaluate(compact_first_byte,s)=(None,t) ->unchanged_around_bytes s t (w2n dst) len /\
(exists i,has_word t(strlit "i")i) /\ forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros D I0 Pos E;destruct(if_normal_side _ _ _ _ _ E) as [Even|Odd].
- destruct(byte_write_range (Var Local(strlit "dst")) _ s t dst (w2n dst) len D ltac:(lia) Even) as (Loc & _ & Keep);
split;[exact Keep|split;[exists(n2w 0);unfold has_word;rewrite Loc;exact I0|intros;rewrite Loc;reflexivity]].
- destruct(seq_done _ _ _ _ Odd) as (u & Byte & Assign).
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) len D ltac:(lia) Byte) as (Loc & _ & Keep).
destruct(assignment_state _ _ _ _ Assign) as (v & [= <-] & ->);split;[exact Keep|split;[exists(n2w 1);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence]].
Qed.
Theorem compact_encoding_range {F} (s t:state 64 F) dst n ret:
has_word s(strlit "dst")dst ->has_word s(strlit "n")n ->w2n n+2<dimword 64 ->
w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(compact_body,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
intros D Nn Fit Space E;destruct(returned_decl _ _ _ _ _ _ _ E) as (flag & u & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (i & v & [= <-] & R2 & ->).
lazymatch type of R2 with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;assert(NoEarly:forall(a b:state 64 F) val,evaluate(p,a)<>(Some(panSem.Return val),b)) end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn [evaluate_body] in Early.
destruct(eval a _) as [[[w]| | ]|];try discriminate Early;destruct(negb _) in Early;
lazymatch type of Early with evaluate(?p,_)=_=>exact(byte_assign_exit p eq_refl _ _ _ Early) end. }
destruct(seq_return_after _ _ _ _ _ NoEarly R2) as (before & Setup & Rest).
change(evaluate(compact_first_byte,entry)=(None,before)) in Setup.
assert(De:has_word entry(strlit "dst")dst /\has_word entry(strlit "n")n /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(first_compact_byte _ _ _ (w2n n/2+2) (proj1 De)(proj2(proj2 De)) ltac:(lia) Setup) as (First & (index & Ix) & Other).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (o & z & [= <-] & R3 & ->).
destruct(seq_return_after _ _ _ _ _ (fun a b val Early=>ordinary_while compact_guard compact_step (byte_assign_exit compact_step eq_refl) a b _ Early) R3) as (last & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(row:=st) in * end.
assert(LoopKeys:has_word row(strlit "dst")dst /\has_word row(strlit "n")n /\has_word row(strlit "i")index /\has_word row(strlit "o")(n2w 1)).
{ unfold row,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite(Other(strlit "dst") ltac:(discriminate)),(Other(strlit "n") ltac:(discriminate));unfold has_word in *;intuition. }
destruct LoopKeys as (Dr & Nr & Ir & Or).
pose proof(compact_write_loop row last dst n index (n2w 1) Dr Nr Ir Or ltac:(change(2<=w2n index+2);lia) Fit Space Loop) as Tail.
pose proof(return_local_state _ _ _ _ Ret) as ->.
intros a Away;change(memory last a=memory s a);rewrite Tail by exact Away;exact(First a Away).
Qed.
End Qz3c0.

Module Qz3c1.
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
Import Qz3be.
Definition leaf_value_length:exp 64:=panLang.Load One(increment(strlit "node")(n2w 56)).
Definition leaf_value_ptr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 48)).
Definition leaf_value_sum:=DecCall(strlit "vl")One(strlit "rlp_value_encoded_len")[leaf_value_ptr;leaf_value_length]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "vl")])).





Import Qz3bf.
Definition compact_encode_call:=match compact_length_pair with Seq p _=>p|_=>panLang.Skip end.


Lemma bytes_measure_readonly {F}:@preserves_call F(strlit "rlp_bytes_encoded_len").
Proof. apply(arithmetic_functions_sound 4);vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End Qz3c1.

Module Qz3c2.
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
Definition compact_size_word(n:word 64):word 64:=(word_lsr n 1+n2w 2)%w.
Lemma compact_size_nat n:w2n(compact_size_word n)=w2n n/2+2.
Proof.
assert(H:w2n(word_lsr n 1)=w2n n/2) by(rewrite w2n_lsr;reflexivity).
unfold compact_size_word;rewrite frame_slot_offset;[now rewrite H|rewrite H;pose proof(w2n_lt n);change(dimword 64) with 18446744073709551616 in *;lia].
Qed.
Definition reserve_compact:=match extend_prepare with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Lemma reserved_compact {F} (s t:state 64 F) hp n:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nlen")n ->evaluate(reserve_compact,s)=(None,t) ->
has_word t(strlit "cbuf")hp /\memory t=memory s /\w2n hp+(w2n n/2+2)<=w2n heap_limit /\w2n n+2<dimword 64.
Proof.
intros C Hp Fit Nn E;destruct(assignment_call _ _ _ _ _ E) as (vs & b & ls & rt & val & z & Args & L & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
change(lookup_code(code s)(strlit "alloc")[ValWord(compact_size_word n)]=Some(b,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(heap_alloc_return entry z (compact_size_word n) val C eq_refl Run) as (p & Old & Room & End & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Fit);rewrite compact_size_nat in Room.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Mem|split;[lia|]]].
change(w2n heap_limit) with 2952790016 in End;change(dimword 64) with 18446744073709551616;lia.
Qed.

Local Opaque guest_table.
Theorem compact_call_range {F} (s t:state 64 F) dst n:
code s=guest_table ->has_word s(strlit "cbuf")dst ->has_word s(strlit "nlen")n ->
w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->
evaluate(compact_encode_call,s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
intros C Buf Len Fit Space E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & rt & value & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "node")(n2w 32));Var Local(strlit "nlen");Var Local(strlit "isl");Var Local(strlit "cbuf")]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One _)) as [ptr|];[|discriminate Args].
change(eval s(Var Local(strlit "nlen"))=Some(ValWord n)) in Len;change(eval s(Var Local(strlit "cbuf"))=Some(ValWord dst)) in Buf.
rewrite Len,Buf in Args;destruct(eval s(Var Local(strlit "isl"))) as [leaf|];[|discriminate Args];injection Args as <-.
change(lookup_code(code s)(strlit "nibble_list_to_compact")[ptr;ValWord n;leaf;ValWord dst]=Some(pc,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,measured_lookup_0 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
exact(compact_encoding_range entry z dst n value eq_refl eq_refl Fit Space Run).
Qed.
End Qz3c2.

Module Qz3c3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2a Qz18.
Open Scope N_scope.


Import Qz3e.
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
End Qz3c3.

Module Qz3c4.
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
{ refine(f_equal fst (read_only_sound _ Qz52.no_reads_sound mark eq_refl flag_entry mid None CodeA Mark)). }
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
End Qz3c4.

Module Qz3c5.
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
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3bb Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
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

Import Qz30c.


Lemma header_outside q parent node a old:w2n q+48<=dimword 64 ->(w2n a<w2n q \/w2n q+48<=w2n a) ->
written_value q(child_header parent node)a old=old.
Proof.
intros Room Away;cbn [child_header written_value];repeat match goal with |-context[decide ?p]=>destruct(decide p) as [Eq|?];[subst a;rewrite frame_slot_offset in Away by lia;lia|] end;reflexivity.
Qed.
Lemma begin_lookup_fields:FLOOKUP guest_table(strlit "_node_rlp_begin")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_begin,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End Qz3c5.

Module Qz3c6.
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
End Qz3c6.

Module Qz3c7.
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

Import Qz37e.
End Qz3c7.

Module Qz3c8.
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
Import Parameters.
Import Qz37e.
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
End Qz3c8.

Module Qz3c9.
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
End Qz3c9.

Module Qz3ca.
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
Import Qz3ba Qz3b7 Qz3b6.
Import lemmas.
Definition prepend_header:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local payload_key]fill_buffer.
End Qz3ca.

Module Qz3cb.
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
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3bb Qz3ae Qz51 Qz33d.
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

Import Qz37e Qz46 Qz4d.
End Qz3cb.

Module Qz3cc.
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
Import Qz3b7 Qz3ae Qz51.
Import Qz3b9 Qz3ba.
Import Qz3bb Qz3ca Qz29f.
Import Qz3b8.
Import Qz18 Qz1b Qz3bd Qz30c Qz3cb Qz9a.
Lemma finish_lookup_fields:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.



Definition branch_select:=match scan_choices with If _ _ p=>p|_=>panLang.Skip end.
End Qz3cc.

Module Qz3cd.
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
Definition root_setup := match function_body guestFn__node_rlp_fill with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Seq a (Seq b (Seq c (Seq d _))))) =>
Seq a (Seq b (Seq c d))
| _ => panLang.Skip end.

Example setup_keeps_scratch :
call_global_check (strlit "scratch_ptr") (preserves_key (strlit "scratch_ptr") 16) root_setup=true.
Proof. vm_compute;reflexivity. Qed.

Theorem packed_root_entry {F} (s t:state 64 F) fr node hp:
code s=guest_table ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
evaluate(root_setup,s)=(None,t) ->
packed_walk (set_var top_key (ValWord fr) t) fr [fr] /\
memory t(fr+n2w 8)%w=panSem.Word node /\has_word t(strlit "fr")fr.
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
pose proof(full_globals_sound _ _ (preserves_key_sound _ 16) root_setup setup_keeps_scratch s t _ C Run) as Scratch.
assert(FrT:has_word t(strlit "fr")fr) by(unfold has_word;rewrite(framed_sound (strlit "fr") root_setup eq_refl _ _ _ Run Logic.I);exact Fr).
destruct(seq_done _ _ _ _ Run) as (x & A & R1).
destruct(seq_done _ _ _ _ R1) as (y & B & R2).
destruct(seq_done _ _ _ _ R2) as (u & D & Call).
destruct(header_store s x _ fr 0 (panLang.Const(n2w 0)) (n2w 0) Fr eq_refl A) as (Lx & Gx & Mx).
assert(Fx:has_word x(strlit "fr")fr) by(unfold has_word;rewrite Lx;exact Fr).
assert(Nx:has_word x(strlit "node")node) by(unfold has_word;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8 (Var Local(strlit "node")) node Fx Nx B) as (Ly & Gy & My).
assert(Fy:has_word y(strlit "fr")fr) by(unfold has_word;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16 (panLang.Const(n2w 0)) (n2w 0) Fy eq_refl D) as (Lu & Gu & Mu).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & p & ls & sh & ret & z & Args & Look & Exec & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as <-.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh))) in Look.
unfold lookup_code in Look;rewrite Cu,begin_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(FE:has_word entry(strlit "fr")fr) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(begin_preserves_separated entry z hp fr ret Cu HE Fit FE Exec) as Rest.
assert(End:w2n fr+48<=dimword 64) by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Lo:w2n heap_limit<=w2n fr) by(exact Low).
assert(Cells:forall off,off=0 \/off=8 ->memory z(fr+n2w off)%w=memory u(fr+n2w off)%w).
{ intros off Alt;apply Rest;try(unfold outside_compact_heap;right;rewrite frame_slot_offset by lia;lia);
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Sep:forall i j, i<48 ->j<48 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Root:memory z fr=panSem.Word(n2w 0)).
{ rewrite <-((proj1 WORD_ADD_0) fr) at 1;rewrite Cells by auto;rewrite Mu,My,Mx.
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 0 16 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 0 8 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _);congruence. }
assert(Child:memory z(fr+n2w 8)%w=panSem.Word node).
{ rewrite Cells by auto;rewrite Mu,My.
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 8 16 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _);congruence. }
split;[|exact(conj Child FrT)].
split;[exact(eq_trans Scratch Sp)|split;[exact Low|split]].
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[intro Eq;rewrite Eq in Low;change(2952790016<=0) in Low;lia|exact(conj Root Room)]].
Qed.
End Qz3cd.

Module Qz3ce.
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
Import Qz3cd Qz5f Qz1b0.
Definition walk_allocator f:=bool_decide(f=strlit "alloc" \/ f=strlit "scratch_alloc").
Definition walk_helpers:=fold_left add_arena_routine fill_helpers walk_allocator.
Lemma walk_allocator_sound {F}:@arena_env F walk_allocator.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as [->| ->];[apply alloc_arena_call|].
intros vs pc ls sh Look s t ret M Arenas Run.
destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look) as (n & _ & Arg & ->).
exact(scratch_preserves_arenas (set_locals ls s)t n ret Arenas (proj1 M) Arg Run).
Qed.
Lemma walk_helpers_sound {F}:@arena_env F walk_helpers.
Proof. exact (@fold_arena_env F _ _ (@walk_allocator_sound F)). Qed.
Example walk_arenas_checked:arena_check walk_helpers rlp_walk=true /\arena_check walk_helpers root_setup=true.
Proof. vm_compute;auto. Qed.
Theorem walk_keeps_arenas {F}:@arena_effect F rlp_walk.
Proof. exact(arena_check_sound _ walk_helpers_sound _ (proj1 walk_arenas_checked)). Qed.
Theorem root_setup_keeps_arenas {F}:@arena_effect F root_setup.
Proof. exact(arena_check_sound _ walk_helpers_sound _ (proj2 walk_arenas_checked)). Qed.
End Qz3ce.

Module Qz3cf.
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
Import Qz3cd.
Definition root_begin_call:=match root_setup with Seq _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Theorem initialized_node_operand {F} (s t:state 64 F):code s=guest_table ->
evaluate(root_begin_call,s)=(None,t) ->exists node,has_word s(strlit "node")node.
Proof.
intros C Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as
(vs & p & ls & rt & ret & z & Args & Look & Run & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "fr");Var Local(strlit "node")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;destruct(FLOOKUP(locals s)(strlit "fr")) as [f|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "node")) as [n|] eqn:N;[|discriminate];injection Args as <-.
unfold lookup_code in Look;rewrite C,begin_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & R & _).
lazymatch type of R with eval ?st _=_=>set(entry:=st) in R end.
assert(V:FLOOKUP(locals entry)(strlit "node")=Some n).
{ unfold entry;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
cbn [eval extra.OPT_MMAP] in R;rewrite V in R;destruct n as [[w]| |];try discriminate R.
exists w;exact N.
Qed.
End Qz3cf.

Module Qz3d0.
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
Import Qz3cd.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Definition root_body:=match function_body guestFn__node_rlp_fill with
|DecCall _ _ _ _ (DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition fill_loop_tail:=match root_body with
|Seq _ (Seq _ (Seq _ (Seq _ (Dec _ _ _ p))))=>p|_=>panLang.Skip end.




Import Qz5f.
End Qz3d0.

Module Qz3d1.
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
Definition marks_walk_tail (p:prog 64):=match p with
|Seq(While _ (Dec k _ _ _)) _=>bool_decide(k=strlit "nd")
|_=>false end.

Theorem first_fill_path {F} (s dest:state 64 F):
mapped s ->guest_arenas s ->
caller_path marks_walk_tail fill_loop_tail dest (function_body guestFn__node_rlp_fill) s ->
guest_arenas dest /\exists q node,packed_walk dest q [q] /\memory dest(q+n2w 8)%w=panSem.Word node.
Proof.
intros Map Arenas P;pose proof(proj1 Map) as C;pose proof Arenas as (hp & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & _).
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl P)
as (p & ls & sh & rv & u & (vs & [= <-] & L & _) & Mark & Tail).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark) as [-> ->].
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl Tail)
as (pc & locals0 & rt & v & z & (vs & [= <-] & Look & _) & Alloc & Run).
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code s) in Look;rewrite C,scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
pose proof(mapped_preserved _ _ _ _ Alloc Map) as MapZ.
lazymatch type of Alloc with evaluate(_,?st)=_=>pose proof(scratch_preserves_arenas st z (n2w 48) _ Arenas C eq_refl Alloc) as ArenaZ end.
apply(scratch_sized_return (n2w 48) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p0 & low & Gp & Gf & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0)) in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp) in *;specialize(Room Order);change(w2n q+48<=w2n sp) in Room.
lazymatch type of Run with caller_path _ _ _ _ ?st=>set(entry:=st) in Run end.
assert(Q:has_word entry(strlit "fr")q).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }

lazymatch type of Run with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl Run) as (x & A & P1) end.
lazymatch type of P1 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P1) as (y & B & P2) end.
lazymatch type of P2 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P2) as (u & D & P3) end.
lazymatch type of P3 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P3) as (last & Call & P4) end.
assert(Setup:evaluate(root_setup,entry)=(None,last)).
{ eapply Qz3d0.normal_sequence;[exact A|eapply Qz3d0.normal_sequence;[exact B|eapply Qz3d0.normal_sequence;[exact D|exact Call]]]. }
pose proof(evaluate_code_invariant _ _ _ _ A) as Cx;pose proof(evaluate_code_invariant _ _ _ _ B) as Cy;pose proof(evaluate_code_invariant _ _ _ _ D) as Cu.
destruct(initialized_node_operand u last (eq_trans Cu(eq_trans Cy(eq_trans Cx(eq_trans Cz C)))) Call) as (node & Orig).
assert(Node:has_word entry(strlit "node")node).
{ unfold has_word in *;rewrite (proj1(store_keeps_bindings _ _ _ _ D)),(proj1(store_keeps_bindings _ _ _ _ B)),(proj1(store_keeps_bindings _ _ _ _ A)) in Orig;exact Orig. }
destruct(packed_root_entry entry last q node hp (eq_trans Cz C) Q Node S H Fit
ltac:(lia) ltac:(lia) Setup) as (Packed & Child & Fr).
pose proof(word_path_decl marks_walk_tail fill_loop_tail dest last top_key One (Var Local(strlit "fr")) fill_loop_tail q eq_refl Fr P4) as Final.
pose proof(marked_state marks_walk_tail fill_loop_tail _ _ eq_refl Final) as Eq.
subst dest;split;[exact(root_setup_keeps_arenas entry last None MapZ ArenaZ Setup Logic.I)|];exists q,node;exact(conj Packed Child).
Qed.
End Qz3d1.

Module Qz3d2.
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

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz17e.
Import Qz3af Qz3b0 Qz1ad.
Import Qz3b1 Qz3b2.
Import Qz3b3.
Import Qz14f Qz19.
Definition copy_frontier (dst:word 64):=N.max(w2n dst)(heapEnd+31).
Definition reached_copy_cursor {F} (s:state 64 F) (dst len:word 64):=
exists x,w2n dst+x<=copy_frontier dst /\has_word s(strlit "dst")dst /\has_word s(strlit "n")len /\has_word s(strlit "i")(n2w x).
Lemma bounded_copy_loop {F} g p d dst len:
writes_first p=true ->store_body p=true ->
counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d<=32 ->copy_frontier dst<dimword 64 ->
forall (s t:state 64 F),mapped s ->reached_copy_cursor s dst len ->evaluate(While g p,s)=(None,t) ->
reached_copy_cursor t dst len /\eval t g=Some(ValWord(n2w 0)).
Proof.
intros Head Ordinary Step Dst Len Stride Fit s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t M Cursor E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|] eqn:Guard;try discriminate E.
destruct(negb _) eqn:Go;[|apply Bool.negb_false_iff in Go;apply bool_decide_spec in Go;subst w;injection E as <-;auto].
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as Done;rewrite Body in Done;destruct r;contradiction || discriminate E. }
destruct Cursor as (x & Limit & D & Nn & I).
destruct(first_store_address p (dec_clock s) u Head (proj2 M) Body) as (w' & A & Inside).
rewrite(dst_index_value (dec_clock s) dst (n2w x) D I) in A;injection A as <-;rewrite frame_slot_offset in Inside by lia.
assert(New:reached_copy_cursor u dst len).
{ exists(x+d);split;[unfold copy_frontier;lia|].
pose proof(counter_effect_sound _ p _ Dst (dec_clock s) _ D) as D';pose proof(counter_effect_sound _ p _ Len (dec_clock s) _ Nn) as N';pose proof(counter_effect_sound _ p _ Step (dec_clock s) _ I) as I'.
rewrite Body in D',N',I';cbn [effect_post] in D',N',I';rewrite(proj1 WORD_ADD_0) in D',N';rewrite word_add_n2w in I';auto. }
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
exact(IH (clock u) ltac:(lia) u eq_refl t (mapped_preserved _ _ _ _ Body M) New E).
Qed.

Definition copy_stage {F} dst len p:=@cannot_return F p /\forall (s t:state 64 F),mapped s ->
reached_copy_cursor s dst len ->evaluate(p,s)=(None,t) ->reached_copy_cursor t dst len.
Lemma loop_stage {F} g p d dst len:writes_first p=true ->store_body p=true ->
counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d<=32 ->copy_frontier dst<dimword 64 ->@copy_stage F dst len (While g p).
Proof.
intros H O I D Nn S Fit;split;[apply copy_loop_no_return,O|intros s t M C E;exact(proj1(bounded_copy_loop _ _ _ _ _ H O I D Nn S Fit _ _ M C E))].
Qed.
Lemma optional_copy_stages {F} dst len g p q:@copy_stage F dst len p ->@copy_stage F dst len q ->
@copy_stage F dst len (If g(Seq p q) Skip).
Proof.
intros (Np & P) (Nq & Q);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[|rewrite evaluate_eqn in E;discriminate E].
destruct(seq_return_after _ _ _ _ _ Np E) as (u & _ & B);exact(Nq _ _ _ B).
- intros s t M C E;destruct(if_or_skip _ _ _ _ E) as [(v & _ & _ & Both)| ->];[|exact C].
destruct(seq_done _ _ _ _ Both) as (u & A & B);exact(Q _ _ (mapped_preserved _ _ _ _ A M)(P _ _ M C A) B).
Qed.

Theorem completed_memcpy_length {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->copy_frontier dst<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
w2n dst+w2n len<=copy_frontier dst.
Proof.
intros M D Len Fit E;change(function_body guestFn_memcpy) with (scan_program(strlit "i")(strlit "n")memcpy_parts) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Body & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:reached_copy_cursor start dst len).
{ exists 0;split;[unfold copy_frontier;lia|unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]. }
set(i:=strlit "i");set(n:=strlit "n").
assert(Wide:@copy_stage F dst len (If(alignment_test memcpy_parts)(Seq(chunk i n 32(wide_block memcpy_parts))(chunk i n 8(word_block memcpy_parts))) Skip)).
{ apply optional_copy_stages;[apply(loop_stage _ _ 32)|apply(loop_stage _ _ 8)];try reflexivity;try exact Fit;lia. }
destruct Wide as (No & Wide);destruct(seq_return_after _ _ _ _ _ No Body) as (u & Phase & Rest).
pose proof(Wide start u M C Phase) as Cu;pose proof(mapped_preserved _ start _ _ Phase M) as Mu.
assert(Bytes:@copy_stage F dst len (chunk i n 8(byte_block memcpy_parts))) by (apply(loop_stage _ _ 8);try reflexivity;try exact Fit;lia).
destruct Bytes as (NoByte & Bytes);destruct(seq_return_after _ _ _ _ _ NoByte Rest) as (z & Phase2 & Last).
pose proof(Bytes _ _ Mu Cu Phase2) as Cz;pose proof(mapped_preserved _ _ _ _ Phase2 Mu) as Mz.
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (last_byte memcpy_parts) eq_refl) Last) as (v & LastLoop & _).
destruct(bounded_copy_loop (chunk_guard i n 1 false) (last_byte memcpy_parts) 1 dst len eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(lia) Fit z v Mz Cz LastLoop)
as ((x & Bound & _ & Nv & Iv) & Exit).
change(eval v(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))) in Exit;cbn [eval] in Exit;rewrite Iv,Nv in Exit;cbn [ValWord asm.word_cmp] in Exit;rewrite word_lo_w2n,w2n_n2w,N.mod_small in Exit by lia.
destruct(x <? w2n len) eqn:Less;[discriminate Exit|apply N.ltb_ge in Less;lia].
Qed.
End Qz3d2.

Module Qz3d3.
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
Import Qz5 Qz3 Qz1 Qz13 Qz3f Qz60 Qz58 Qz1b Qz4c Qza4 Qza3 Qz131 Qzd7 Qz46 Qz49 Qz8c Qz5b Qz4b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz3a9 Qz2e Qz2f.
Fixpoint be_width (fuel:nat) (w:word 64):N:=match fuel with
|O=>0|S rest=>if bool_decide(w=n2w 0) then 0 else 1+be_width rest (word_lsr w 8) end.
Lemma exact_be_count {F} (fuel:nat):forall (s t:state 64 F) w n,
has_word s(strlit "v")w ->has_word s(strlit "n")(n2w n) ->w2n w<256^(N.of_nat fuel) ->
evaluate(be_len_loop,s)=(None,t) ->has_word t(strlit "n")(n2w(n+be_width fuel w)).
Proof.
induction fuel as [|fuel IH].
{ intros s t w n W Count B Run;assert(Z:w=n2w 0) by(apply word_eq_w2n;change (w2n w=0);change(w2n w<1) in B;lia);subst w.
unfold be_len_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body nonzero_guard eval] in Run;rewrite W in Run;change((@None (result 64),s)=(None,t)) in Run;injection Run as <-;cbn [be_width];rewrite N.add_0_r;exact Count. }
intros s t w n W Count Bound E;unfold be_len_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body nonzero_guard eval] in E;rewrite W in E;cbn [ValWord asm.word_cmp] in E.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;injection E as <-;cbn [be_width];rewrite Z,N.add_0_r;exact Count.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
assert(Nz:0<w2n w) by (destruct(N.eq_dec(w2n w)0) as [Q|];[assert(w=n2w 0) as Eq by (apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _)) in Eq;congruence|lia]).
assert(Small:w2n(word_lsr w 8)<256^(N.of_nat fuel)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;rewrite Nat2N.inj_succ,N.pow_succ_r' in Bound;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) in *.
destruct(evaluate(b,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(byte_assign_exit b eq_refl _ _ _ Body);destruct r;contradiction || discriminate E. }
pose proof(shift_byte_step (strlit "v") (be_tail guestFn_rlp_be_len) (dec_clock s) w W eq_refl) as V;fold b in V;rewrite Body in V.
pose proof(counter_effect_sound (strlit "n") b 1 eq_refl (dec_clock s) (n2w n) Count) as Inc;rewrite Body in Inc;cbn [effect_post] in Inc;rewrite word_add_n2w in Inc.
cbn [be_width];rewrite Z,N.add_assoc;exact(IH u t _ (n+1) V Inc Small E).
Qed.

Local Opaque be_width.
Theorem exact_be_length {F} (s t:state 64 F) w ret:
has_word s(strlit "v")w ->evaluate(function_body guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(be_width 8 w)).
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & last & [= <-] & Run & ->).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ (Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) a b w eq_refl) Run) as (u & Loop & Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s) in *.
assert(V:has_word start(strlit "v")w) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:has_word start(strlit "n")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(exact_be_count 8 start u w 0 V Nn (w2n_lt w) Loop) as L;change(has_word u (strlit "n")(n2w(be_width 8 w))) in L;remember(be_width 8 w) as size in *.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;rewrite L in Ret;destruct(_ <=? _) in Ret;[injection Ret as -> _|discriminate Ret];reflexivity.
Qed.
End Qz3d3.

Module Qz3d4.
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
Import Qz5 Qz3 Qz1 Qz195 Qz17 Qz3ac Qz3b5 Qz3b1 Qza4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3a9 Qz63.
Import Qz3d3.
Local Opaque be_width.
Definition header_width (w:word 64):=if asm.word_cmp asm.NotLower (n2w 55) w then 1 else 1+be_width 8 w.
Lemma length_guard {F} (s:state 64 F) w:has_word s(strlit "n")w ->
eval s(Cmp asm.NotLower (Const(n2w 55))(loc "n"))=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)w then n2w 1 else n2w 0)).
Proof. intro Nn;cbn [eval loc];rewrite Nn;reflexivity. Qed.
Lemma exact_header_length {F} (s t:state 64 F) len ret:
code s=guest_table ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_header_len body evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?guard]=>assert(G:eval s guard=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0))) by exact(length_guard s len Nn);rewrite G in E end;unfold header_width;destruct(asm.word_cmp asm.NotLower (n2w 55) len);cbn [ValWord] in E.
- rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- _;reflexivity.
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & last & Args & L & Measure & End & _).
cbn [OPT_MMAP eval] in Args;rewrite Nn in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(exact_be_length entry z len val V Measure) as ->;set(n:=be_width 8 len) in *.
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st) in * end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn [eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64 (n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exact(proj1(encoding_return _ _ _ _ _ R End)).
Qed.
Theorem exact_list_length {F} (s t:state 64 F) len ret:code s=guest_table ->has_word s(strlit "payload_len")len ->
evaluate(function_body guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval] in E;rewrite Nn in E;cbn [OPTION_BIND] in E.
assert(Fn:FLOOKUP guest_table(strlit "rlp_header_len")=Some([(strlit "n",One)],(function_body guestFn_rlp_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_header_len,entry)) as [[r|] u] eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
apply(exact_header_length entry u len ret C);[unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End Qz3d4.

Module Qz3d5.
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

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3e Qz3d3 Qz3d4 Qz3ac.
Local Opaque be_width.
Lemma header_payload_result {F} prefix key (s t:state 64 F) n ret:
has_word s(strlit "ll")(n2w n) ->evaluate(sized_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)).
Proof.
intros L E;destruct(after_byte_store _ _ _ _ _ _ E) as (u & Store & Rest).
destruct(returning_sequence (put_be_field key) word_result u t ret eq_refl Rest) as (z & Copy & Ret).
assert(Lz:has_word z(strlit "ll")(n2w n)).
{ unfold has_word;rewrite(framed_sound (strlit "ll") (put_be_field key) eq_refl _ _ _ Copy Logic.I).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;
repeat match type of Store with context[match ?v with _=>_ end]=>destruct v in Store;try discriminate Store end;
injection Store as <-;exact L. }
refine(proj1(encoding_return z t _ _ ret _ Ret)).
cbn [eval loc OPT_MMAP];rewrite Lz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma measured_be_result {F} prefix key (s t:state 64 F) w ret:
code s=guest_table ->has_word s key w ->
evaluate(measured_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+be_width 8 w)).
Proof.
intros C W Long.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Long) as (vs & pc & ls & sh & len & mid & last & Args & Look & Measure & Write & ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs) in Args;cbn [OPT_MMAP loc eval] in Args;rewrite W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(exact_be_length entry mid w len V Measure) as ->.
lazymatch type of Write with evaluate(_,?st)=_=>apply(header_payload_result prefix key st last (be_width 8 w) ret);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Write] end.
Qed.
Theorem written_header_width {F} (s t:state 64 F) len ret:
code s=guest_table ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_write_header body evaluate_body] in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0))) by exact(length_guard s len Nn);rewrite G in E end.
unfold header_width;destruct(asm.word_cmp asm.NotLower (n2w 55) len);cbn [ValWord] in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(evaluate(Seq (StoreByte _ _) _,s)) as [[r|] u] eqn:Short;[injection E as -> ->|].
+ destruct(after_byte_store _ _ _ _ _ _ Short) as (z & _ & R);rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;injection R as <- _;reflexivity.
+ exfalso;destruct(Qz1b.seq_done _ _ _ _ Short) as (z & _ & R);rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;discriminate R.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
exact(measured_be_result (Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n") s t len ret C Nn E).
Qed.
End Qz3d5.

Module Qz3d6.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz3 Qz5 Qz3ac Qz3a9.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.

Import Qza4 Qz3d5 Qz3d4 Qz3d3 Qz3b6.
Theorem exact_list_output {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_len")len ->w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)) /\encoded_range s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D,L in Tail;cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
split;[apply(written_header_width entry z len ret C)|apply(rlp_header_output_range entry z dst len ret C)];try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma be_width_bound fuel w:be_width fuel w<=N.of_nat fuel.
Proof. revert w;induction fuel as [|fuel IH];intro w;[reflexivity|cbn [be_width];rewrite Nat2N.inj_succ;destruct(bool_decide _);[lia|specialize(IH(word_lsr w 8));lia]]. Qed.
Lemma header_width_bounds len:1<=header_width len<=9.
Proof. unfold header_width;pose proof(be_width_bound 8 len);change(N.of_nat 8) with 8 in *;destruct(asm.word_cmp _ _ _);lia. Qed.
End Qz3d6.

Module Qz3d7.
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
Import Qz3d3 Qz3d4 Qz3d6.
Definition bare_octet (n first:word 64):=bool_decide(n=n2w 1) && (first<+n2w 128)%w.
Definition string_width (n first:word 64):=if bare_octet n first then 1 else header_width n+w2n n.
Local Opaque header_width.
Lemma exact_bytes_measure {F} (s t:state 64 F) n first ret:
code s=guest_table ->has_word s(strlit "n")n ->has_word s(strlit "first_byte")first ->
evaluate(function_body guestFn_rlp_bytes_encoded_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(string_width n first)).
Proof.
intros C Nn Fb E;let p:=eval hnf in (function_body guestFn_rlp_bytes_encoded_len) in change(evaluate(p,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if bare_octet n first then n2w 1 else n2w 0))) by
(cbn [eval extra.OPT_MMAP];rewrite Nn,Fb;unfold bare_octet;cbn [ValWord asm.word_cmp];
destruct(bool_decide(n=n2w 1)),((first<+n2w 128)%w);reflexivity);rewrite G in E end.
unfold string_width;destruct(bare_octet n first);cbn [ValWord] in E.
- rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- _;reflexivity.
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & Args & Look & Call & End & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nn in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "rlp_header_len")=Some([(strlit "n",One)],(function_body guestFn_rlp_header_len,One))) by(vm_compute;reflexivity).
rewrite C in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look) as (v & [= <-] & Arg & ->).
pose proof(exact_header_length(set_locals ls(dec_clock s)) z n val C Arg Call) as ->;set(h:=header_width n) in *.
apply returned_expression in End;cbn [eval extra.OPT_MMAP set_var set_locals locals] in End;rewrite !FLOOKUP_UPDATE in End.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Nn.
cbn in End;rewrite Nn in End;change(Some(@ValWord 64(n2w h+(n+n2w 0))%w)=Some ret) in End.
injection End as <-;rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity.
Qed.
End Qz3d7.

Module Qz3d8.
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
Import Qz3d3 Qz3d4 Qz3d6.
Import Qz3d7 Qz60 Qz1b.
Definition first_octet {F} (s:state 64 F) key (n first:word 64):=
if (n2w 0<+n)%w then eval s(LoadByte(Var Local key))=Some(ValWord first) else first=n2w 0.
Lemma measure_first_octet {F} (s mid:state 64 F) n first:
has_word s(strlit "n")n ->first_octet s(strlit "p")n first ->
let entry:=set_var(strlit "fb")(ValWord(n2w 0))s in
evaluate(If (Cmp asm.Lower (panLang.Const(n2w 0))(Var Local(strlit "n")))
(Assign Local(strlit "fb")(LoadByte(Var Local(strlit "p")))) Skip,entry)=(None,mid) ->
has_word mid(strlit "fb")first.
Proof.
intros Nn H entry Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval entry set_var set_locals locals] in Run;
rewrite FLOOKUP_UPDATE,Nn in Run;cbn [ValWord asm.word_cmp] in Run.
destruct(decide(strlit "fb"=strlit "n")) in Run;[discriminate|];cbn [ValWord] in Run.
unfold first_octet in H;destruct((n2w 0<+n)%w).
- change(evaluate(Assign Local(strlit "fb")(LoadByte(Var Local(strlit "p"))),entry)=(None,mid)) in Run.
destruct(assignment_state _ _ _ _ Run) as (v & Read & ->).
assert(R:eval entry(LoadByte(Var Local(strlit "p")))=Some(ValWord first)).
{ cbn [eval entry set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H. }
rewrite R in Read;injection Read as <-;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(evaluate(Skip,entry)=(None,mid)) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;injection Run as <-.
subst first;unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem exact_value_measure {F} (s t:state 64 F) n first ret:
code s=guest_table ->has_word s(strlit "n")n ->first_octet s(strlit "p")n first ->
evaluate(function_body guestFn_rlp_value_encoded_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(string_width n first)).
Proof.
intros C Nn First E;destruct(returned_decl _ _ _ _ _ _ _ E) as (fb & u & [= <-] & Body & _).
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>destruct(seq_return_after p _ _ _ _
(fun a b w R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return w)) R) Body) as (mid & A & End);
assert(Nm:has_word mid(strlit "n")n) by(unfold has_word;rewrite(framed_sound (strlit "n") p eq_refl st mid None A I);
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn) end.
assert(Cm:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ A) C).
rewrite evaluate_eqn in End;cbn [evaluate_body extra.OPT_MMAP eval] in End;rewrite Nm in End.
pose proof(measure_first_octet s mid n first Nn First A) as Fst;rewrite Fst in End;cbn [option.OPTION_BIND] in End.
assert(D:FLOOKUP guest_table(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(function_body guestFn_rlp_bytes_encoded_len,One))) by(vm_compute;reflexivity).
unfold lookup_code in End;rewrite Cm,D in End;destruct(_ && _)%bool in End;[|discriminate End].
destruct(clock mid=?0) in End;[discriminate End|];rewrite fix_clock_evaluate in End.
lazymatch type of End with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_bytes_encoded_len,entry)) as [[r|] z] eqn:Call in End;try destruct r;try discriminate End.
destruct(negb _) in End;[discriminate End|injection End as -> _];apply(exact_bytes_measure entry z n first ret Cm);[| |exact Call].
all:
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz3d8.

Module Qz3d9.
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

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Lemma written_long_width {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
evaluate(string_long,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len+w2n len)).
Proof.
intros C D Len E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn [OPT_MMAP eval] in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(written_header_width entry mid len h C Nn Header) as ->;set(width:=header_width len) in *.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence string_copy _ bound last ret eq_refl Tail) as (u & Copy & Ret).
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "n")len) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:has_word bound(strlit "h")(n2w width)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:forall key,FLOOKUP(locals u)key=FLOOKUP(locals bound)key) by(intro key;apply(framed_sound key string_copy eq_refl _ _ _ Copy Logic.I)).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn [eval loc OPT_MMAP];rewrite !L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
exact(proj1(encoding_return u last _ _ _ V Ret)).
Qed.



Theorem exact_string_width {F} (s t:state 64 F) dst len first ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->first_octet s(strlit "src")len first ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(string_width len first)).
Proof.
intros C D Len First E;rewrite evaluate_eqn in E;cbn [encode_bytes function_body guestFn_rlp_encode_bytes body evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Len in E;cbn [ValWord asm.word_cmp] in E.
unfold string_width,bare_octet;destruct(bool_decide(len=n2w 1)) eqn:One.
2:{ change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn Skip) in E;exact(written_long_width s t dst len ret C D Len E). }
apply bool_decide_spec in One;subst len;change(eval s(LoadByte(Var Local(strlit "src")))=Some(ValWord first)) in First.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite(evaluate_eqn(Dec _ _ _ _)) in E;cbn [evaluate_body] in E;rewrite First in E;destruct(bool_decide _) in E;[|discriminate E].
set(bound:=set_locals(locals s |+ (strlit "b",ValWord first))s) in *.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval ?st ?g]=>assert(G:eval st g=Some(ValWord(if(first<+n2w 128)%w then n2w 1 else n2w 0))) by
(cbn [eval bound set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);rewrite G in E end.
destruct((first<+n2w 128)%w);cbn [ValWord] in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound)) as [[r|] u] eqn:Arm end.
+ injection E as -> <-;assert(Db:has_word bound(strlit "dst")dst) by(unfold bound,has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
exact(proj1(return_single_byte _ _ _ _ _ Db Arm)).
+ destruct(seq_done _ _ _ _ Arm) as (z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st) in * end.
apply(written_long_width resumed t dst (n2w 1) ret C);[| |exact E].
all:unfold resumed,bound,has_word;cbn [set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D || exact Len.
Qed.
End Qz3d9.

Module Qz3da.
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

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Definition string_frontier (dst:word 64):=N.max(w2n dst+9)(heapEnd+31).
Lemma completed_string_copy {F} (s t:state 64 F) dst len h:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "h")(n2w h) ->
has_word s(strlit "n")len ->h<=9 ->w2n dst+128<dimword 64 ->
evaluate(string_copy,s)=(None,t) ->w2n dst+h+w2n len<=string_frontier dst /\locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst+h)(w2n len).
Proof.
intros M D H Len Small Fit E;pose proof(proj1 M) as C;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w h)%w)) by
(cbn [eval loc OPT_MMAP];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs) in Args.
cbn [OPT_MMAP] in Args;rewrite A in Args;destruct(eval s(loc "src")) as [src|] in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len)) in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")(dst+n2w h)%w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w(w2n len))) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w h)%w=w2n dst+h) by (apply frame_slot_offset;lia).
assert(Physical:heapEnd+128<dimword 64) by (vm_compute;reflexivity).
assert(End:w2n(dst+n2w h)%w+w2n len<=copy_frontier(dst+n2w h)%w).
{ apply(completed_memcpy_length entry z _ len val M Base);[rewrite n2w_w2n in Nn;exact Nn|unfold copy_frontier;rewrite Start;lia|exact Call]. }
unfold copy_frontier in End;rewrite Start in End;split;[unfold string_frontier;lia|].
split;[reflexivity|split;[exact(memcpy_globals entry z _ C Call)|]].
rewrite <-Start;apply(copied_range entry z _ (w2n len) val Base Nn);[lia|rewrite Start;lia|exact Call].
Qed.
Lemma completed_string_long {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n dst+128<dimword 64 ->evaluate(string_long,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k /\w2n dst+k<=string_frontier dst /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros M D Len Fit E;pose proof(proj1 M) as C;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn [OPT_MMAP eval] in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_header_output_range entry mid dst len h C Base Nn ltac:(lia) Header) as (width & Small & -> & G & Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence string_copy _ bound last ret eq_refl Tail) as (u & Copy & Ret).
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "n")len) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:has_word bound(strlit "h")(n2w width)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped bound) by exact(mapped_preserved _ entry _ _ Header M).
destruct(completed_string_copy bound u dst len width Mb Db Hb Nb (proj2 Small) Fit Copy) as (End & L & G' & Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn [eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(encoding_return u last _ _ _ V Ret) as (-> & ->).
exists(width+w2n len);split;[lia|split;[lia|split;[reflexivity|split;[exact(eq_trans G' G)|]]]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by (destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.


Theorem completed_bytes_output {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n dst+128<dimword 64 ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k /\w2n dst+k<=string_frontier dst /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros M D Len Fit E;eapply(byte_string_cases s t dst len ret);[exact D|exact Len| | |exact E].
- intros (R & G & Mem);exists 1;split;[lia|split;[unfold string_frontier;lia|auto]].
- intros u Cu Dom Du Nu G Mem Run;assert(Mu:mapped u) by (split;[rewrite Cu;apply M|rewrite Dom;apply M]).
destruct(completed_string_long u t dst len ret Mu Du Nu Fit Run) as (k & Lo & Hi & R & Gu & Outside).
exists k;split;[exact Lo|split;[exact Hi|split;[exact R|split;[congruence|intros a H;rewrite <-Mem;exact(Outside a H)]]]].
Qed.
End Qz3da.

Module Qz3db.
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

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3d9 Qz3da.
Lemma completed_exact_footprint {F} (write written:state 64 F) dst len first emitted:
mapped write ->has_word write(strlit "dst")dst ->has_word write(strlit "n")len ->first_octet write(strlit "src")len first ->
w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->evaluate(encode_bytes,write)=(Some(panSem.Return emitted),written) ->
globals written=globals write /\unchanged_around_bytes write written (w2n dst)(string_width len first).
Proof.
intros Map D Nn First Fit Size Written.
destruct(completed_bytes_output write written dst len emitted Map D Nn Fit Written) as (k & _ & Cap & Ret & G & Area).
rewrite(exact_string_width write written dst len first emitted (proj1 Map) D Nn First Written) in Ret.
injection Ret as Eq;assert(Bk:k<dimword 64) by(unfold string_frontier in Cap;change heapEnd with 33806089704 in Cap;change(dimword 64) with 18446744073709551616 in *;lia).
assert(Bs:string_width len first<dimword 64) by(unfold string_width;destruct(bare_octet len first);[change(1<18446744073709551616);lia|pose proof(header_width_bounds len);lia]).
rewrite !N.mod_small in Eq by assumption;rewrite Eq;auto.
Qed.
End Qz3db.

Module Qz3dc.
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
Import Qz3ba.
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
End Qz3dc.

Module Qz3dd.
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

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Definition first_at {F} (s:state 64 F) (src n first:word 64):=
if (n2w 0<+n)%w then eval s(LoadByte(panLang.Const src))=Some(ValWord first) else first=n2w 0.

Lemma encoding_binding {F} (s t:state 64 F) key dest source size tail dst ptr len first:
mapped s ->eval s dest=Some(ValWord dst) ->eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->
first_at s ptr len first ->w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->
evaluate(DecCall key One(strlit "rlp_encode_bytes")[dest;source;size]tail,s)=(None,t) ->
exists write last,let width:=string_width len first in
evaluate(tail,write)=(None,last) /\t=leave_local s last key /\globals write=globals s /\
locals write=locals s |+ (key,ValWord(n2w width)) /\mapped write /\be write=be s /\
unchanged_around_bytes s write (w2n dst) width.
Proof.
intros Map D P Nn First Room Size Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & v & z & last & A & L & Exec & Tail & End).
cbn [extra.OPT_MMAP] in A;rewrite D,P,Nn in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Keys:has_word entry(strlit "dst")dst /\has_word entry(strlit "src")ptr /\has_word entry(strlit "n")len).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Keys as (Dst & Src & Len).
assert(Obs:first_octet entry(strlit "src")len first).
{ unfold first_octet,first_at in *;destruct((n2w 0<+len)%w);[cbn [eval];rewrite Src|];exact First. }
pose proof(exact_string_width entry z dst len first v (proj1 Map) Dst Len Obs Exec) as ->.
destruct(completed_exact_footprint entry z dst len first _ Map Dst Len Obs Room Size Exec) as (G & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
exact(conj Tail(conj End(conj G(conj eq_refl(conj(mapped_preserved _ entry z _ Exec Map) (conj (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))) Frame)))))).
Qed.
End Qz3dd.

Module Qz3de.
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

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Definition fill_cursor:exp 64:=Op asm.Add [Var Local(strlit "buf");Var Local offset_key].
Definition advance_output key:prog 64:=Assign Local offset_key(Op asm.Add[Var Local offset_key;Var Local key]).
Definition emit_value key src len:=DecCall key One(strlit "rlp_encode_bytes")[fill_cursor;src;len](advance_output key).
Lemma cursor_value {F} (s:state 64 F) buf off:has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->
eval s fill_cursor=Some(ValWord(buf+n2w off)%w).
Proof.
intros B O;cbn [fill_cursor eval extra.OPT_MMAP];rewrite B,O.
change(Some(@ValWord 64(buf+(n2w off+n2w 0))%w)=Some(ValWord(buf+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem emit_value_interval {F} (s t:state 64 F) key source size buf off ptr len first:
key<>offset_key ->mapped s ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->
eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->first_at s ptr len first ->
w2n buf+off+128<dimword 64 ->w2n len+9<dimword 64 ->
evaluate(emit_value key source size,s)=(None,t) ->
has_word t offset_key(n2w(off+string_width len first)) /\globals t=globals s /\
unchanged_around_bytes s t (w2n buf+off)(string_width len first).
Proof.
intros K Map B O P Nn First Room Size Run.
assert(At:w2n(buf+n2w off)%w=w2n buf+off) by(apply frame_slot_offset;lia).
destruct(encoding_binding s t key fill_cursor source size (advance_output key) (buf+n2w off)%w ptr len first
Map (cursor_value s buf off B O) P Nn First ltac:(rewrite At;lia) Size Run)
as (st & fin & Adv & -> & G & L & _ & _ & Frame).
assert(Old:has_word st offset_key(n2w off)).
{ unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(W:has_word st key(n2w(string_width len first))).
{ unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(offset_add st fin key off (string_width len first) Old W Adv) as Updated.
destruct(assignment_state _ _ _ _ Adv) as (v & Read & ->).
split;[apply leave_word;assumption|split;[exact G|rewrite At in Frame;exact Frame]].
Qed.
End Qz3de.

Module Qz3df.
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

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Definition leaf_field n:exp 64:=panLang.Load One(increment(strlit "node")(n2w n)).
Definition leaf_value_output:=emit_value(strlit "w2")(leaf_field 48)(leaf_field 56).
Definition nonbranch_output:=match buffer_tail with
|Seq _ (Dec _ _ _ (Seq(If _ p _) _))=>p|_=>panLang.Skip end.
Definition after_compact:=match nonbranch_output with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.


Lemma first_at_frame {F} (s t:state 64 F) ptr len first:memaddrs t=memaddrs s ->be t=be s ->
memory t(byte_align ptr)=memory s(byte_align ptr) ->
first_at s ptr len first ->first_at t ptr len first.
Proof.
intros D B M;unfold first_at;destruct((n2w 0<+len)%w);[|auto].
cbn [eval ValWord];unfold mem_load_byte;rewrite D,B,M;auto.
Qed.
Lemma leaf_field_frame {F} (s t:state 64 F) node slot:has_word s(strlit "node")node ->
has_word t(strlit "node")node ->memaddrs t=memaddrs s ->
memory t(node+n2w slot)%w=memory s(node+n2w slot)%w ->eval t(leaf_field slot)=eval s(leaf_field slot).
Proof.
intros N T D M;unfold leaf_field;cbn [eval is_wf_shape];rewrite (increment_eval _ _ _ _ N),(increment_eval _ _ _ _ T).
cbn [ValWord mem_load mem_load_f];rewrite D,M;reflexivity.
Qed.
End Qz3df.
