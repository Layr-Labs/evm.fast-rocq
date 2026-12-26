From Candidate Require Import ProofBatch0000 ProofBatch0012 ProofBatch0029 ProofBatch0005 ProofBatch0038 ProofBatch0001 ProofBatch0002 ProofBatch0003 ProofBatch0020 ProofBatch0028 ProofBatch0013 ProofBatch0011 ProofBatch0009 ProofBatch0004 ProofBatch0007 ProofBatch0006 ProofBatch0018 ProofBatch0021 ProofBatch0025 ProofBatch0014 ProofBatch0010 ProofBatch0008 ProofBatch0030 ProofBatch0023 ProofBatch0026 ProofBatch0024 ProofBatch0033 ProofBatch0034 ProofBatch0027 ProofBatch0031 ProofBatch0032 ProofBatch0035 ProofBatch0036 ProofBatch0037 ProofBatch0022.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.

Module Qz600.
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
Import Parameters SourceSemantics.
Import Qz5fc Qz5fe Qz3e Qz46 Qz1b Qz3c Qz60.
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

Import Qz5ff Qz3ae Qz51.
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
Import Qz287 Qz29f.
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
End Qz600.

Module Qz601.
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
Import Parameters SourceSemantics.
Import Qz5fc Qz5fe Qz3e Qz46 Qz1b Qz3c Qz60.
Import Qz600 Qz399 Qz391 Qz39f Qz287 Qz31 Qz7e Qz1a3 Qzc Qz10.
Import Qz178 Qz131 Qz6f.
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
End Qz601.

Module Qz602.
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
Import Parameters SourceSemantics.
Import Qz5fc Qz5fe Qz3e Qz46 Qz1b Qz3c Qz60.
Import Qz600 Qz399 Qz391 Qz39f Qz287 Qz31 Qz7e Qz1a3 Qzc Qz10.
Import Qz601 Qz2 Qz2a.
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

Import Qz5ff Qz3ae Qz51 Qz63 Qz49 Qz8c Qze6.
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
End Qz602.

Module Qz603.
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
Import Qz3da Qz3b5 Qz3b4.
Definition put_calldata:=width_call(strlit "rlp_encode_bytes")[loc "p";tx_field 192;tx_field 200].
Import Qz3b1 Qz29f.
Definition after_calldata:=match before_calldata with Seq _ (Seq _ q)=>q|_=>Skip end.
End Qz603.

Module Qz604.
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
Import Parameters SourceSemantics.
Import Qz38c Qz602 Qz600 Qz603 Qz3b4 Qz3ad Qz3a1 Qz7e Qz1c8 Qz19b Qz46 Qz2a0 Qz131 Qz1b.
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
End Qz604.

Module Qz605.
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
Import Parameters SourceSemantics.
Import Qz5fc Qz5fe Qz3e Qz46 Qz1b Qz3c Qz60.
Import Qz600 Qz399 Qz391 Qz39f Qz287 Qz31 Qz7e Qz1a3 Qzc Qz10.
Import Qz601 Qz2 Qz2a.
Import Qz604 Qz131 Qz49 Qz63 Qz8c Qze6.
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

Import Qz5ff Qz4b Qz1ad.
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
End Qz605.

Module Qz606.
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
Import Parameters SourceSemantics.
Import Qz38c Qz602 Qz600 Qz603 Qz3b4 Qz3ad Qz3a1 Qz7e Qz1c8 Qz19b Qz46 Qz2a0 Qz131 Qz1b.
Import Qz604 Qz3b3 Qz605 Qz4b Qz3e.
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
Import Qz8c Qz14f.




Definition blob_field:=match after_access_field with Seq f _=>f|_=>Skip end.
Definition after_blob_field:=match after_access_field with Seq _ rest=>rest|_=>Skip end.
End Qz606.

Module Qz607.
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
Import Parameters SourceSemantics.
Import Qz38c Qz602 Qz600 Qz603 Qz3b4 Qz3ad Qz3a1 Qz7e Qz1c8 Qz19b Qz46 Qz2a0 Qz131 Qz1b.
Import Qz604 Qz3b3 Qz605 Qz4b Qz3e.
Import Qz606 Qz5ff Qz5fe Qz287 Qz3ae Qz51 Qz3c Qz60 Qz18 Qz140 Qz63.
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
End Qz607.

Module Qz608.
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
Import Parameters SourceSemantics.
Import Qz38c Qz602 Qz600 Qz603 Qz3b4 Qz3ad Qz3a1 Qz7e Qz1c8 Qz19b Qz46 Qz2a0 Qz131 Qz1b.
Import Qz604 Qz3b3 Qz605 Qz4b Qz3e.
Import Qz606 Qz5ff Qz5fe Qz287 Qz3ae Qz51 Qz3c Qz60 Qz18 Qz140 Qz63.
Import Qz607.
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
Import Qz19 Qz14f Qz8c.
Lemma chain_id_nonreturn {F}:@cannot_return F chain_id_field.
Proof.
intros s t v E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance empty_pair)) Skip,s)=(Some(panSem.Return v),t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;discriminate E. }
destruct(returning_sequence (width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"]) _ _ _ _ eq_refl E) as (u & _ & Tail).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Tail) as (z & _ & End).
pose proof(stores_finish empty_pair z eq_refl) as Ordinary;rewrite End in Ordinary;exact Ordinary.
Qed.
End Qz608.

Module Qz609.
Import Qz5fb.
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
Import Parameters SourceSemantics.
Import Qz38c Qz602 Qz600 Qz603 Qz3b4 Qz3ad Qz3a1 Qz7e Qz1c8 Qz19b Qz46 Qz131 Qz1b.
Import Qz604 Qz3b3 Qz605 Qz4b Qz3e.
Import Qz606 Qz5ff Qz5fe Qz287 Qz3ae Qz3c Qz60 Qz18 Qz140 Qz63.
Import Qz607.
Import Qz608 Qz3b6 Qz3a9 Qza5 Qz8c Qz49 Qz396 Qz2a0 Qz14f Qz19 Qz51.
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
End Qz609.

Module Qz60a.
Import Qz5fb.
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
Import Parameters SourceSemantics.
Import Qz38c Qz602 Qz600 Qz603 Qz3b4 Qz3ad Qz3a1 Qz7e Qz1c8 Qz19b Qz46 Qz131 Qz1b.
Import Qz604 Qz3b3 Qz605 Qz4b Qz3e.
Import Qz606 Qz5ff Qz5fe Qz287 Qz3ae Qz3c Qz60 Qz18 Qz140 Qz63.
Import Qz607.
Import Qz608 Qz3b6 Qz3a9 Qza5 Qz8c Qz49 Qz396 Qz2a0 Qz14f Qz19 Qz51.
Import Qz384 Qz609 Qz3da Qz3b0 Qz29f.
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
End Qz60a.

Module Qz60b.
Import Base.
Import string.
Import words alignment.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz7e Qz1 Qz5f Qz2f7 Qz347 Qz349 Qz5ee Qz5ef Qz60a.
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
End Qz60b.

Module Qz60c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz1 Qz5f Qz347 Qz349 Qz34b Qz2f7.
Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz31a Qz2f9.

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
End Qz60c.

Module Qz60d.
Import Base.
Import panLang.
Import panSem panProps.
Import Qz5 Qz31a Qz347 Qz5ee Qz60c.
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
End Qz60d.

Module Qz60e.
Import Base.
Import words alignment.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz7e Qz1 Qz31a Qz43e Qz440 Qz5f Qz2f7 Qz349 Qz5ee Qz5ef Qz60b Qz60d Qz60a.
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
End Qz60e.

Module Qz60f.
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
Import alignment.
Import Qz443 Qz5ef Qz5f1 Qz5ee Qz60b Qz60e Qz347 Qz349 Qz60d Qz60a Qz2f7.

Definition unpaired_releases_from {F} root (start:state 64 F) lower:=forall p s f args b ls sh,
complete_pairs p=true ->
reached root start p s ->calls_here p f args ->Qz7e.entry_call s f args b ls sh ->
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
End Qz60f.

Module Qz610.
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
Import alignment.
Import Qz443 Qz5ef Qz5f1 Qz5ee Qz60b Qz60e Qz347 Qz349 Qz60d Qz60a Qz2f7.

Import Qz60f.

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
End Qz610.

Module Qz611.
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
Import alignment.
Import Qz443 Qz5ef Qz5f1 Qz5ee Qz60b Qz60e Qz347 Qz349 Qz60d Qz60a Qz2f7.

Import Qz60f.

Import Qz610 Qz5f2.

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
End Qz611.

Module Qz612.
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
End Qz612.

Module Qz613.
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
Import Qz3da.
Lemma memcpy_unsigned_limit {F} (s t:state 64 F) dst len ret:mapped s ->
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n len<=heapEnd+31.
Proof.
intros M D Nn E;assert(B:copy_frontier dst<dimword 64).
{ unfold copy_frontier;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]. }
pose proof(completed_memcpy_length s t dst len ret M D Nn B E);unfold copy_frontier in *;lia.
Qed.
End Qz613.

Module Qz614.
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
Import Qz63 Qz8c Qz2a0 Qz15f Qz613 Qz1a3 Qz5 Qz49 Qz1 Qz4d Qz14f Qz37f Qz17 Qz44 Qz7 Qz3 Qz46.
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
End Qz614.

Module Qz615.
Import Base Classical.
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
Import Qz383 Qz614.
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
End Qz615.

Module Qz616.
Import Base Classical.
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
Import Qz383 Qz614.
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
End Qz616.

Module Qz617.
Import Base Classical.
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
Import Qz7e Qz78 Qz1 Qz2 Qz3e Qz4d Qz60 Qz1b Qz385.
Import Qz386 Qz51 Qz52 Qzdb Qz387.
Import Qz384 Qz616 Qz383 Qz388.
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
End Qz617.

Module Qz618.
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
Import alignment.
Import Qz423 Qz425 Qz39b Qz3fa Qz408.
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
End Qz618.

Module Qz619.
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
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz77 Qz3f1 Qz9a Qz358 Qz3f4 Qz3f6 Qz3f5 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3c5 Qz3c9 Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz427 Qz426 Qz423.
Import Qz39b Qz412 Qz3f2 Qz42a Qz41a Qz422 Qz3bd.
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
End Qz619.

Module Qz61a.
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
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz77 Qz3f1 Qz9a Qz358 Qz3f4 Qz3f6 Qz3f5 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3c5 Qz3c9 Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz427 Qz426 Qz423.
Import Qz39b Qz412 Qz3f2 Qz42a Qz41a Qz422 Qz3bd.
Import Qz40d.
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
End Qz61a.

Module Qz61b.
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

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.

Import Qz416 Qz3ca.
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
End Qz61b.

Module Qz61c.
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

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3 Qz61b.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.
Import Qz41c.
Import Qz41d Qz41e Qz41f Qz3ca.
Import Qz3e3.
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
End Qz61c.

Module Qz61d.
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

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3 Qz61b.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.
Import Qz41c.
Import Qz41d Qz41e Qz41f Qz3ca.
Import Qz3e3.
Import Qz3f3 Qz3f1 Qz61c Qz3bb Qz3b9 Qz3bd.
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
End Qz61d.

Module Qz61e.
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
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz77 Qz3f1 Qz9a Qz358 Qz3f4 Qz3f6 Qz3f5 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3c5 Qz3c9 Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz427 Qz426 Qz423.
Import Qz39b Qz412 Qz3f2 Qz42a Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz3fa Qz407 Qz408 Qz40d.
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
End Qz61e.

Module Qz61f.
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
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz77 Qz3f1 Qz9a Qz358 Qz3f4 Qz3f6 Qz3f5 Qz3f2 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3c5 Qz3c9 Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz427 Qz426 Qz423.
Import Qz42a.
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
End Qz61f.

Module Qz620.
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
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz77 Qz3f1 Qz9a Qz358 Qz3f4 Qz3f6 Qz3f5 Qz3f2 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3c5 Qz3c9 Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz427 Qz426 Qz423.
Import Qz42a.
Import Qz61f Qz39b Qz40d.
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
End Qz620.

Module Qz621.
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
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz77 Qz3f1 Qz9a Qz358 Qz3f4 Qz3f6 Qz3f5 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3c5 Qz3c9 Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz427 Qz426 Qz423.
Import Qz39b Qz412 Qz3f2 Qz42a Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz3fa Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.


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
End Qz621.

Module Qz622.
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
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz77 Qz3f1 Qz9a Qz358 Qz3f4 Qz3f6 Qz3f5 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3c5 Qz3c9 Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz427 Qz426 Qz423.
Import Qz39b Qz412 Qz3f2 Qz42a Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz3fa Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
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
End Qz622.

Module Qz623.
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
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3c5 Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz427 Qz426 Qz423.
Import Qz39b Qz412 Qz3f2 Qz42a Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz3fa Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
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
End Qz623.

Module Qz624.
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
Import alignment.
Import Qz423 Qz425 Qz39b Qz3fa Qz408.
Import HostMemory.
Import SourceSemantics.
Import Qz3f2 Qz40a Qz357 Qz618 Qz619 Qz621 Qz622 Qz61e Qz61f Qz623 Qz407 Qz40d.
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
End Qz624.

Module Qz625.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz30a Qz308 Qz1b Qz61 Qz46.
Local Opaque evaluate guest_table.
Import Qz30b Qz4d Qzf.
Import Qz30c Qz64 Qz4c Qz9a.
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
End Qz625.

Module Qz626.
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
Import alignment.
Import Qz423 Qz425 Qz39b Qz3fa Qz408.
Import HostMemory.
Import SourceSemantics.
Import Qz3f2 Qz40a Qz357 Qz618 Qz619 Qz621 Qz622 Qz61e Qz61f Qz623 Qz40d.
Import Qz624 Qz3f3 Qz620 Qz3cd.

Import Qz5e1 Qz40c Qz412 Qz411 Qz408 Qz407.

Import Qz625.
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
End Qz626.

Module Qz627.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz37d Qz37c Qz61 Qz1 Qz4a Qz64 Qz46 Qz3c Qz5 Qz49 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz37e Qz626 Qz625 Qz3e Qz4d.
Import list.
Definition tracked_delete_stack {F}(s:state 64 F):=
has_word s top_key(n2w 0) \/exists sp fp q tail,
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n fp<=w2n sp /\
has_word s top_key q /\deletion_stack(memory s)(w2n sp)(q::tail).
End Qz627.

Module Qz628.
Import Base Classical.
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
Import Qz7e Qz78 Qz1 Qz2 Qz3e Qz4d Qz60 Qz1b Qz385.
Import Qz386 Qz51 Qz52 Qzdb Qz387.
Import Qz388 Qz389 Qzca.
Import Qz615 Qz38a Qz617.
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

Import Qz627.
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
End Qz628.

Module Qz629.
Import Base Classical.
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
Import Parameters.
Import Qz38b Qz3d Qz58 Qz4d.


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
End Qz629.

Module Qz62a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz37d Qz37c Qz61 Qz1 Qz4a Qz64 Qz46 Qz3c Qz5 Qz49 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz37e Qz626 Qz625 Qz3e Qz4d.
Import list.
Import Qz627 Qz96 Qzba Qz51 Qz1b Qz3a3 Qz359 Qz7e Qz1a3 Qz196 Qz8c Qz131 Qz4c Qz17 Qz159.
Definition collapse_delete_site:prog 64:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[Var Local(strlit "node")].
End Qz62a.

Module Qz62b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz37d Qz37c Qz61 Qz1 Qz4a Qz64 Qz46 Qz3c Qz5 Qz49 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz37e Qz626 Qz625 Qz3e Qz4d.
Import list.
Import Qz627 Qz96 Qzba Qz51 Qz1b Qz3a3 Qz359 Qz7e Qz1a3 Qz196 Qz8c Qz131 Qz4c Qz17 Qz159.
Import Qz62a Qz29f Qz7f Qz19b.
Import Qz78 Qz18 Qz3 Qz49 Qzf.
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
End Qz62b.

Module Qz62c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz37d Qz37c Qz61 Qz1 Qz4a Qz64 Qz46 Qz3c Qz5 Qz49 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz37e Qz626 Qz625 Qz3e Qz4d.
Import list.
Import Qz627 Qz96 Qzba Qz51 Qz1b Qz3a3 Qz359 Qz7e Qz1a3 Qz196 Qz8c Qz131 Qz4c Qz17 Qz159.
Import Qz62a Qz29f Qz7f Qz19b.
Import Qz78 Qz18 Qz3 Qz49 Qzf.
Import Ast.
Import Qz62b Qz5f Qz382 Qz617 Qzca Qz465 Qz51 Qz45b Qz45f Qz460 Qz387 Qz6f.






Import Qz7a.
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
End Qz62c.

Module Qz62d.
Import Base Classical.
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
Import Parameters.
Import Qz38b Qz3d Qz58 Qz4d.
Import Qz10 Qz359 Qz629 Qz628 Qz62c Qz627.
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
End Qz62d.

Module Qz62e.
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
Import Qz37c Qz628 Qz62d Qz19d Qz62a.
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
End Qz62e.

Module Qz62f.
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
Import Qz611 Qz60f Qz5ef Qz5f2.
Lemma after_init_pairs:complete_pairs after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.

Theorem paired_source_arena {F} observer (s u:state 64 F) p lower:
(forallb(excluded_entry observer arena_family)(functions guestAst)=true) ->
(forallb(excluded_entry observer init_only)(functions guestAst)=true) ->
observer Qz1d.entry_call=false ->
observer (Seq first_initializer after_mem_init)=false ->
excludes_site observer init_only first_initializer=true ->
(forall tag,observer(frame_restore tag)=false) ->
(forall tag tail,observer(Seq(frame_restore tag)tail)=false) ->
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call s lower ->
saved_pair_words Qz1d.entry_call s lower ->
observer p=true ->reached Qz1d.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
intros Closed InitClosed Entry Top InitExcluded Frame Slice M Base Standalone Saved Mark Path Low.
destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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
Import Qz612 Qz62e Qz448.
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
unpaired_releases_from Qz1d.entry_call s lower ->
saved_pair_words Qz1d.entry_call s lower ->
paired_consumer p=true ->reached Qz1d.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena paired_consumer s u p lower consumer_excludes_writers consumer_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End Qz62f.

Module Qz630.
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
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz5fa Qz4b8 Qz3a5 Qz63 Qz4cb Qz4b Qz349.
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
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start message_wrapper s ->lower<=clock s ->guest_arenas s.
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
End Qz630.

Module Qz631.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz1 Qz7e Qz31f Qz316 Qz31c Qz5dc Qz5db Qz5d9 Qz5da Qz31a Qz2f4 Qz5d6 Qz5dd Qz4b8 Qz3a5 Qz2f9 Qz4b Qz63.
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

Import Qz630 Qz349 Qz5f2 Qz60f Qz19d Qz17.
Import alignment.
End Qz631.

Module Qz632.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz7e Qz19d Qz1 Qz46c Qz5f2 Qz349 Qz5ee Qz1d Qz5f3 Qz3e.
Local Opaque evaluate guest_table.

Example system_frame_pair_exact:system_frame_pair=restore_pair system_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_copy_is_not_pair:system_return_copy<>system_frame_pair.
Proof. vm_compute;discriminate. Qed.
Example system_copy_keeps_out:framed (strlit "out") system_return_copy=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reached_system_retention {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(scratch_restore system_pair)s ->
exists before,reached Qz1d.entry_call start system_return_copy before /\
reached Qz1d.entry_call start system_copy_then_pair before /\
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
End Qz632.

Module Qz633.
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
Import Qz5 Qz3 Qz1 Qz7e Qz17 Qz14f Qz3d2 Qz131 Qza4 Qz17e Qz5f3 Qz3c Qz4b Qz63 Qz46 Qz7f Qz8c Qz1b Qz4c Qzdb.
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

Import Qz2f9.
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
End Qz633.

Module Qz634.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5f5 Qz5da Qz31c Qz4b Qz1a3.
Lemma observed_output_floor {F} observer tail (caller s:state 64 F) p low:
(forallb(excluded_entry observer Qz5da.writer_family)(functions guestAst)=true) ->
code caller=guest_table ->output_tail_floor_check tail=true ->
pointer_property(above_floor low)caller ->reached tail caller p s ->
observer p=true ->pointer_property(above_floor low)s.
Proof.
intros Table C Q Init At Observe;unfold output_tail_floor_check in Q.
apply Bool.andb_true_iff in Q as [Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(runtime_heap_floor tail caller low C _ observer
Table Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(excluded_reach _ _ (proj1(proj2 output_floor_checks)) _ _ _ _ C NoInit Site) as Absent.
destruct sub;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.


Definition incorporation_factory (p:prog 64):bool:=match p with
|DecCall key One f [Const _] _=>bool_decide(f=strlit "alloc") &&
(bool_decide(key=strlit "t") || bool_decide(key=strlit "l") || bool_decide(key=strlit "nd"))
|_=>false end.
Example factory_excludes_heap_primitives:
forallb(excluded_entry incorporation_factory Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz634.

Module Qz635.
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
Import Qz5 Qz3 Qz1 Qz63 Qz3c Qz2f9 Qz4b Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma allocated_returning_binding {F} key sh args tail (s t:state 64 F) ret:
code s=guest_table ->evaluate(DecCall key sh (strlit "alloc") args tail,s)=(Some(panSem.Return ret),t) ->
exists base size (allocated final:state 64 F),
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) /\
(w2n base<=w2n heap_limit ->w2n base+w2n size<=w2n(heap_next base size)) /\
w2n(heap_next base size)<=w2n heap_limit /\
memory allocated=memory s /\code allocated=guest_table /\
globals allocated=globals s |+ (strlit "heap_ptr",ValWord(heap_next base size)) /\
extra.OPT_MMAP(eval s)args=Some[ValWord size] /\
evaluate(tail,set_var key (ValWord base)(set_locals(locals s)allocated))=(Some(panSem.Return ret),final) /\
t=leave_local s final key.
Proof.
intros C Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & body & ls & rt & r & mid & fin & Args & Look & Alloc & Tail & Exit).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as (size & -> & N & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as B.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) mid size r C N Alloc) as (base & H & Reserve & Limit & -> & Mem & Globals).
exists base,size,mid,fin;repeat split;try assumption;exact(eq_trans B C).
Qed.

Definition fresh_list_fields:=match function_body guestFn_lst_new with
|DecCall _ _ _ _ (DecCall _ _ _ _ tail)=>tail
|_=>panLang.Skip end.
Definition fresh_list_size:=Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64.
Example fresh_list_syntax:
function_body guestFn_lst_new=
DecCall (strlit "l") One (strlit "alloc") [panLang.Const(n2w 24)]
(DecCall (strlit "p") One (strlit "alloc") [fresh_list_size] fresh_list_fields).
Proof. reflexivity. Qed.
Example fresh_list_fields_checked:init_fields (strlit "l") [strlit "p";strlit "cap"] 24 fresh_list_fields=true.
Proof. vm_compute;reflexivity. Qed.

Theorem fresh_list_frames_heap {F} (s t:state 64 F) hp cap ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->has_word s(strlit "cap")cap ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Cap Run Owned Saved.
rewrite fresh_list_syntax in Run.
destruct(allocated_returning_binding _ _ _ _ _ _ _ C Run)
as (header & bytes & init & fin & H & Room & Hi & Mem & Code & G & Arg & Tail & ->).
rewrite Heap in H;injection H as Same;subst header.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes]) in Arg;injection Arg as Same;subst bytes.
specialize(Room Limit);change(w2n(n2w 24:word 64)) with 24 in Room.
set(body:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)init)) in *.
destruct(allocated_returning_binding _ _ _ _ body fin ret Code Tail)
as (buffer & len & u & v & Hp & R & Top & M & Cu & Gu & A & Fields & ->).
set(fields:=set_var(strlit "p")(ValWord buffer)(set_locals(locals body)u)) in *.
assert(L:has_word fields(strlit "l")hp).
{ unfold fields,body,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(S:scalar_bindings [strlit "p";strlit "cap"] fields).
{ intros key [<-|[<-|[]]];unfold fields,body;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
[exists(panSem.Word buffer);reflexivity|exists(panSem.Word cap);exact Cap]. }
assert(Fit:w2n hp+24<=dimword 64) by(pose proof(w2n_lt heap_limit);lia).
destruct(init_fields_effect (strlit "l") [strlit "p";strlit "cap"] 24 fresh_list_fields
fresh_list_fields_checked fields v hp ret L S Fit Fields) as (_ & _ & Except).
change(holds frame(memory v)).
apply(frame_below frame hp (memory s) (memory v));[|exact Owned|exact Saved].
intros a Below;rewrite(Except a ltac:(left;lia)).
unfold fields;change(memory u a=memory s a);rewrite M;unfold body;change(memory init a=memory s a);now rewrite Mem.
Qed.
End Qz635.

Module Qz636.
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
Import Qz5 Qz3 Qz1 Qz63 Qz3c Qz2f9 Qz4b Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz635 Qz196 Qz49 Qze5 Qze6 Qza8 Qz8c Qz4d4 Qz3fa Qza4.
Import Parameters.

Definition fresh_header_tail {F} (header:mlstring) size names p:=
forall (s t:state 64 F) base hp ret frame,
code s=guest_table ->has_word s header base ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
owned_below frame base ->holds frame(memory s) ->holds frame(memory t).

Lemma scalar_local_put {F} names key (s:state 64 F) w:
scalar_bindings names s ->scalar_bindings(key::names)(set_var key(ValWord w)s).
Proof.
intros Old k In;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k)) as [->|Different].
- exists(panSem.Word w);reflexivity.
- destruct In as [Same|In];[contradiction|exact(Old k In)].
Qed.
Lemma header_local_put {F} header key (s:state 64 F) base val:
key<>header ->has_word s header base ->has_word(set_var key val s)header base.
Proof.
intros Diff V;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=header));congruence.
Qed.
Lemma returned_scalar_declaration {F} key e p (s t:state 64 F) ret:
evaluate(Dec key One e p,s)=(Some(panSem.Return ret),t) ->
exists w u,evaluate(p,set_var key(ValWord w)s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e) as [v|];[|discriminate].
destruct(bool_decide _) eqn:Shape;[|discriminate];apply bool_decide_spec in Shape.
destruct(shaped_one v(eq_sym Shape)) as [w ->].
destruct(evaluate(p,_)) as [r u] eqn:B;intros [= -> <-];exists w,u;split;[exact B|reflexivity].
Qed.
Lemma fresh_tail_decl {F} header size names key e p:
key<>header ->@fresh_header_tail F header size (key::names) p ->
@fresh_header_tail F header size names (Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(returned_scalar_declaration _ _ _ _ _ _ Run) as(w & u & Tail & Mem);rewrite Mem.
apply(Next (set_var key(ValWord w)s) u base hp ret frame C
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars) Hp Floor Limit Tail Below Saved).
Qed.
Lemma fresh_tail_alloc {F} header size names key args p:
key<>header ->@fresh_header_tail F header size (key::names) p ->
@fresh_header_tail F header size names (DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run) as (fresh & bytes & alloc & u & H & Fit & High & M & Ca & G & Arg & Tail & ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc) in *;set(entry:=set_var key(ValWord hp)v) in *.
change(holds frame(memory u)).
apply(Next entry u base (heap_next hp bytes) ret frame Ca
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(heap_next hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma fresh_tail_store {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@fresh_header_tail F header size names p ->
@fresh_header_tail F header size names (Seq (Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(scalar_value _ _ _ Scalar Names) as (v & V).
assert(A:eval s (Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w)) by exact(increment_eval s header base off Ptr).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (Store(Op Add[Var Local header;Const off])e) eq_refl) Run)
as (u & Store & Tail).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite A,V in Store.
cbn [ValWord flatten mem_stores] in Store;unfold mem_store in Store.
destruct(classical_dec _) in Store;[injection Store as <-|discriminate Store].
set(u:=set_memory(combin.UPDATE (base+off)%w v (memory s))s) in *.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _ ) as [Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt heap_limit);lia].
Qed.
Lemma fresh_tail_return {F} header size names e:@fresh_header_tail F header size names (panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _ <-;exact Hold.
Qed.

Lemma fresh_tail_clamp {F} header size names key g (constant:word 64) p:
key<>header ->@fresh_header_tail F header size names p ->
@fresh_header_tail F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
destruct(eval s g) as [[[w]| | ]|];try discriminate Run.
destruct(negb _) in Run.
- rewrite(evaluate_eqn(Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
destruct(is_valid_value _ _ _ _) in Run;[|discriminate].
assert(Scalars:scalar_bindings names(set_var key(ValWord constant)s)).
{ intros k In;apply(scalar_local_put names key s constant Names k);right;exact In. }
exact(Next (set_var key(ValWord constant)s)t base hp ret frame C
(header_local_put _ _ _ _ _ Diff Ptr) Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip) in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.




Lemma fresh_header_constructor {F} header names bytes tail (s t:state 64 F) hp ret frame:
@fresh_header_tail F header (w2n bytes) names tail ->
code s=guest_table ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run)
as (base & size & mid & fin & H & Fits & Hi & Mem & Code & G & Args & Tail & ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size]) in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid) in *;set(entry:=set_var header(ValWord hp)v) in *.
change(holds frame(memory fin)).
apply(Frame entry fin hp (heap_next hp bytes) ret frame Code);try assumption.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(scalar_local_put names header v hp Names k);right;exact In.
- unfold entry,v;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
End Qz636.

Module Qz637.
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
Import Qz5 Qz3 Qz1 Qz63 Qz3c Qz2f9 Qz4b Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz635 Qz196 Qz49 Qze5 Qze6 Qza8 Qz8c Qz4d4 Qz3fa Qza4.
Import Parameters.

Import Qz636.

Definition table_header_bytes:=match function_body guestFn_htab_new with
|DecCall _ _ _ [panLang.Const n] _=>n
|_=>n2w 0 end.
Definition fresh_table_fields:=match function_body guestFn_htab_new with
|DecCall _ _ _ _ q=>q
|_=>panLang.Skip end.
Example new_table_entry:
function_body guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[panLang.Const table_header_bytes]fresh_table_fields.
Proof. reflexivity. Qed.

Lemma new_table_fields_frame {F}:
@fresh_header_tail F (strlit "t") (w2n table_header_bytes)[strlit "key_len";strlit "cap"] fresh_table_fields.
Proof.
cbv [fresh_table_fields function_body guestFn_htab_new body].
repeat first[solve[apply fresh_tail_return]|
apply fresh_tail_clamp;[discriminate|]|
apply fresh_tail_decl;[discriminate|]|
apply fresh_tail_alloc;[discriminate|]|
apply fresh_tail_store;[vm_compute;discriminate || reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem fresh_table_frames_heap {F} (s t:state 64 F) hp key_len cap ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->has_word s(strlit "key_len")key_len ->has_word s(strlit "cap")cap ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(fresh_header_constructor (strlit "t") [strlit "key_len";strlit "cap"] table_header_bytes fresh_table_fields s t hp ret frame
new_table_fields_frame C);try assumption.
intros k [<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End Qz637.

Module Qz638.
Import Base.
Import words.
Import panSem.
Import Qz39b Qzdb Qz46.
Open Scope N_scope.

Definition saved_arena_packet (out scratch frame:word 64):heap_assertion:=
separating_conjunction (word_points_to(out+n2w 80)%w (Word scratch))
(word_points_to(out+n2w 88)%w (Word frame)).

Lemma saved_arena_packet_exact {F} (s:state 64 F) out scratch frame:
w2n out+96<=dimword 64 ->
holds(saved_arena_packet out scratch frame)(memory s) <->
gas_cell s out 80=Word scratch /\gas_cell s out 88=Word frame.
Proof.
intro Fit;cbn [saved_arena_packet separating_conjunction word_points_to holds cells];split;[tauto|].
intros [Scratch Frame];split;[|exact(conj Scratch Frame)].
intros a L R;rewrite L in R;apply(f_equal w2n) in R;rewrite !frame_slot_offset in R by lia;lia.
Qed.

Lemma saved_arena_packet_owned_below out scratch frame frontier:
w2n out+96<=w2n frontier ->owned_below(saved_arena_packet out scratch frame)frontier.
Proof.
intros Fits a In;cbn [saved_arena_packet separating_conjunction word_points_to cells] in In.
destruct In as [->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia.
Qed.
End Qz638.

Module Qz639.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma output_caller_floor {F} tail (caller s:state 64 F) p low:
code caller=guest_table ->output_tail_floor_check tail=true ->
pointer_property(above_floor low)caller ->reached tail caller p s ->
output_retention_observer p=true ->pointer_property(above_floor low)s.
Proof.
intros C Q Init At Observe;unfold output_tail_floor_check in Q.
apply Bool.andb_true_iff in Q as [Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(runtime_heap_floor tail caller low C _ output_retention_observer
(proj2 output_retention_observer_checked) Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(excluded_reach _ _ (proj1(proj2 output_floor_checks)) _ _ _ _ C NoInit Site) as Absent.
destruct sub;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Lemma system_parent_tracks_output flag:output_flow flag system_copy_then_pair=true ->flag=true.
Proof. destruct flag;[reflexivity|vm_compute;discriminate]. Qed.

Theorem retained_system_mark_cells {F} (start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(scratch_restore system_pair)s ->
unpaired_releases_from Qz1d.entry_call start (clock s+1) ->
saved_pair_words Qz1d.entry_call start (clock s+1) ->
exists before out entry returned,
reached Qz1d.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
clock before<=clock returned /\
reached Qz1d.entry_call start system_copy_then_pair before /\
reached Qz1d.entry_call start system_return_copy before /\
evaluate(system_return_copy,before)=(None,s) /\
has_word before(strlit "out")out /\has_word s(strlit "out")out /\
(forall off,off=80 \/off=88 ->gas_cell s out off=gas_cell before out off).
Proof.
intros M B At Earlier Saved;pose proof(proj1 M) as C.
destruct(reached_system_retention start s C At) as (before & CopyAt & ParentAt & Copy & Slots).
destruct(output_trace_reached Qz1d.entry_call start C eq_refl eq_refl _ _ ParentAt) as (flag & Check & Trace).
destruct(Trace(system_parent_tracks_output flag Check)) as(out & entry & returned & tail & caller & Out & Entry & Return & Time & Code & Global & Conditions & Tail).
pose proof(evaluate_clock _ _ _ _ Copy) as ClockCopy.
pose proof(message_wrapper_consumes_clock _ _ _ Return) as ClockWrapper.
destruct(message_entry_arenas start entry (clock s+1) M B Earlier Saved Entry ltac:(lia))
as (hp & fp & sp & (Heap & _) & _ & High & _).
pose proof(message_buffer_allocated entry returned (ValWord out) (path_code _ _ C _ _ Entry) Return) as (base & Same & Hp & _).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:pointer_property(above_floor(w2n out+96))caller).
{ unfold pointer_property;rewrite Global.
exact(returned_message_heap_floor entry returned out (path_code _ _ C _ _ Entry) Heap High Return). }
assert(TailCopy:reached tail caller system_return_copy before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(output_caller_floor tail caller before system_return_copy (w2n out+96) Code Conditions Init TailCopy (proj1 output_retention_observer_checked))
as (floor & AtFloor & Lower & Upper).
exists before,out,entry,returned;repeat split;try assumption.
- unfold has_word;rewrite Slots;exact Out.
- exact(system_retention_protects_marks before s out floor (path_mapped _ _ _ _ M CopyAt) Out AtFloor Lower Upper Copy).
Qed.
End Qz639.

Module Qz63a.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz7e Qz19d Qz1a3 Qz17 Qz1d Qz31f Qz5f5 Qz634 Qz60f Qz635 Qz637 Qz39b Qz638.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Inductive fresh_constructor:=ListHeader|HashTableHeader|TrieBranch.
Definition fresh_constructor_body k:=function_body(match k with
|ListHeader=>guestFn_lst_new
|HashTableHeader=>guestFn_htab_new
|TrieBranch=>guestFn_node_new_branch end).
Definition fresh_constructor_scalars {F} k (s:state 64 F):=
match k with
|ListHeader=>exists cap,has_word s(strlit "cap")cap
|HashTableHeader=>exists keylen cap,has_word s(strlit "key_len")keylen /\has_word s(strlit "cap")cap
|TrieBranch=>True end.






Import Qz639 Qz5f3 Qz349 Qz5f2 Qzdb.




Import list.
Import Qz196 Qz1a2.

Definition fresh_constructor_name k:=strlit(match k with
|ListHeader=>"lst_new"
|HashTableHeader=>"htab_new"
|TrieBranch=>"node_new_branch" end).

Lemma lookup_two_constructor_words (tab:fmap funname (list(varname*shape)*(prog 64*shape))) f key1 key2 expected ret
(args:list(panSem.v 64)) body ls sh:
key1<>key2 ->
FLOOKUP tab f=Some([(key1,One);(key2,One)],(expected,ret)) ->
lookup_code tab f args=Some(body,(ls,sh)) ->
body=expected /\exists a b,FLOOKUP ls key1=Some(ValWord a) /\FLOOKUP ls key2=Some(ValWord b).
Proof.
intros Diff D;unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros [= -> <- _];apply Bool.andb_true_iff in Check as[_ Shape];apply bool_decide_spec in Shape.
destruct args as [|v args];[inversion Shape|].
inversion Shape as[|x y xs ys V Tail];subst.
destruct args as [|u rest];[inversion Tail|].
inversion Tail as[|x y xs ys U End];subst;inversion End;subst.
destruct(shaped_one v(eq_sym V))as [a ->].
destruct(shaped_one u(eq_sym U))as [b ->].
split;[reflexivity|exists a,b;split];cbn [ZIP MAP List.map FUPDATE_LIST].
- change(FLOOKUP((FEMPTY |+ (key1,ValWord a)) |+ (key2,ValWord b)) key1=Some(ValWord a)).
rewrite !FLOOKUP_UPDATE;destruct(decide(key2=key1)),(decide(key1=key1));congruence.
- change(FLOOKUP((FEMPTY |+ (key1,ValWord a)) |+ (key2,ValWord b)) key2=Some(ValWord b)).
rewrite FLOOKUP_UPDATE;destruct(decide(key2=key2));congruence.
Qed.

Lemma fresh_constructor_entry {F} k (s:state 64 F) args p ls sh:
code s=guest_table ->Qz7e.entry_call s(fresh_constructor_name k)args p ls sh ->
p=fresh_constructor_body k /\fresh_constructor_scalars k(set_locals ls(dec_clock s)).
Proof.
intros C (values & Eval & Look & Tick);rewrite C in Look;destruct k;cbn [fresh_constructor_name fresh_constructor_body] in Look|-*.
- assert(D:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One))) by(vm_compute;reflexivity).
destruct(lookup_two_constructor_words guest_table (strlit "lst_new") (strlit "esz") (strlit "cap")
(function_body guestFn_lst_new) One values p ls sh ltac:(discriminate) D Look) as [-> (esz & cap & A & B)].
exact(conj eq_refl (ex_intro _ cap B)).
- assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
destruct(lookup_two_constructor_words guest_table (strlit "htab_new") (strlit "key_len") (strlit "cap")
(function_body guestFn_htab_new) One values p ls sh ltac:(discriminate) D Look) as [-> (len & cap & A & B)].
exact(conj eq_refl (ex_intro _ len (ex_intro _ cap(conj A B)))).
- assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
rewrite <-C in Look.
exact(conj (mapped_body s (strlit "node_new_branch") values [] (function_body guestFn_node_new_branch) One p ls sh C D Look) Logic.I).
Qed.
End Qz63a.

Module Qz63b.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz7e.

Open Scope N_scope.
Local Opaque evaluate.

Lemma eval_exit_le {F} p (s : state 64 F) :
clock (snd (evaluate (p,s))) <= clock s.
Proof.
destruct (evaluate (p,s)) as [r t] eqn:Run. exact (evaluate_clock _ _ _ _ Run).
Qed.

Local Ltac resume_entry H :=
destruct H as (vs & Args & Lookup & Nonzero);
rewrite Args, Lookup, (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.

Local Ltac later_clock :=
lazymatch goal with
| |- clock (snd (evaluate (?p,?s))) <= ?bound =>
etransitivity; [apply (eval_exit_le p s)|cbn [snd clock set_var set_locals set_clock]; reflexivity]
end.

(** A reached child lies between its parent's entry and exit clocks. *)
Lemma child_exit_clock {F} p (s : state 64 F) q u :
child_run p s q u -> clock (snd (evaluate (p,s))) <= clock (snd (evaluate (q,u))).
Proof.
intros Edge. destruct Edge;
rewrite (evaluate_eqn _) at 1; cbn [evaluate_body]; try rewrite fix_clock_evaluate.
- rewrite H. rewrite (proj2 (bool_decide_spec _) H0).
change (set_var x val s) with (set_locals (locals s |+ (x,val)) s).
destruct (evaluate (p,set_locals (locals s |+ (x,val)) s)); reflexivity.
- destruct (evaluate (p,s)) as [[res|] next].
+ reflexivity.
+ apply (eval_exit_le q next).
- now rewrite H.
- rewrite H. cbn [ValWord]. now destruct (negb _).
- resume_entry H.
destruct (evaluate (body,set_locals ls (dec_clock s))) as [[res|] next];
[destruct res|]; try reflexivity.
+ destruct (negb _); [reflexivity|].
destruct kind as [[[[k name]|] handler]|]; try reflexivity.
destruct (is_valid_value _ _ _ _); destruct k; reflexivity.
+ destruct kind as [[dst [[tag [key handler]]|]]|]; try reflexivity.
destruct (bool_decide _); [|reflexivity].
destruct (FLOOKUP (eshapes s) _); [|reflexivity].
destruct (_ && _)%bool; [|reflexivity].
later_clock.
- resume_entry H.
destruct (evaluate (body,set_locals ls (dec_clock s))) as [[res|] next];
[destruct res|]; try reflexivity.
destruct (_ && _)%bool; [|reflexivity].
destruct (evaluate (q,_)) as [rr finish] eqn:Tail.
pose proof (evaluate_clock _ _ _ _ Tail) as Clock.
exact Clock.
- rewrite H. cbn [ValWord]. assert (Nonzero : bool_decide (w = n2w 0) = false).
{ destruct (bool_decide _) eqn:Zero; [apply bool_decide_spec in Zero; contradiction|reflexivity]. }
rewrite Nonzero, (proj2 (N.eqb_neq _ _) H1).
cbn [negb].
destruct (evaluate (p,dec_clock s)) as [[res|] next]; [destruct res|];
try reflexivity; apply (eval_exit_le _ next).
- rewrite H. cbn [ValWord]. assert (Nonzero : bool_decide (w = n2w 0) = false).
{ destruct (bool_decide _) eqn:Zero; [apply bool_decide_spec in Zero; contradiction|reflexivity]. }
rewrite Nonzero, (proj2 (N.eqb_neq _ _) H1).
cbn [negb]. rewrite H2. destruct H3 as [->| ->]; reflexivity.
- resume_entry H. rewrite H0.
rewrite (proj2 (bool_decide_spec _) eq_refl), H1.
rewrite (proj2 (bool_decide_spec _) H2), H3. reflexivity.
- resume_entry H. rewrite H0.
rewrite (proj2 (bool_decide_spec _) H1), (proj2 (bool_decide_spec _) H2).
destruct (evaluate (q,_)); reflexivity.
Qed.

Theorem reached_exit_clock {F} root (start : state 64 F) p s :
reached root start p s -> clock (snd (evaluate (root,start))) <= clock s.
Proof.
intros Path.
assert (Bound : clock (snd (evaluate (root,start))) <= clock (snd (evaluate (p,s)))).
{ induction Path; [reflexivity|].
eapply N.le_trans; [exact IHPath|exact (child_exit_clock _ _ _ _ H)]. }
eapply N.le_trans; [exact Bound|].
destruct (evaluate (p,s)) as [r t] eqn:Run. exact (evaluate_clock _ _ _ _ Run).
Qed.
End Qz63b.

Module Qz63c.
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

Local Abbreviation alloc_body := (function_body guestFn_alloc).

Lemma heap_alloc_binding_cases {F} key sh args tail (s t : state 64 F) r :
code s = guest_table ->
evaluate (DecCall key sh (strlit "alloc") args tail,s) = (r,t) ->
(forall a, memory t a = memory s a) \/
exists size ls v mid last,
extra.OPT_MMAP (eval s) args = Some [ValWord size] /\
has_word (set_locals ls (dec_clock s)) (strlit "n") size /\
evaluate (alloc_body,set_locals ls (dec_clock s)) = (Some (panSem.Return v),mid) /\
evaluate (tail,set_var key v (set_locals (locals s) mid)) = (r,last) /\
memory t = memory last /\ (forall a, memory mid a = memory s a).
Proof.
intros Code Run. rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args; [|injection Run as <- <-; now left].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:Lookup;
[|injection Run as <- <-; now left].
destruct (clock s =? 0); [injection Run as <- <-; now left|].
rewrite fix_clock_evaluate in Run.
rewrite Code in Lookup.
destruct (unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup) as (size & -> & Param & ->).
destruct (evaluate (alloc_body,_)) as [res mid] eqn:Allocated.
assert (Mem : forall a, memory mid a = memory s a).
{ intro a. apply (read_table_keeps_cell alloc_body (set_locals ls (dec_clock s)) mid res a).
- exact Code.
- vm_compute; reflexivity.
- reflexivity.
- exact Allocated. }
destruct res as [[]|]; try solve [injection Run as <- <-; now left].
destruct (_ && _)%bool in Run; [|injection Run as <- <-; now left].
destruct (evaluate (tail,_)) as [rr last] eqn:Tail. injection Run as <- <-.
right. exists size,ls,v,mid,last. repeat split; try assumption.
Qed.

Section RecordPrefix.
Variables (slot_key:mlstring) (width:N).
Definition record_prefix_all {F} p :=
forall (s t : state 64 F) tab r,
mapped s -> has_word s slot_key tab -> w2n tab + width <= dimword 64 ->
evaluate (p,s) = (r,t) -> forall a, w2n a+8 <= w2n tab -> memory t a = memory s a.

Lemma record_all_return {F} e : @record_prefix_all F (panLang.Return e).
Proof.
intros s t tab r _ _ _ Run a _.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run.
destruct (eval s e); [destruct (_ <=? _) in Run|]; injection Run as _ <-; reflexivity.
Qed.

Lemma record_all_local {F} k sh e q :
k <> slot_key -> @record_prefix_all F q -> @record_prefix_all F (Dec k sh e q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run.
destruct (eval s e) as [v|]; [|injection Run as _ <-; reflexivity].
destruct (bool_decide _); [|injection Run as _ <-; reflexivity].
destruct (evaluate (q,_)) as [rr last] eqn:Body. injection Run as <- <-.
exact (Tail (set_var k v s) last tab rr Map (bind_other _ _ _ _ _ Name Ptr)
Fit Body a Below).
Qed.

Lemma record_all_allocate {F} k sh args q :
k <> slot_key -> @record_prefix_all F q ->
@record_prefix_all F (DecCall k sh (strlit "alloc") args q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
destruct (heap_alloc_binding_cases k sh args q s t r (proj1 Map) Run)
as [Keep|(size & ls & v & mid & last & _ & _ & Alloc & Execute & Memory & Keep)].
- exact (Keep a).
- rewrite Memory.
set (entry := set_var k v (set_locals (locals s) mid)) in *.
assert (EPtr : has_word entry slot_key tab) by (apply bind_other; [exact Name|exact Ptr]).
assert (EMap : mapped entry) by
exact (mapped_preserved _ (set_locals ls (dec_clock s)) _ _ Alloc Map).
rewrite (Tail entry last tab r EMap EPtr Fit Execute a Below).
exact (Keep a).
Qed.

Lemma record_all_store {F} e off q :
off < width -> @record_prefix_all F q ->
@record_prefix_all F (Seq (Store (increment slot_key (n2w off)) e) q).
Proof.
intros Offset Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run. rewrite fix_clock_evaluate in Run.
destruct (evaluate (Store (increment slot_key (n2w off)) e,s)) as [rr next] eqn:Write.
destruct rr as [res|].
- injection Run as <- <-. rewrite evaluate_eqn in Write. cbn [evaluate_body] in Write.
rewrite (increment_eval _ _ _ _ Ptr) in Write. cbn [ValWord] in Write.
destruct (eval s e); [|injection Write as _ <-; reflexivity].
destruct (mem_stores _ _ _ _) in Write; [discriminate Write|].
injection Write as _ <-. reflexivity.
- assert (NextPtr : has_word next slot_key tab) by
(unfold has_word; rewrite (proj1 (store_keeps_bindings _ _ _ _ Write)); exact Ptr).
rewrite (Tail next t tab r (mapped_preserved _ _ _ _ Write Map) NextPtr Fit Run a Below).
eapply (store_above s next _ _ (tab + n2w off)%w (w2n tab) Map
(increment_eval _ _ _ _ Ptr)); [rewrite frame_slot_offset by lia; lia|exact Write|lia].
Qed.

Lemma record_all_read {F} head q :
read_only no_reads head = true -> Qz3e.framed slot_key head = true ->
@record_prefix_all F q -> @record_prefix_all F (Seq head q).
Proof.
intros Read Frame Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run. rewrite fix_clock_evaluate in Run.
destruct (evaluate (head,s)) as [rr next] eqn:First.
pose proof (f_equal fst (read_only_sound _ (@no_reads_sound F) _ Read
_ _ _ (proj1 Map) First)) as Same.
destruct rr.
- injection Run as <- <-. exact (f_equal (fun m => m a) Same).
- assert (NextPtr : has_word next slot_key tab) by
(unfold has_word; rewrite (Qz3e.framed_sound _ _ Frame _ _ _ First Logic.I); exact Ptr).
rewrite (Tail next t tab r (mapped_preserved _ _ _ _ First Map) NextPtr Fit Run a Below).
exact (f_equal (fun m => m a) Same).
Qed.

End RecordPrefix.

Definition header_prefix_all {F}:=@record_prefix_all (strlit "t") 88 F.
Lemma header_all_return {F} e : @header_prefix_all F (panLang.Return e).
Proof. exact(@record_all_return (strlit "t") 88 F e). Qed.

Lemma header_all_local {F} k sh e q :
k <> strlit "t" -> @header_prefix_all F q -> @header_prefix_all F (Dec k sh e q).
Proof. exact(@record_all_local (strlit "t") 88 F k sh e q). Qed.

Lemma header_all_allocate {F} k sh args q :
k <> strlit "t" -> @header_prefix_all F q ->
@header_prefix_all F (DecCall k sh (strlit "alloc") args q).
Proof. exact(@record_all_allocate (strlit "t") 88 F k sh args q). Qed.

Lemma header_all_store {F} e off q :
off < 88 -> @header_prefix_all F q ->
@header_prefix_all F (Seq (Store (increment (strlit "t") (n2w off)) e) q).
Proof. exact(@record_all_store (strlit "t") 88 F e off q). Qed.

Lemma header_all_read {F} head q :
read_only no_reads head = true -> Qz3e.framed (strlit "t") head = true ->
@header_prefix_all F q -> @header_prefix_all F (Seq head q).
Proof. exact(@record_all_read (strlit "t") 88 F head q). Qed.

Lemma checked_header_prefix_all {F} : @header_prefix_all F constructor_tail.
Proof.
unfold constructor_tail, function_body. cbn [guestFn_htab_new body].
repeat first [apply header_all_return|apply header_all_local; [discriminate|]|
apply header_all_allocate; [discriminate|]|
lazymatch goal with |- header_prefix_all (Seq (Store (Op asm.Add [_;Const (n2w ?off)]) ?e) ?q) =>
apply (header_all_store e off q); [vm_compute; reflexivity|] end|
apply header_all_read; [reflexivity|reflexivity|]].
Qed.

Theorem fresh_table_keeps_cell {F} (s t : state 64 F) hp r a :
mapped s -> heap_ptr_at s hp -> w2n hp <= w2n heap_limit ->
w2n a + 8 <= w2n hp ->
evaluate (function_body guestFn_htab_new,s) = (r,t) ->
memory t a = memory s a.
Proof.
intros Map Heap Limit Below Run.
change (evaluate (DecCall (strlit "t") One (strlit "alloc")
[Const (n2w 88)] constructor_tail,s) = (r,t)) in Run.
destruct (heap_alloc_binding_cases _ _ _ _ s t r (proj1 Map) Run)
as [Keep|(size & ls & val & mid & last & Args & Param & Alloc & Tail & Memory & Keep)].
- exact (Keep a).
- change (Some [ValWord (n2w 88 : word 64)] = Some [ValWord size]) in Args.
injection Args as <-.
destruct (heap_alloc_return (set_locals ls (dec_clock s)) mid (n2w 88) val
(proj1 Map) Param Alloc) as (base & Base & Size & _ & -> & _ & _).
change (heap_ptr_at s base) in Base. unfold heap_ptr_at in Heap, Base.
rewrite Heap in Base. injection Base as <-.
specialize (Size Limit).
change (w2n (n2w 88 : word 64)) with 88 in Size.
assert (Fit : w2n hp + 88 <= dimword 64) by
(pose proof (w2n_lt (heap_next hp (n2w 88))); lia).
rewrite Memory.
set (entry := set_var (strlit "t") (ValWord hp) (set_locals (locals s) mid)) in *.
rewrite (checked_header_prefix_all entry last hp r
(mapped_preserved _ (set_locals ls (dec_clock s)) _ _ Alloc Map)
(bind_same _ _ _) Fit Tail a Below).
exact (Keep a).
Qed.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.




Import Qz63b Qz5f6.
End Qz63c.

Module Qz63d.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5f5 Qz5da Qz31c Qz4b Qz1a3.
Import Qz634 Qz3.
Definition table_set_entry_observer (p:prog 64) :=
match p with Dec key _ _ _ => bool_decide(key=strlit "klen") | _=>false end.
Example setter_floor_checked :
forallb(excluded_entry table_set_entry_observer Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz63d.

Module Qz63e.
Import Base Classical.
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
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Import Qz545 Qz544.
Import Qz5c7.
Lemma leaf_copy_outside_key {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
forall a,(w2n a+8<=w2n keys+idx*stride \/ w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Theorem constructed_leaf_outside_writes {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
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
intros a Outside Out Dist CountDist.
transitivity(memory u a).
2:{ exact(leaf_copy_outside_key two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy a Outside). }
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.

Import Qz538.
Theorem constructed_leaf_before_arrays {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V Layout Run a Before Count.
pose proof Layout as ((H & NRoom & ORoom) & Ix & Pos & Low & Space & _).
apply(constructed_leaf_outside_writes s t tab idx size stride keys nodes order pos cap value ret Code T I V Layout Run a);[left;lia| | |exact Count].
- intros (off & Off & Eq). apply(f_equal w2n) in Eq.
destruct Off as [<-|[<-|[<-|[<-|[]]]]];
rewrite (bounded_node_field nodes idx _ cap) in Eq by
(first [exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n heap_limit) with 2952790016 in ORoom;lia]);lia.
- intros Eq. apply(f_equal w2n) in Eq. rewrite(order_slot_unsigned _ _ cap ORoom Pos) in Eq;lia.
Qed.
End Qz63e.

Module Qz63f.
Import Base Classical.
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
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz547.
Import Qz5c7.
Import Qz63e Qz544.
Theorem unused_leaf_write_exclusions {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n a) ->
~internal_cells nodes next a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->
memory t a=memory s a.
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
intros cell KeyOut NodeOut OrderOut CountOut NextOut.
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) as Lp.
transitivity(memory pre cell);[exact(constructed_leaf_outside_writes pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Lp Tail cell KeyOut NodeOut OrderOut CountOut)|].
change(memory z cell=memory entry cell);apply Outside.
exact NextOut.
Qed.
End Qz63f.

Module Qz640.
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
Import Qz15c Qz57f.
Import Qz580.
Lemma key_relocation_cells {F} (s t:state 64 F) tab heap old cap stride lanes q ret:
stride=8*lanes ->
growth_stage_entry s tab heap cap stride ->gas_cell s tab 32=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+(cap+1)*stride<=w2n heap ->
(2*cap+1)*stride<dimword 64 ->(cap+1)*stride+32<dimword 64 ->
evaluate(grow_stage(strlit "keys")32(Var Local(strlit "stride"))q,s)=(Some(panSem.Return ret),t) ->
exists (w fin:state 64 F) next,growth_stage_entry w tab next cap stride /\w2n heap+(2*cap+1)*stride<=w2n next /\gas_cell w tab 32=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i,w2n i<(cap+1)*lanes ->memory w(order_slot heap i)=memory s(order_slot old i).
Proof.
intros Str (Code & T & Loc & N & Hp & Below & Limit) Old As Ad Apart Large Small E.
destruct(heap_bind_frames (strlit "keys") _ _ s t heap _ ret Code Hp Limit (growth_amount_named s _ (Var Local(strlit "stride")) _ stride N (proj2 Loc)) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:growth_locals u cap stride) by(destruct Loc as (I & K);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:has_word u(strlit "keys")heap) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert(Room:w2n heap+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt next);nia).
assert(Source:eval u(table_arg 32)=Some(ValWord old)) by(eapply copied_table_source;[exact Tu|unfold gas_cell;rewrite Mu;exact Old|exact Copy]).
pose proof(grow_amount_eval u (Var Local(strlit "stride")) cap stride (proj1 Locu) (proj2 Locu)) as Bytes.
assert(BytesEq:(cap+1)*stride=8*((cap+1)*lanes)) by nia.
rewrite BytesEq in Bytes,Room,Small,Apart.
pose proof(order_slots_copy_call u v (Var Local(strlit "keys")) _ _ old heap ((cap+1)*lanes) Cu Dest Source Bytes ltac:(lia) As Ad Apart Room Copy) as Moved.
pose proof(proj1(discard_done _ _ _ _ Copy)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v(strlit "keys")heap) by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Dv Put) as (_ & Slot & Other).
assert(Global:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert(Ew:growth_stage_entry w tab next cap stride).
{ unfold growth_stage_entry;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold has_word;rewrite Lw;exact Tv|split;[unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold has_word;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold heap_ptr_at;rewrite Gw,Global;exact Hu|split;nia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n) in Eq;rewrite order_slot_offset,!frame_slot_offset in Eq by lia;lia.
Qed.
End Qz640.

Module Qz641.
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
Import Qz580 Qz15c.
Import Qz640.
Theorem grown_array_retains_keys {F} (s t:state 64 F) tab heap old cap stride lanes ret:
stride=8*lanes -> aligned 3 heap ->
growth_stage_entry s tab heap cap stride ->gas_cell s tab 32=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
forall idx,w2n idx<(cap+1)*lanes ->memory t(order_slot heap idx)=memory s(order_slot old idx).
Proof.
intros Str Ah Entry Old Align Low End Fit Large Run;unfold grow_arrays in Run.
pose proof Entry as (_ & _ & _ & _ & _ & Before & Limit).
destruct(key_relocation_cells s t tab heap old cap stride lanes _ ret Str Entry Old Align Ah End (Large stride ltac:(auto)) (Fit stride ltac:(auto)) Run) as (w & fin & nodes & Ew & KeyRoom & Ptr & R1 & F1 & Copied).
destruct(relocation_memory_below (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as (order & x & z & Ex & NodeRoom & _ & AO & KeepN & R2 & F2).
destruct(relocation_memory_below (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as (stop & y & last & Ey & OrderRoom & _ & _ & KeepO & R3 & F3).
destruct Ey as (_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as Finish.
intros idx Ix.
assert(Dst:w2n(order_slot heap idx)=w2n heap+8*w2n idx) by(rewrite order_slot_offset;apply frame_slot_offset;pose proof(w2n_lt nodes);nia).
assert(Header:forall f:N,f<=80 ->w2n(tab+n2w f)%w=w2n tab+f) by(intros;apply frame_slot_offset;pose proof(w2n_lt heap);lia).
rewrite <-F1,<-F2,<-F3,Finish,KeepO,KeepN;try solve[exact(Copied idx Ix)|nia|intro Eq;apply(f_equal w2n) in Eq;rewrite Header in Eq by lia;lia].
Qed.

Theorem grown_table_preserves_keys {F} (s t:state 64 F) tab heap old cap stride lanes ret:
stride=8*lanes -> aligned 3 heap ->
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
gas_cell s tab 32=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> forall idx,w2n idx<(cap+1)*lanes ->memory t(order_slot heap idx)=memory s(order_slot old idx).
Proof.
intros Str Ah Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grown_array_retains_keys st last tab heap old cap stride lanes ret Str Ah);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz641.

Module Qz642.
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
Import Qz580 Qz15c.
Import Qz640.
Import Parameters SourceSemantics.
Import Qz328 Qz558 Qz553 Qz594 Qz595 Qz54c Qz560 Qz598 Qz641.
Lemma relocated_word_bytes {F} (s t:state 64 F) old fresh words:
mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 fresh ->
sourceBase<=w2n old ->w2n old+8*words<=scratchStart ->
sourceBase<=w2n fresh ->w2n fresh+8*words<=scratchStart ->
(forall i,w2n i<words ->memory t(order_slot fresh i)=memory s(order_slot old i)) ->
forall off,off<8*words ->loaded_byte t(byte_offset fresh off)=loaded_byte s(byte_offset old off).
Proof.
intros Ms Mt End Ao Af Lo Ro Lf Rf Cells off B.
set(i:=off/8);set(j:=off mod 8).
assert(I:i<words) by(unfold i;lia).
assert(J:j<8) by(unfold j;apply N.mod_lt;discriminate).
assert(Off:off=8*i+j) by(apply N.div_mod;discriminate).
assert(Small:scratchStart<dimword 64) by reflexivity.
assert(Lane:forall (p:word 64),aligned 3 p ->sourceBase<=w2n p ->w2n p+8*words<=scratchStart ->
aligned 3(byte_offset p(8*i)) /\ ordinaryDomain(byte_offset p(8*i))).
{ intros p A LoP Room.
assert(Al:aligned 3(byte_offset p(8*i))) by(apply aligned_offset;[exact A|lia|lia]).
split;[exact Al|apply heap_word_access;try rewrite byte_offset_value by lia;lia || assumption]. }
destruct(Lane old Ao Lo Ro) as (A1 & D1);destruct(Lane fresh Af Lf Rf) as (A2 & D2).
assert(Iw:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
specialize(Cells(n2w i)ltac:(rewrite Iw;exact I));rewrite !order_slot_offset,Iw in Cells.
change(memory t(byte_offset fresh(8*i))=memory s(byte_offset old(8*i))) in Cells.
destruct(memory s(byte_offset old(8*i))) as [w] eqn:Src.
rewrite Off,<-!offset_add.
unfold byte_offset at 1 3.
rewrite(aligned_byte_read t _ w j A2 ltac:(rewrite(proj2 Mt);exact D2) Cells J),
(aligned_byte_read s _ w j A1 ltac:(rewrite(proj2 Ms);exact D1) Src J),End;reflexivity.
Qed.
Theorem grown_table_preserves_key_bits {F} (s t:state 64 F) tab heap old cap stride lanes size ret:
stride=8*lanes ->size<=stride ->mapped s ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
sourceBase<=w2n old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 heap ->memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=Word(n2w stride) ->gas_cell s tab 32=Word old ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->
key_bit t(slot_address heap i stride)q=key_bit s(slot_address old i stride)q.
Proof.
intros Str Width Map T Hp Base Header SrcEnd Limit Ao Ah D C Ds S Old Fit Large Run.
assert(Before:w2n tab+88<=w2n heap) by lia.
pose proof(grown_table_preserves_keys s t tab heap old cap stride lanes ret Str Ah (proj1 Map) T Hp Before Limit D C Ds S Old Ao Header SrcEnd Fit Large Run) as Cells.
destruct(grow_relocated_arrays s t tab heap cap stride ret (proj1 Map) T Hp Before Limit D C Ds S Fit Large Run) as ((nodes & order & (_ & NodeEnd & OrdEnd) & _ & KeyEnd & _) & _).
change(w2n heap_limit) with scratchStart in *.
assert(Suffix:w2n heap+8*((cap+1)*lanes)<=scratchStart) by nia.
pose proof(relocated_word_bytes s t old heap ((cap+1)*lanes) Map (mapped_preserved _ _ _ _ Run Map)
(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Ao Ah Base ltac:(nia) ltac:(lia) Suffix Cells) as Bytes.
intros i q I Q;set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact I).
unfold key_bit;fold j;unfold slot_address;change (loaded_byte t(byte_offset(byte_offset heap(w2n i*stride))j)) with (loaded_byte t(byte_offset heap(w2n i*stride)+n2w j)%w).
change(byte_offset heap(w2n i*stride)+n2w j)%w with (byte_offset(byte_offset heap(w2n i*stride))j).
change(byte_offset old(w2n i*stride)+n2w j)%w with (byte_offset(byte_offset old(w2n i*stride))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End Qz642.

Module Qz643.
Import Base Classical.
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
Import Qz17f.
Import Qz185.
Import Qz555.
Import alignment.
Lemma final_growth_aligned {F} (s t:state 64 F) cap stride tab order ret:
growth_stage_entry s tab order cap stride ->
evaluate(grow_stage(strlit "order")48(Const(n2w 8))grow_finish,s)=(Some(panSem.Return ret),t) ->
forall stop,heap_ptr_at t stop ->aligned 3 stop.
Proof.
intros (C & T & L & N & Hp & Room & Lim) Run stop Read.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & last & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(growth_amount_named _ _ _ _ _ N (eq_refl:eval s(Const(n2w 8))=Some(ValWord(n2w 8)))) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(heap_alloc_return entry z _ val C ltac:(reflexivity) Call) as (base & _ & _ & _ & -> & _ & G) end.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(globals_check_sound _ copy_globals_env q eq_refl st last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Same end.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord stop)) in Read;rewrite Same in Read;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord stop)) in Read.
rewrite G,FLOOKUP_UPDATE in Read;injection Read as <-;apply aligned_align.
Qed.
Lemma relocated_stages_frontier {F} (s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
(relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n heap_limit /\aligned 3 stop.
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
assert (Heap:exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n heap_limit /\aligned 3 stop).
{ assert(H:heap_ptr_at z stop) by(unfold heap_ptr_at;rewrite <-G3,(globals_check_sound _ copy_globals_env grow_finish eq_refl y last _ Cy Run3);exact Hp).
exists order,stop;split;[rewrite(Last 48 ltac:(auto));exact Ord|split;[unfold heap_ptr_at;rewrite <-G1,<-G2;exact H|]].
split;[exact OrderRoom|split;[exact Limit|exact(final_growth_aligned x z cap stride tab order ret Ex Run2 stop H)]]. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold array_ranges;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite (Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite (Last 40 ltac:(auto)),KeepO by lia;rewrite (Last 48 ltac:(auto));auto.
- rewrite (Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem grow_relocation_frontier {F} (s t:state 64 F) tab heap cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n heap_limit /\aligned 3 stop.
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
lazymatch type of End with evaluate(_,?st)=_=>apply (relocated_stages_frontier st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz643.

Module Qz644.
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
Import Qz328 Qz57e Qz185 Qz162 Qz53e Qz17 Qz46.
Import Qz581 Qz582 Qz17f Qz15c Qz183.
Import Qz180.
Import Qz181 Qz577 Qz51c Qz538 Qz543.
Import Qz57d.
Lemma finish_node_footprint {F} (s t:state 64 F) tab idx ret:
has_word s(strlit "t")tab ->leaf_table_slot s tab 64 idx ->
evaluate(node_finish,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(tab+n2w 64)%w -> memory t a=memory s a.
Proof.
intros T [D64 Next] Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Writes & ->).
change(eval s(table_arg 64)=Some v) in Read;rewrite(header_read_at _ _ _ _ T D64 Next) in Read;injection Read as <-.
set(pre:=set_var(strlit "n")(ValWord idx)s) in *.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Np:has_word pre(strlit "n")idx) by apply bind_same.
destruct(return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 64) Tp) (increment_eval _ _ _ (n2w 1) Np) Put) as (_ & Slot & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as (L & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L,Np in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
exact Other.
Qed.
Theorem grow_call_node_cells {F} (s t:state 64 F) tab heap old cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
gas_cell s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
exists nodes,gas_cell t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word nodes i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane))).
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Old Al Lo Hi Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grown_table_preserves_node_cells entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
End Qz644.

Module Qz645.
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
Import Qz57a Qz57c.
Import Qz39b.
Definition growth_header_offset (off:N) := off=16 \/ off=32 \/ off=40 \/ off=48 \/ off=80.
Theorem grow_arrays_outside {F}(s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold grow_arrays in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_below (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as(nodes & w & fin & Ew & KRoom & _ & _ & KeepK & R1 & F1).
destruct(relocation_memory_below (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as(order & x & z & Ex & NRoom & _ & _ & KeepN & R2 & F2).
destruct(relocation_memory_below (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as(stop & y & last & Ey & ORoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as End.
rewrite <-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try (apply Apart;unfold growth_header_offset;tauto);lia.
Qed.
Theorem grow_preserves_outside {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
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
lazymatch type of End with evaluate(_,?st)=_=>apply (grow_arrays_outside st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz645.

Module Qz646.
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
Import Qz580 Qz15c.
Import Qz640.
Import Parameters SourceSemantics.
Import Qz328 Qz558 Qz553 Qz594 Qz595 Qz54c Qz560 Qz641.
Import Qz183 Qz642 Qz57d Qz599 Qz59c Qz186 Qz53e.
Import Qz643 Qz5c5 Qz5bb Qz17c.

Import Qz54d Qz181 Qz598 Qz4c.
Import Qz15e Qz180.
Import Qz645 Qz644 Qz17f Qz5d2 Qz64.
Lemma grow_call_outside {F}(s t:state 64 F) tab heap cap stride idx:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 64 idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
leaf_table_slot t tab 64 idx /\(forall cell,w2n cell+8<=w2n heap ->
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
- exact(grow_preserves_outside en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem node_allocation_outside {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (Test:eval two grow_node_test=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next)) as [Grow|No].
- change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_outside two u tab heap cap stride next Code T2 Hp Low Lim (conj Dc C) (conj Ds S) (conj Dn Nv) Fit Large Guard) as(Slot & Frame).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
exact(eq_trans(finish_node_footprint u finish tab next ret Tu Slot End cell Dist)(Frame cell Below (fun off H=>Apart off (or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u)) in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(finish_node_footprint two finish tab next ret T2 (conj Dn Nv) End cell Dist).
Qed.
End Qz646.

Module Qz647.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz646 Qz39b Qz638 Qz645 Qz3 Qz5 Qz17c Qz162 Qz4b Qz46 Qz170 Qz17f Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem allocating_node_keeps_saved_packet {F} (s t:state 64 F)
tab heap cap stride next ret out scratch frame:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
w2n out+96<=w2n heap ->
(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall a,cells(saved_arena_packet out scratch frame)a -> memory t a=memory s a.
Proof.
intros Code Table Header Heap Fits Limit Cap Small Large Room Apart Run a Owned.
apply(node_allocation_outside s t tab heap cap stride next ret Code Table Header Heap Fits
Limit Cap Small Large Run a (saved_arena_packet_owned_below _ _ _ _ Room a Owned)).
intros off Offset Clash. unfold growth_header_offset in Offset.
cbn [saved_arena_packet separating_conjunction word_points_to cells] in Owned.
apply(f_equal w2n) in Clash. destruct Owned as [->| ->];
rewrite !frame_slot_offset in Clash by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qz647.

Module Qz648.
Import Base Classical.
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
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz556.
Import Qz646 Qz547 Qz5c7 Qz5c8 Qz5bb.
Import Qz63e Qz647 Qz638 Qz39b.
Theorem growing_leaf_keeps_saved_cells {F} (s t:state 64 F) tab heap next size stride keys nodes order pos cap value ret out scratch frame :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
2<=cap -> cap<w2n next<=cap+1 -> insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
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

intros Fits Apart cell Owned.
pose proof(saved_arena_packet_owned_below out scratch frame heap Fits cell Owned) as Below.
pose proof(next_leaf_layout pre tab heap ns ord pos size stride (2*cap) next Lz ltac:(lia)) as Lp.
transitivity(memory pre cell).
- apply(constructed_leaf_before_arrays pre fin tab next size stride heap ns ord pos (2*cap) value ret Cp Tp (bind_same _ _ _) Vp Lp Tail cell Below).
intros Eq;apply(f_equal w2n) in Eq;cbn [saved_arena_packet separating_conjunction word_points_to cells] in Owned.
destruct Owned as [->| ->];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia.
- exact(allocating_node_keeps_saved_packet entry z tab heap cap stride next _ out scratch frame (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Fits Apart Node cell Owned).
Qed.
End Qz648.

Module Qz649.
Import Base Classical.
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
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz547.
Import Qz5c7.
Import Qz63e Qz544.
Import Qz63f Qz648 Qz39b Qz638 Qz538.
Definition outside_array (cell base:word 64) (size:N) :=
w2n cell+8<=w2n base \/ w2n base+size<=w2n cell.

Lemma outside_array_excludes_node tab nodes order cap idx a :
array_ranges tab nodes order cap ->w2n idx<=cap ->outside_array a nodes ((cap+1)*32) ->
~internal_cells nodes idx a.
Proof.
intros (_ & NR & ORoom) Ix N;unfold outside_array in N.
intros (off & Field & Eq). apply(f_equal w2n) in Eq.
destruct Field as [<-|[<-|[<-|[<-|[]]]]];
rewrite (bounded_node_field nodes idx _ cap) in Eq by
(first [exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n heap_limit) with 2952790016 in ORoom;lia]);
rewrite w2n_n2w in Eq;change(dimword 64) with 18446744073709551616 in Eq;rewrite N.mod_small in Eq by lia;destruct N;lia.
Qed.

Theorem leaf_allocation_keeps_saved_cells {F} (s t:state 64 F)
tab heap next size stride keys nodes order pos cap value ret out scratch frame :
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->
w2n heap<=w2n heap_limit ->2<=cap ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
(forall a,cells(saved_arena_packet out scratch frame)a ->
outside_array a keys ((cap+1)*stride) /\outside_array a nodes ((cap+1)*32) /\
outside_array a order ((cap+1)*8)) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,cells(saved_arena_packet out scratch frame)a ->memory t a=memory s a.
Proof.
intros M T V Head Hp Low Lim Min Max Pos Layout Fits Apart Arrays Run a Owned.
destruct(N.le_gt_cases(w2n next)cap) as [InCap|Grow].
2:{ exact(growing_leaf_keeps_saved_cells s t tab heap next size stride keys nodes order pos cap
value ret out scratch frame M T V Head Hp Low Lim Min (conj Grow Max) Layout Run Fits Apart a Owned). }
destruct(Arrays a Owned) as [K [N O]];unfold outside_array in *.
pose proof Layout as ((TH & NR & ORoom) & KL & KR & P & W & _).
assert(Header:forall off,off<88 ->a<>(tab+n2w off)%w).
{ intros off Bound Eq;apply(f_equal w2n) in Eq.
cbn [saved_arena_packet separating_conjunction word_points_to cells] in Owned.
destruct Owned as [->| ->];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia. }
apply(unused_leaf_write_exclusions s t tab next size stride keys nodes order pos cap value ret
M T V Head InCap (Pos InCap) Layout Run a).
- destruct K as [K|K];[left;lia|right].
pose proof(N.mul_le_mono_r _ _ stride InCap) as Step. rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(outside_array_excludes_node tab nodes order cap next a);[exact(proj1 Layout)|exact InCap|exact N].
- intro Eq. apply(f_equal w2n) in Eq. rewrite(order_slot_unsigned _ _ cap ORoom P) in Eq;destruct O;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End Qz649.

Module Qz64a.
Import Base Classical.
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

Import Qz51c Qz53f.
Import Qz543.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5bb Qz186.
Import Qz189 Qz527 Qz5c7 Qz5c8 Qz59b Qz529 Qz548 Qz544.
Import Qz649.
Lemma relink_outside_regions {F}(s t:state 64 F) tab nodes order cap ni nl n p ret cell:
array_ranges tab nodes order cap ->cell<>(tab+n2w 56)%w -> outside_array cell nodes ((cap+1)*32) ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R Header A BI BL BN BP T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run cell) as[Same|(w & _ & In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->cell<>node_field_word nodes i(n2w off)) by(intros i off Ix Off Eq;apply(outside_array_excludes_node tab nodes order cap i cell R Ix A);exists off;auto).
cbn [relink_word_pairs List.In] in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem internal_outside_regions {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->forall cell,cell<>(tab+n2w 56)%w ->cell<>(tab+n2w 64)%w ->outside_array cell nodes ((cap+1)*32) ->memory t cell=memory s cell.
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
intros cell Root Count Apart;transitivity(memory pre cell).
- eapply(relink_outside_regions pre fin tab nodes order cap ni nl n p ret cell Range Root Apart BI BL BN BP Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].
- destruct Layout as((R & _ & _ & _ & _ & _ & _ & _ & Ns0 & _) & Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia]).
assert(H:unused_node_header entry tab ni(n2w cap)) by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(unused_internal_words entry z tab nodes ni (n2w cap) d _ Code eq_refl eq_refl H Bound Ns0 Call) as(_ & Writes).
change(memory z cell=memory entry cell);rewrite Writes,initialized_word_elsewhere by exact(outside_array_excludes_node tab nodes order cap ni cell R BI Apart);destruct(decide _);[exfalso;apply Count;congruence|reflexivity].
Qed.
End Qz64a.

Module Qz64b.
Import Base Classical.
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
Import Qz5b9 Qz5a9 Qz598 Qz560 Qz561 Qz599.
Import Qz59a Qz189 Qz5bb Qz5bc.
Import Qz5ca Qz5c8 Qz5c7.
Import Qz649 Qz64a Qz638 Qz39b Qz648.
Definition packet_excludes_arrays out scratch frame keys nodes order stride cap :=
forall a,cells(saved_arena_packet out scratch frame)a ->
outside_array a keys ((cap+1)*stride) /\outside_array a nodes ((cap+1)*32) /\outside_array a order ((cap+1)*8).
Lemma packet_excludes_header out scratch frame tab (heap:word 64) :
w2n tab+88<=w2n heap ->w2n out+96<=w2n heap ->
(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall a,cells(saved_arena_packet out scratch frame)a ->forall off,off<88 ->a<>(tab+n2w off)%w.
Proof.
intros Low Fits Apart a Owned off Bound Eq;apply(f_equal w2n) in Eq;
cbn [saved_arena_packet separating_conjunction word_points_to cells] in Owned.
destruct Owned as [->| ->];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia.
Qed.
Theorem spare_pair_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Room Pos BN BP Hp Low Lim Min M T Bit V N P Run.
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
intros Fits Apart Arrays cell Owned;
pose proof(packet_excludes_header _ _ _ _ _ Low Fits Apart cell Owned) as Header;
transitivity(memory pre cell).
- exact(internal_outside_regions pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) BN BP (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell (Header 56 ltac:(lia)) (Header 64 ltac:(lia)) (proj1(proj2(Arrays cell Owned)))).
- exact(leaf_allocation_keeps_saved_cells entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos) Lay Fits Apart Arrays Call cell Owned).
Qed.
End Qz64b.

Module Qz64c.
Import Base Classical.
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
Import Qz186 Qz518.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz556.
Import Qz646 Qz547 Qz5c7 Qz5c8 Qz5bb.
Import Qz544 Qz5ab Qz519 Qz5ca Qz563.
Import Qz647 Qz649 Qz638 Qz39b.
Theorem growing_internal_layout_and_cells {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret out scratch frame:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (exists ns ord,array_ranges tab ns ord (2*cap) /\w2n heap<=w2n ns /\leaf_table_slot t tab 40 ns) /\
(w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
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
destruct(grown_node_table_layout entry z tab heap idx size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n idx));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
pose proof Lz as (Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_effect pre fin tab ns idx bit ret Tp (bind_same _ _ _) Bp Ns Tail) as(Id & Domains & Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_ & _ & Space & _);lia|split].
+ change(memaddrs fin (tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ pose proof(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(_ & _ & Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros Fits Apart cell Owned.
pose proof(saved_arena_packet_owned_below out scratch frame heap Fits cell Owned) as Below.
transitivity(memory pre cell).
+ change(memory fin cell=memory pre cell);rewrite Writes,initialized_word_elsewhere;[reflexivity|].
apply(outside_array_excludes_node tab ns ord (2*cap) idx cell Range ltac:(lia)).
left;pose proof Lz as(_ & _ & Space & _);lia.
+ exact(allocating_node_keeps_saved_packet entry z tab heap cap stride idx _ out scratch frame (proj1 M)
eq_refl Head Hp Low Lim ltac:(lia) Fit Large Fits Apart Node cell Owned).
Qed.



Import Qz527.
End Qz64c.

Module Qz64d.
Import Base Classical.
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
Import Qz5b9 Qz5a9 Qz598 Qz560 Qz561 Qz599.
Import Qz59a Qz189 Qz5bb Qz5bc.
Import Qz5ca Qz5c8 Qz5c7.
Import Qz649 Qz64a Qz638 Qz39b Qz648.
Import Qz64b Qz557 Qz64c Qz5d2.
Theorem growing_pair_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n next<=cap+1 ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Hp Low Lim Min Grows BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_leaf_layout entry z tab heap next size stride keys nodes order pos cap value id M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call) as(ns & ord & stop & -> & _ & _ & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=2*cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros Fits Apart cell Owned;
pose proof(packet_excludes_header _ _ _ _ _ Low Fits Apart cell Owned) as Header;
pose proof(saved_arena_packet_owned_below _ _ _ _ Fits cell Owned) as Below;
transitivity(memory pre cell).
- assert(NodeOut:outside_array cell ns ((2*cap+1)*32)) by(left;pose proof Layout as(_ & _ & Room & _);lia).
exact(internal_outside_regions pre fin tab heap ns ord(pos+n2w 1)%w size stride (2*cap)(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) ltac:(lia) ltac:(lia) (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell (Header 56 ltac:(lia)) (Header 64 ltac:(lia)) NodeOut).
- exact(growing_leaf_keeps_saved_cells entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call Fits Apart cell Owned).
Qed.
Theorem internal_resize_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_layout_and_cells entry z tab heap keys nodes order pos size stride cap ni d id out scratch frame M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & (ns & ord & Range & After & Ns) & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
intros Fits Apart cell Owned;
pose proof(packet_excludes_header _ _ _ _ _ Low Fits Apart cell Owned) as Header;
pose proof(saved_arena_packet_owned_below _ _ _ _ Fits cell Owned) as Below;
transitivity(memory pre cell).
- assert(NodeOut:outside_array cell ns ((2*cap+1)*32)) by(left;lia).
eapply(relink_outside_regions pre fin tab ns ord (2*cap) ni nl n p ret cell Range (Header 56 ltac:(lia)) NodeOut ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].

- exact(Frame Fits Apart cell Owned).
Qed.
Theorem edge_pair_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros Fits Apart Arrays cell Owned;transitivity(memory pre cell).
- assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_saved_cells pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret out scratch frame
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail Fits Apart cell Owned).
- exact(leaf_allocation_keeps_saved_cells entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos) Lay Fits Apart Arrays Call cell Owned).
Qed.
End Qz64d.

Module Qz64e.
Import Base Classical.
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

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba Qz5a9 Qz599 Qz58e Qz598 Qz561.
Import Qz5bb Qz5bd.
Import Qz5cb Qz5c7.
Import Qz64d Qz64b Qz39b Qz638.
Theorem searched_pair_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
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
intros Fits Apart Arrays cell Owned;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite <-Final,<-Fr.
assert(Hpu:heap_ptr_at u heap) by(change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u) by(change(mapped(state_frame u));rewrite Fr;exact M).
destruct(N.lt_trichotomy (w2n next) cap) as[Free|[Edge|Full]].
- exact(spare_pair_saved_cells u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU ltac:(lia) (Pos ltac:(lia)) BN BP Hpu Low Lim Min Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(edge_pair_saved_cells u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min Edge (Pos ltac:(lia)) BN BP Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(growing_pair_saved_cells u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min (conj Full Room) BN BP Mu Tu Du Vu I P Tail Fits Apart cell Owned).
Qed.
End Qz64e.

Module Qz64f.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz153 Qz39b Qz59a Qz189 Qz157.

Open Scope N_scope.
Local Opaque evaluate.

Theorem existing_value_keeps_cell {F} (s t : state 64 F) nodes idx value result a :
eval s (table_arg 40) = Some (ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local (strlit "value")) = Some (panSem.Val value) ->
a <> node_field_word nodes idx (n2w 8) ->
evaluate (update_existing,s) = (result,t) -> memory t a = memory s a.
Proof.
intros Nodes Leaf Value Disjoint Run.
change (evaluate (Seq (Store existing_value_address (Var Local (strlit "value")))
(panLang.Return (Const (n2w 0))),s) = (result,t)) in Run.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run. rewrite fix_clock_evaluate in Run.
destruct (evaluate (Store existing_value_address (Var Local (strlit "value")),s))
as [r next] eqn:StoreRun.
assert (Address : eval s existing_value_address =
Some (ValWord (node_field_word nodes idx (n2w 8)))).
{ unfold existing_value_address. cbn [eval extra.OPT_MMAP].
rewrite Nodes, Leaf. reflexivity. }
assert (Keep : memory next a = memory s a).
{ rewrite evaluate_eqn in StoreRun. cbn [evaluate_body] in StoreRun.
rewrite Address, Value in StoreRun.
cbn [ValWord flatten mem_stores] in StoreRun. unfold mem_store in StoreRun.
destruct (classical_dec _) in StoreRun; injection StoreRun as _ <-; [|reflexivity].
cbn [set_memory memory]. rewrite combin.APPLY_UPDATE_THM.
destruct (decide _); congruence. }
destruct r.
- injection Run as _ <-. exact Keep.
- rewrite evaluate_eqn in Run. cbn [evaluate_body eval] in Run.
destruct (_ <=? _) in Run; injection Run as _ <-; exact Keep.
Qed.
End Qz64f.

Module Qz650.
Import Base Classical.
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
Import Qz5cc Qz5c7 Qz5ca.
Import Qz64e Qz64b Qz649 Qz64f Qz5c4 Qz39b Qz638.
Theorem comparison_keeps_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
intros Fits Apart Arrays cell Owned;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(existing_value_keeps_cell pre fin nodes leaf value (Some(panSem.Return ret)) cell).
+ apply(header_read_at pre tab 40 nodes);[unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ intro Eq;apply(outside_array_excludes_node tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia) (proj1(proj2(Arrays cell Owned))));exists 8;split;[cbn;tauto|exact Eq].
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros Fits Apart Arrays cell Owned;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
exact(searched_pair_saved_cells pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) Side Opp Path New Fits Apart Arrays cell Owned).
Qed.
Theorem public_set_keeps_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next value key ret out scratch frame:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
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
intros Fits Apart Arrays cell Owned;change(memory last cell=memory(state_frame s)cell);rewrite <-F0.
apply(comparison_keeps_saved_cells st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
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
- exact Fits.
- exact Apart.
- exact Arrays.
- exact Owned.
Qed.
End Qz650.

Module Qz651.
Import Base Classical.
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
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz64b Qz649 Qz638 Qz39b.
Lemma first_insert_keeps_saved_cells {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap value ret out scratch frame:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> heap_ptr_at s heap ->w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->2<=cap ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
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
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory post cell=memory s cell);rewrite Else.
- exact(leaf_allocation_keeps_saved_cells entry z tab heap idx size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Bound) Layout Fits Apart Arrays Call cell Owned).
- exact(packet_excludes_header _ _ _ _ _ Low Fits Apart cell Owned 56 ltac:(lia)).
Qed.
Theorem empty_setter_keeps_saved_cells {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap value ret out scratch frame:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> heap_ptr_at s heap ->w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->2<=cap ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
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
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory fin cell=memory s cell);rewrite <-Mem.
assert(Heap:heap_ptr_at st0 heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
exact(first_insert_keeps_saved_cells st0 fin tab heap idx size stride keys nodes order pos cap value ret out scratch frame (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R Heap Low Lim Min Fits Apart Arrays cell Owned).
Qed.
End Qz651.

Module Qz652.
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
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz5c4 Qz161 Qz186 Qz17c Qz162.
Definition separated_setter_layout {F} (s:state 64 F) out scratch frame (heap:word 64) :=
exists tab keys nodes order pos size stride cap next value,
has_word s(strlit "t")tab /\ FLOOKUP(locals s)(strlit "value")=Some(Val value) /\
w2n tab+88<=w2n heap /\ 2<=cap /\ (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) /\
packet_excludes_arrays out scratch frame keys nodes order stride cap /\
((root_known_empty s tab /\node_header s tab (n2w 0) next cap stride /\w2n next<=cap /\
w2n pos<cap /\insertion_table_layout s tab keys nodes order pos size stride cap) \/
(exists key, has_word s(strlit "key")key /\table_key_width size /\
ready_routed_table s tab keys nodes order size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))).

Lemma separated_setter_keeps_cell {F} (s t:state 64 F) out scratch frame heap ret:
mapped s ->heap_ptr_at s heap ->w2n out+96<=w2n heap ->w2n heap<=w2n heap_limit ->
separated_setter_layout s out scratch frame heap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,cells(saved_arena_packet out scratch frame)a ->memory t a=memory s a.
Proof.
intros M Hp Floor Limit (tab & keys & nodes & order & pos & size & stride & cap & next & value &
T & V & Low & Min & Apart & Arrays & [Empty|Live]) Run.
- destruct Empty as(E & Head & Ix & P & Lay).
exact(empty_setter_keeps_saved_cells s t tab heap next size stride keys nodes order pos cap value ret
out scratch frame M T V E Head Ix P Lay Run Hp Low Limit Min Floor Apart Arrays).
- destruct Live as(key & K & Width & Lay & NZ & Room & Pos).
exact(public_set_keeps_saved_cells s t tab heap keys nodes order pos size stride cap next value key ret
out scratch frame Lay NZ Room Pos Min Hp Low Limit M T V K Width Run Floor Apart Arrays).
Qed.
End Qz652.

Module Qz653.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz46b Qz5ed Qz2f5 Qz7f Qz1c1.
Open Scope N_scope.

Definition merge_update (p : prog 64) :=
match p with
| Call _ f _ | DecCall _ _ f _ _ =>
bool_decide (f = strlit "htab_set") || bool_decide (f = strlit "htab_union_into")
| _ => false
end.

Inductive merge_destination :=
| BlockStateField (offset : N)
| OuterStorageTable
| InnerStorageTable
| UnionParameter.

Definition destination_key (route : merge_destination) : mlstring + N :=
match route with
| BlockStateField offset => inr offset
| OuterStorageTable => inl (strlit "bouter")
| InnerStorageTable => inl (strlit "binner")
| UnionParameter => inl (strlit "dst")
end.







Definition argument_key (dst : exp 64) : option (mlstring + N) :=
match dst with
| Var Local name => Some (inl name)
| panLang.Load One (Op asm.Add [head; tail]) =>
match head, tail with
| Var Global name, Const off =>
if bool_decide (name = strlit "bs") then Some (inr (w2n off)) else None
| _, _ => None
end
| _ => None
end.




Definition merge_destination_sites :=
let merge := strlit "merge_tx_into_block" in
let union := strlit "htab_union_into" in
let insert := strlit "htab_set" in
map (fun offset => (merge,union,1%nat,BlockStateField offset)) [8;16;24;40;48] ++
[(merge,union,1%nat,InnerStorageTable);
(merge,insert,2%nat,OuterStorageTable);
(union,insert,2%nat,UnionParameter)].

Definition matches_destination (caller callee : funname) (dst : exp 64) (args : list (exp 64))
(site : funname * funname * nat * merge_destination) :=
let '(scope,name,arity,route) := site in
bool_decide (caller = scope /\ callee = name /\ List.length args = arity /\
argument_key dst = Some (destination_key route)).

Definition destination_at (caller : funname) (p : prog 64) : option merge_destination :=
match p with
| Call (Some (None,None)) callee (dst :: args) =>
option_map snd (find (matches_destination caller callee dst args) merge_destination_sites)
| _ => None
end.




Definition destination_checked name p :=
match destination_at name p with Some _ => true | None => false end.

Definition merge_destinations_checked
(decl : funname * (list (varname * shape) * (prog 64 * shape))) :=
negb (merge_name (fst decl)) ||
forallb (destination_checked (fst decl)) (collect_decl merge_update decl).







Local Opaque merge_name destination_at merge_destinations_checked FLOOKUP FUPDATE_LIST.
End Qz653.

Module Qz654.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz653.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition setter_header (p:prog 64) :=
match p with Dec a One _ (Dec b One _ (DecCall k One f _ (Dec _ One _ _))) =>
bool_decide(a=strlit "klen" /\ b=strlit "stride" /\ k=strlit "leaf" /\ f=strlit "htab_find_leaf")
| _=>false end.
Definition named_setter f := bool_decide(f=strlit "htab_set").
Example setter_incoming_checked :
forallb(declaration_origin setter_header named_setter)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent setter_header (fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.




Import list.
Import Qz1 Qz196 Qz50.
Example setter_decl : FLOOKUP guest_table (strlit "htab_set") =
Some ([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma setter_lookup_words vals ls rt:
lookup_code guest_table (strlit "htab_set") (vals:list(panSem.v 64))=Some(setter,(ls,rt)) ->
exists tab key value, vals=[ValWord tab;ValWord key;ValWord value] /\
FLOOKUP ls (strlit "t")=Some(ValWord tab) /\FLOOKUP ls (strlit "key")=Some(ValWord key) /\
FLOOKUP ls (strlit "value")=Some(ValWord value).
Proof.
unfold lookup_code;rewrite setter_decl;destruct(_ && _)%bool eqn:Good;[|discriminate].
intros E;injection E as <- <-.
apply Bool.andb_true_iff in Good as (_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
repeat match goal with H: snd (_,One)=shape_of ?v |- _=>destruct(shaped_one v(eq_sym H)) as (? & ->);clear H end.
do 3 eexists;repeat split;reflexivity.
Qed.
End Qz654.

Module Qz655.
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
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Definition destination_table_layout {F} (s:state 64 F) out scratch frame (heap tab:word 64) :=
let mem:=state_frame s in
exists keys nodes order pos size stride cap next,
w2n tab+88<=w2n heap /\ 2<=cap /\ (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) /\
packet_excludes_arrays out scratch frame keys nodes order stride cap /\
((root_known_empty mem tab /\node_header mem tab (n2w 0) next cap stride /\w2n next<=cap /\
w2n pos<cap /\insertion_table_layout mem tab keys nodes order pos size stride cap) \/
(table_key_width size /\
ready_routed_table mem tab keys nodes order size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))).
End Qz655.

Module Qz656.
Import Base Classical.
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
Definition growing_set_result {F}(t:state 64 F) tab heap keys nodes order size stride cap pos next:=
ready_routed_table t tab keys nodes order size stride cap pos next \/exists ns ord,
ready_routed_table t tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w /\table_array_storage t tab (2*cap).
Import Qz5c4.
End Qz656.

Module Qz657.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz72 Qz356 Qz40a Qz357.
Definition insertion_heap_helpers:=map strlit ["htab_find_leaf";"memeq";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"].
Definition insertion_heap_table:=fold_left add_arena_routine insertion_heap_helpers allocator_only.
Example setter_heap_checked:arena_check insertion_heap_table (function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem setter_keeps_frontier {F} low:@credit_effect(allocated_through low) F (function_body guestFn_htab_set).
Proof.
refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ setter_heap_checked).
exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) insertion_heap_helpers
allocator_only (allocator_heap_floor low)).
Qed.

Import alignment.
Import finite_map.
Import Qz63 Qz2f9 Qz4b Qz162 Qz71 Qz17.
Definition aligned_heap_global (gs:fmap mlstring(panSem.v 64)):=
exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\aligned 3 hp.
Lemma unrelated_heap_alignment gs k v:
safe_destination Global k=true ->aligned_heap_global gs ->aligned_heap_global(gs |+ (k,v)).
Proof.
intros Safe(hp & H & Al);exists hp;split;[|exact Al];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma allocator_aligned_heap {F}:@credit_env aligned_heap_global F allocator_only.
Proof.
intros f OK vs pc ls sh L s t value M (hp & Hp & Al) E;apply bool_decide_spec in OK;subst f.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n value (proj1 M) Arg E) as (p & G & Room & Fit & _ & _ & Gl).
exists(heap_next p n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|apply aligned_align].
Qed.
Theorem setter_keeps_heap_alignment {F}:@credit_effect aligned_heap_global F (function_body guestFn_htab_set).
Proof.
refine(credit_check_sound _ unrelated_heap_alignment _ _ _ setter_heap_checked).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) insertion_heap_helpers
allocator_only allocator_aligned_heap).
Qed.
End Qz657.

Module Qz658.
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






Lemma grown_storage_alignment {F} (s:state 64 F) tab keys nodes order size stride cap pos next:
ready_routed_table s tab keys nodes order size stride cap pos next ->table_array_storage s tab cap ->
exists heap, heap_ptr_at s heap /\aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\
w2n order+(cap+1)*8<=w2n heap.
Proof.
intros (((_ & _ & _ & _ & _ & _ & _ & [_ K] & [_ N] & _ & [_ O]) & _) & _)
(ks & ns & ord & hp & K0 & N0 & O0 & AK & AN & AO & HP & AH & L).
rewrite K in K0;rewrite N in N0;rewrite O in O0;injection K0 as <-;injection N0 as <-;injection O0 as <-.
exists hp;auto 6.
Qed.
End Qz658.

Module Qz659.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Definition normal_control (r:option(result 64)) : Prop :=
match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _) => True | _=>False end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition normal_cell p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->normal_control r ->memory t addr=memory s addr.
Definition returning_cell_calls allow := forall f (vs:list(panSem.v 64)) p ls rt,allow f=true ->
lookup_code guest_table f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->memory t addr=memory s addr.
Hypothesis Code:code start=guest_table.
Lemma normal_cell_loop g b:normal_cell b -> normal_cell (While g b).
Proof.
intros Body s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r R E Good;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;reflexivity].
destruct (negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert (Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (clock s=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B.
pose proof (Body _ _ _ (reached_child _ _ _ _ _ _ R (while_body_run _ _ _ _ G Nz C)) B) as D.
pose proof (evaluate_clock _ _ _ _ B) as L;change (clock u<=clock s-1) in L.
destruct o as [[]|];try solve [injection E as <- <-;first [exact(D I)|exact(D Good)]].
all:refine (eq_trans (IH (clock u) ltac:(lia) u eq_refl t r _ E Good) (D I));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma checked_normal_effect_body special writes allow:returning_cell_calls allow ->
(forall p,special p=true -> normal_cell p) ->
(forall a e,writes a e=true -> normal_cell (Store a e)) ->
forall p,effect_body special writes allow p=true -> normal_cell p.
Proof.
intros Env Special Stores p;induction p;cbn [effect_body];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct (special cmd) eqn:Sp;[exact (Special cmd Sp)|] end;try discriminate Q;
try solve [apply normal_cell_loop,IHp,Q|exact (Stores _ _ Q)].
all:intros st t r R E Good;pose proof (path_code _ _ Code _ _ R) as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [v|] eqn:V;[|injection E as <- <-;reflexivity];destruct (bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ (reached_child _ _ _ _ _ _ R (dec_run _ _ _ _ _ _ V S)) B Good).
- destruct v;destruct (eval st e);try destruct (is_valid_value _ _ _ _);injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[destruct (pan_primop _ _);[destruct (is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Q as [A B];destruct (evaluate(p1,st)) as [o u] eqn:L.
pose proof (IHp1 A _ _ _ (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) L) as D.
destruct o;[injection E as <- <-;exact(D Good)|];rewrite (IHp2 B _ _ _ (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ L)) E Good);exact(D I).
- apply Bool.andb_true_iff in Q as [A B];destruct (eval st e) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;reflexivity].
pose proof (reached_child _ _ _ _ _ _ R (branch_run _ p1 p2 _ _ G)) as BR.
destruct (negb _);[exact (IHp1 A _ _ _ BR E Good)|exact (IHp2 B _ _ _ BR E Good)].
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
all:destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
all:destruct (clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert (Entry:entry_call st m l pc ls sh) by (exists vs;auto).
all:rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:B.
all:destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof (Env _ _ _ _ _ Q L _ _ v (reached_child _ _ _ _ _ _ R (called_run _ _ _ _ _ _ _ Entry)) B) as D.
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in Q as [A B].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:V;[|injection E as <- <-;reflexivity].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call st m0 l pc ls sh) by (exists vs;auto).
rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:Run.
destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof (Env _ _ _ _ _ A L _ _ v (reached_child _ _ _ _ _ _ R (bound_run _ _ _ _ _ _ _ _ _ Entry)) Run) as D.
destruct (_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [o z] eqn:Body;injection E as <- <-.
exact (eq_trans (IHp B _ _ _ (reached_child _ _ _ _ _ _ R (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)) Body Good) D).
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;reflexivity];destruct (_ && _)%bool;injection E as <- <-;reflexivity.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;reflexivity.
Qed.
End NormalEffects.
End Qz659.

Module Qz65a.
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
Fixpoint checked_frame_control (special:prog 64->bool) (allow:mlstring->bool) (p:prog 64) :=
if special p then true else match p with
| Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true
| Seq a b|If _ a b=>checked_frame_control special allow a && checked_frame_control special allow b
| While _ b|Dec _ _ _ b=>checked_frame_control special allow b
| Call None f _|Call (Some(None,None)) f _|Call (Some(Some(Local,_),None)) f _=>allow f
| DecCall _ _ f _ b=>allow f && checked_frame_control special allow b
| _=>false end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F -> Prop).
Definition normal_frame p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->normal_control r ->P(state_frame s) ->P(state_frame t).
Definition returning_frame_calls allow := forall f (vs:list(panSem.v 64)) p ls rt,allow f=true ->
lookup_code guest_table f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->P(state_frame s) ->P(state_frame t).
Hypothesis Code:code start=guest_table.
Lemma normal_frame_loop g b:normal_frame b -> normal_frame (While g b).
Proof.
intros Body s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r R E Good Initial;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;exact Initial].
destruct (negb _) eqn:Z;[|injection E as <- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert (Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (clock s=?0) eqn:C;[injection E as <- <-;exact Initial|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B.
pose proof (Body _ _ _ (reached_child _ _ _ _ _ _ R (while_body_run _ _ _ _ G Nz C)) B) as D.
pose proof (evaluate_clock _ _ _ _ B) as L;change (clock u<=clock s-1) in L.
destruct o as [[]|];try solve [injection E as <- <-;first [exact(D I Initial)|exact(D Good Initial)]].
all:refine (IH (clock u) ltac:(lia) u eq_refl t r _ E Good (D I Initial));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma checked_normal_frame_control special allow:returning_frame_calls allow ->
(forall p,special p=true -> normal_frame p) ->
forall p,checked_frame_control special allow p=true -> normal_frame p.
Proof.
intros Env Special p;induction p;cbn [checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct (special cmd) eqn:Sp;[exact (Special cmd Sp)|] end;try discriminate Q;
try solve [apply normal_frame_loop,IHp,Q].
all:intros st t r R E Good Initial;pose proof (path_code _ _ Code _ _ R) as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact Initial.
- destruct (eval st e) as [v|] eqn:V;[|injection E as <- <-;exact Initial];destruct (bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact Initial].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ (reached_child _ _ _ _ _ _ R (dec_run _ _ _ _ _ _ V S)) B Good Initial).
- destruct v;try discriminate Q;destruct (eval st e);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact Initial.
- apply Bool.andb_true_iff in Q as [A B];destruct (evaluate(p1,st)) as [o u] eqn:L.
pose proof (IHp1 A _ _ _ (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) L) as D.
destruct o;[injection E as <- <-;exact(D Good Initial)|];apply (IHp2 B _ _ _ (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ L)) E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as [A B];destruct (eval st e) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;exact Initial].
pose proof (reached_child _ _ _ _ _ _ R (branch_run _ p1 p2 _ _ G)) as BR.
destruct (negb _);[exact (IHp1 A _ _ _ BR E Good Initial)|exact (IHp2 B _ _ _ BR E Good Initial)].
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;exact Initial].
all:destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact Initial].
all:destruct (clock st=?0) eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert (Entry:entry_call st m l pc ls sh) by (exists vs;auto).
all:rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:B.
all:destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof (Env _ _ _ _ _ Q L _ _ v (reached_child _ _ _ _ _ _ R (called_run _ _ _ _ _ _ _ Entry)) B) as D.
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact (D Initial).
- apply Bool.andb_true_iff in Q as [A B].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:V;[|injection E as <- <-;exact Initial].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact Initial].
destruct (clock st=?0) eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call st m0 l pc ls sh) by (exists vs;auto).
rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:Run.
destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof (Env _ _ _ _ _ A L _ _ v (reached_child _ _ _ _ _ _ R (bound_run _ _ _ _ _ _ _ _ _ Entry)) Run) as D.
destruct (_ && _)%bool eqn:Sh;[|injection E as <- <-;exact (D Initial)];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [o z] eqn:Body;injection E as <- <-.
exact (IHp B _ _ _ (reached_child _ _ _ _ _ _ R (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)) Body Good (D Initial)).
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;exact Initial];destruct (_ && _)%bool;injection E as <- <-;exact Initial.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;exact Initial.
Qed.
End NormalEffects.
End Qz65a.

Module Qz65b.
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
Local Opaque guest_table evaluate.
Section Reach.
Context {F:Type} (mark:prog 64->bool) (allow closure:mlstring->bool)
(root:prog 64) (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Table:forallb(excluded_entry mark closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=guest_table.
Hypothesis Calls:returning_frame_calls root start P allow.
Local Abbreviation check := (checked_frame_control (fun _=>false) allow).
Lemma checked_frame_at_site target s:
check root=true ->P(state_frame start) ->reached root start target s ->mark target=true ->P(state_frame s).
Proof.
intros Checked Initial Reach Observe.
pose proof(checked_normal_frame_control root start P Code (fun _=>false) allow Calls
ltac:(intros;discriminate)) as Normal.
assert(Path:excludes_site mark closure target=true \/ (check target=true /\ P(state_frame s))).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(path_code _ _ Code _ _ Visit) as C.
destruct IH as[Closed|[Check Bound]];[left;exact(exclusion_step _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn [checked_frame_control] in Check;repeat rewrite andb_true_iff in Check.
- right;split;assumption.
- right;tauto.
- right;split;[tauto|]. eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Bound].
- destruct(negb _);right;tauto.
- left;eapply excluded_body;[exact Table|exact C|eassumption|apply Subs].
destruct kind as [[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check.
- left;eapply excluded_body;[exact Table|exact C|eassumption|apply Subs;tauto].
- right;split;assumption.
- right;split;[exact Check|]. eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Bound].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;split;[tauto|]. pose proof H as Entry;destruct H as (vs & Args & Look & Clock);rewrite C in Look.
exact(Calls _ _ _ _ _ (proj1 Check) Look _ _ _ (reached_child _ _ _ _ _ _ Visit
(bound_run _ _ _ _ _ _ _ _ _ Entry)) H0 Bound). }
destruct Path as[Closed|[_ Safe]];[pose proof(excluded_reach _ _ Table target s target s (path_code _ _ Code _ _ Reach) Closed (reached_root _ _));congruence|exact Safe].
Qed.
End Reach.
End Qz65b.

Module Qz65c.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz3e Qz2f4.
Local Opaque guest_table evaluate.

Fixpoint local_path_check key (callee:funname->bool) (p:prog 64) :=
match p with
| Dec name _ _ q=>negb(bool_decide(name=key)) &&local_path_check key callee q
| Seq a b=>framed key a &&local_path_check key callee a &&local_path_check key callee b
| If _ a b=>local_path_check key callee a &&local_path_check key callee b
| While _ b=>framed key b &&local_path_check key callee b
| DecCall name _ f _ q=>negb(bool_decide(name=key)) &&callee f &&local_path_check key callee q
| Call(Some(_,Some _)) _ _=>false
| Call _ f _=>callee f
|_=>true end.

Lemma checked_local_at_site {F} mark callee key root (start:state 64 F):
forallb(excluded_entry mark callee)(functions guestAst)=true ->code start=guest_table ->
local_path_check key callee root=true ->
forall target s,reached root start target s ->mark target=true ->
FLOOKUP(locals s)key=FLOOKUP(locals start)key.
Proof.
intros Table Code Checked target s Reach Observe.
assert(Path:excludes_site mark callee target=true \/
(local_path_check key callee target=true /\FLOOKUP(locals s)key=FLOOKUP(locals start)key)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(path_code _ _ Code _ _ Visit) as C.
destruct IH as[Closed|[Check Bound]];[left;exact(exclusion_step _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn [local_path_check] in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true) by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound] end.
- right;tauto.
- destruct Check as[[Fr _] Q];right;split;[exact Q|]. rewrite(framed_sound _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- left;eapply excluded_body;[exact Table|exact C|eassumption|].
destruct kind as[[dst [handler|]]|];[discriminate Check|exact Check|exact Check].
- left;eapply excluded_body;[exact Table|exact C|eassumption|tauto].
- right;split;[tauto|exact Bound].
- right;split;[cbn [local_path_check];apply andb_true_iff;tauto|].
rewrite(framed_sound _ _ (proj1 Check) _ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true) by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound] end. }
destruct Path as[Closed|[_ Eq]];[pose proof(excluded_reach _ _ Table target s target s (path_code _ _ Code _ _ Reach) Closed (reached_root _ _));congruence|exact Eq].
Qed.
End Qz65c.

Module Qz65d.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz653.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65c Qz4c1 Qz5ed Qz1.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition union_set_call (p:prog 64) := match p with
|Call(Some(None,None)) f (Var Local k::_) =>bool_decide(f=strlit "htab_set" /\ k=strlit "dst")
|_=>false end.
Definition union_helpers:= Eval vm_compute in grow_preparation 18 [strlit "htab_item";strlit "htab_set"].
Definition union_helper f:=existsb(fun g=>bool_decide(f=g))union_helpers.
Example union_local_checked:
forallb(excluded_entry union_set_call union_helper)(functions guestAst)=true /\
local_path_check(strlit "dst")union_helper union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Example union_decl:
FLOOKUP guest_table(strlit "htab_union_into")=
Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Qz65d.

Module Qz65e.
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
Definition union_call_name (f:mlstring) := bool_decide(f=strlit "htab_item" \/ f=strlit "htab_set").
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Abbreviation setter := (function_body guestFn_htab_set).
Local Opaque evaluate guest_table.
Section Union.
Context {F:Type} (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis Write:forall entry finish v,reached union_body start setter entry ->
evaluate(setter,entry)=(Some(panSem.Return v),finish) ->P(state_frame entry)->P(state_frame finish).
Lemma union_iteration_calls:returning_frame_calls union_body start P union_call_name.
Proof.
intros f vs p ls rt Allow Lookup s t v Site Run Initial.
apply bool_decide_spec in Allow as[->| ->].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item).
exact(checked_normal_frame_control union_body start P Code (fun _=>false) (fun _=>false)
ltac:(intros ff vv pp ll rr H;discriminate H) ltac:(intros p H;discriminate H)
item_body eq_refl s t _ Site Run I Initial).
- lookup_merge_table_body Lookup (function_body guestFn_htab_set). exact(Write _ _ _ Site Run Initial).
Qed.
Theorem union_iteration_reached p s: P(state_frame start) ->
reached union_body start p s ->union_set_call p=true ->P(state_frame s).
Proof.
assert(Subs:forall f,union_call_name f=true ->union_helper f=true).
{ intros f H;apply bool_decide_spec in H as[->| ->];vm_compute;reflexivity. }
apply(checked_frame_at_site union_set_call union_call_name union_helper union_body start P
(proj1 union_local_checked) Subs Code union_iteration_calls p s eq_refl).
Qed.
Theorem union_iteration_return t v: evaluate(union_body,start)=(Some(panSem.Return v),t) ->
P(state_frame start)->P(state_frame t).
Proof.
intros Run Initial;exact(checked_normal_frame_control union_body start P Code (fun _=>false)
union_call_name union_iteration_calls ltac:(intros p H;discriminate H) union_body eq_refl
start t _ (reached_root _ _) Run I Initial).
Qed.
End Union.
End Qz65e.

Module Qz65f.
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



Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).


Section Union.
Context {F:Type} (start:state 64 F) (tab:word 64).
Hypothesis M:mapped start.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Args:forall s,reached union_body start setter s ->
exists key value, has_word s(strlit "t")tab /\ has_word s(strlit "key")key /\
has_word s(strlit "value")value /\ w2n key+32+7<=w2n tab.






End Union.
End Qz65f.

Module Qz660.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition union_args:list(exp 64):=[Var Local(strlit "dst");RField 1(Var Local(strlit "s"));RField 2(Var Local(strlit "s"))].
Definition union_write_site:prog 64:=Call(Some(None,None))(strlit "htab_set")union_args.
Definition union_args_match(xs:list(exp 64)):=match xs with
|[Var Local d;RField i (Var Local x);RField j (Var Local y)] =>
bool_decide(d=strlit "dst" /\ i=1 /\ x=strlit "s" /\ j=2 /\ y=strlit "s")
|_=>false end.
Lemma union_args_match_exact xs:union_args_match xs=true ->xs=union_args.
Proof.
destruct xs as[|a [|b [|c [|z zs]]]];try discriminate;destruct a;try discriminate;destruct v;try discriminate;
destruct b;try discriminate;destruct b;try discriminate;destruct v;try discriminate;
destruct c;try discriminate;destruct c;try discriminate;destruct v;try discriminate.
cbn [union_args_match];intro H;apply bool_decide_spec in H as[-> [-> [-> [-> ->]]]];reflexivity.
Qed.
Definition wrong_union_set(p:prog 64):=match p with
| Call(Some(None,None)) f xs=>named_setter f &&negb(union_args_match xs)
| Call _ f _|DecCall _ _ f _ _=>named_setter f
|_=>false end.
Example union_set_arguments_checked:
forallb(excluded_entry wrong_union_set union_helper)(functions guestAst)=true /\
excludes_site wrong_union_set union_helper union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma only_union_set p args: calls_here p (strlit "htab_set")args ->wrong_union_set p=false ->
p=union_write_site /\ args=union_args.
Proof.
destruct p;cbn [calls_here];try contradiction;intros [-> ->] Safe.
- destruct o as [[[[k nm]|][h|]]|];cbn [wrong_union_set named_setter] in Safe;try discriminate Safe.
change(negb(union_args_match args)=false) in Safe.
apply negb_false_iff,union_args_match_exact in Safe;subst;auto.
- discriminate Safe.
Qed.
Local Opaque evaluate guest_table.
Theorem union_setter_arguments {F} (start entry:state 64 F) tab:
code start=guest_table ->has_word start(strlit "dst")tab ->reached union_body start setter entry ->
exists caller key val, reached union_body start union_write_site caller /\
has_word entry(strlit "t")tab /\has_word entry(strlit "key")key /\has_word entry(strlit "value")val /\
eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
state_frame entry=state_frame caller.
Proof.
intros Code Dst Reach.
destruct(reached_incoming setter_header (fun _=>false) named_setter (proj1 setter_incoming_checked)
(proj2 setter_incoming_checked) union_body start entry setter Code eq_refl eq_refl Reach eq_refl)
as (site & caller & At & Edge & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(only_union_set site args Here (excluded_reach _ _ (proj1 union_set_arguments_checked)
_ _ _ _ Code (proj2 union_set_arguments_checked) At)) as [-> ->].
pose proof(checked_local_at_site union_set_call union_helper (strlit "dst") union_body start
(proj1 union_local_checked) Code (proj2 union_local_checked) _ _ At eq_refl) as Pres.
destruct Enter as (vals & Args & Lookup & Clock);rewrite(path_code _ _ Code _ _ At) in Lookup.
destruct(setter_lookup_words vals ls rt Lookup) as(d & key & val & -> & T & K & V).
assert(D:eval caller(Var Local(strlit "dst"))=Some(ValWord tab)).
{ change(FLOOKUP(locals caller)(strlit "dst")=Some(ValWord tab));rewrite Pres;exact Dst. }
cbn [union_args extra.OPT_MMAP] in Args;rewrite D in Args.
destruct(eval caller(RField 1(Var Local(strlit "s")))) eqn:Key;[|discriminate Args].
destruct(eval caller(RField 2(Var Local(strlit "s")))) eqn:Val;[|discriminate Args].
cbn in Args;injection Args as <- -> ->. exists caller,key,val;repeat split;assumption.
Qed.
End Qz660.

Module Qz661.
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
Import Qz34f Qz469 Qz46b Qz2c9 Qz19b Qz195 Qz1a3.
Fixpoint scope_route (ds:list lexical_edge)(mark:prog 64->bool)(scope:prog 64):Prop:=
match ds with []=>True|_::rest=>let m:=path_mark rest mark in
excludes_site(disallowed_parent m(immediate_mark m))(fun _=>true)scope=true /\m scope=false /\
scope_route rest mark scope end.
Theorem recover_scoped_route {F} ds mark body goal scope (initial start last:state 64 F):
unique_route ds mark body goal ->scope_route ds mark scope ->code initial=guest_table ->
reached Qz1d.entry_call initial scope start ->reached scope start goal last ->
exists entry,reached scope start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Scope C Enter R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn [unique_route] in H;destruct(descend d p) as[b|] eqn:Child;[|contradiction].
destruct H as (((D & P) & Only & _ & _) & Tail).
destruct Scope as(Allowed & Off & Rest).
destruct(IH b Tail Rest C Enter R) as(u & At & Steps).
pose proof(path_code _ _ C _ _ Enter) as Code.
destruct(reached_incoming _ _ _ D P scope start u b Code Allowed Off At (unique_mark _ _ _ _ Tail))
as(parent & x & Site & Run & [Match|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Enter Site) Match) as In.
rewrite Only in In;destruct In as[<-|[]]. exists x;split;[exact Site|exists b,u;auto].
Qed.
End Qz661.

Module Qz662.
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
Local Abbreviation item_body := (function_body guestFn_htab_item).
Definition item_binding:=match function_body guestFn_htab_union_into with
|Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition item_route:=[binding_tail;seq_first;conditional_yes].
Definition union_exact_set(p:prog 64):=match p with
|Call(Some(None,None)) f args=>named_setter f &&union_args_match args|_=>false end.
Example item_write_route:unique_route item_route union_exact_set item_binding union_write_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition item_seq:=match item_binding with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition item_if:=match item_seq with Seq b _=>b|_=>Skip end.
Definition item_guard:=match item_if with If g _ _=>g|_=>Const(n2w 0) end.
Definition item_advance:=match item_seq with Seq _ a=>a|_=>Skip end.
Lemma binding_shape:item_binding=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_seq.
Proof. reflexivity. Qed.
Lemma item_shape:item_seq=Seq item_if item_advance.
Proof. reflexivity. Qed.
Lemma guard_shape:item_if=If item_guard union_write_site Skip.
Proof. reflexivity. Qed.
Example item_decl:FLOOKUP guest_table(strlit "htab_item")=
Some([(strlit "t",One);(strlit "ordinal",One)],(item_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Import Qz661.
Theorem scoped_key_from_item {F} scope (initial start caller:state 64 F) key:
code initial=guest_table ->reached Qz1d.entry_call initial scope start ->
scope_route item_route union_exact_set scope ->reached scope start union_write_site caller ->
eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->
exists x entry finish ret, (exists ls rt,Qz7e.entry_call x (strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")] item_body ls rt /\ entry=set_locals ls(dec_clock x)) /\
reached scope start item_binding x /\
reached scope start item_body entry /\
evaluate(item_body,entry)=(Some(panSem.Return ret),finish) /\
caller=set_var(strlit "s")ret(set_locals(locals x)finish) /\
(exists flag,eval caller item_guard=Some(ValWord flag) /\ flag<>n2w 0).
Proof.
intros C0 Entered Scope At Key;pose proof(path_code _ _ C0 _ _ Entered) as Code.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ item_write_route Scope C0 Entered At) as(x & X & p & y & A & Bind & q & z & B & SeqStep & u & last & C & IfStep & Id & End).
change(Some item_seq=Some p) in A;injection A as <-.
change(Some item_if=Some q) in B;injection B as <-.
change(Some union_write_site=Some u) in C;injection C as <-;subst last.
rewrite guard_shape in IfStep;inversion IfStep;subst.
rewrite item_shape in SeqStep;inversion SeqStep;subst.
rewrite binding_shape in Bind;inversion Bind;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite (path_code _ _ Code _ _ X),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof H as Enter;
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(path_code _ _ Code _ _ X),item_decl in Look;destruct(_ && _)%bool in Look;[injection Look as Eq EqLs EqSh;subst body|discriminate Look] end.
exists x,(set_locals ls(dec_clock x)),u,val;split;[do 2 eexists;split;[exact Enter|reflexivity]|].
split;[exact X|split;[eapply reached_child;[exact X|rewrite binding_shape;eapply bound_run;exact Enter]|]].
split;[exact H9|split;[reflexivity|exists w;split;[exact H5|]]].
intro Z;subst w;discriminate H4.
Qed.
End Qz662.

Module Qz663.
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
Import Qz1 Qz5 Qz3 Qz46 Qz50 Qz63 Qz15c Qz183 Qz159 Qz15b Qz49 Qz153.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Definition item_leaf_tail:=match item_body with Seq _ q=>q|_=>Skip end.
Definition item_leaf_address:exp 64:=Op Add [table_arg 48;Panop Mul[Var Local(strlit "ordinal");Const(n2w 8)]].
Lemma item_ordinal_read {F} (s:state 64 F) tab ord index leaf:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->forall v,
eval s(panLang.Load One item_leaf_address)=Some v ->v=ValWord leaf.
Proof.
intros T I [D O] Cell v L.
pose proof(header_read_at s tab 48 ord T D O) as Read.
assert(A:eval s item_leaf_address=Some(ValWord(order_slot ord index))).
{ unfold item_leaf_address;cbn [eval extra.OPT_MMAP];rewrite Read,I.
change(Some(ValWord(ord+((index*n2w 8)+n2w 0))%w)=Some(ValWord(order_slot ord index)));
rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn [eval] in L;rewrite A in L;cbn [ValWord mem_load mem_load_f is_wf_shape] in L.
destruct(classical_dec _) in L;[rewrite Cell in L;injection L as <-;reflexivity|discriminate L].
Qed.
Theorem item_tail_key {F} (s t:state 64 F) tab keys stride ord index leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 32 keys ->leaf_table_slot s tab 8 stride ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->
evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct [ValWord(n2w 1);ValWord(keys+leaf*stride)%w;v].
Proof.
intros T I [KD KC] [SD SC] O Cell Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(vl & u & L & E & ->).
change(eval s(panLang.Load One item_leaf_address)=Some vl) in L.
pose proof(item_ordinal_read _ _ _ _ _ T I O Cell vl L) as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s) in *.
assert(Ta:has_word a(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ E) as(vs & u2 & S & E2 & ->).
change(eval a(table_arg 8)=Some vs) in S.
rewrite(header_read_at a tab 8 stride Ta SD SC) in S;injection S as <-.
set(b:=set_var(strlit "stride")(ValWord stride)a) in *.
assert(Tb:has_word b(strlit "t")tab) by(apply bind_other;[discriminate|exact Ta]).
assert(Lb:has_word b(strlit "leaf")leaf) by(apply bind_other;[discriminate|apply bind_same]).
assert(Sb:has_word b(strlit "stride")stride) by apply bind_same.
destruct(returned_decl _ _ _ _ _ _ _ E2) as(vk & u3 & K & E3 & ->).
change(eval b(Op Add [table_arg 32;Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]])=Some vk) in K.
cbn [eval extra.OPT_MMAP] in K;rewrite(header_read_at b tab 32 keys Tb KD KC),Lb,Sb in K.
change(Some(ValWord(keys+((leaf*stride)+n2w 0))%w)=Some vk) in K;rewrite(proj1 WORD_ADD_0) in K;injection K as <-.
destruct(returned_decl _ _ _ _ _ _ _ E3) as(v & u4 & V & R & ->).
rewrite evaluate_eqn in R;cbn [evaluate_body eval extra.OPT_MMAP set_var set_locals locals] in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
exists v;reflexivity.
Qed.

Definition item_guard_expr:=Cmp NotLower (Var Local(strlit "ordinal")) (table_arg 24).
Definition empty_item:panSem.v 64:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)].
Definition no_item:prog 64:=panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]).
Theorem item_return_cases {F} (s t:state 64 F) tab index count ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->leaf_table_slot s tab 24 count ->
evaluate(item_body,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/ (w2n index<w2n count /\evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t)).
Proof.
intros T I [D C] E;change(evaluate(Seq(If item_guard_expr no_item Skip)item_leaf_tail,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E.
unfold item_guard_expr in E;cbn [evaluate_body eval] in E;rewrite I,(header_read_at _ _ _ _ T D C) in E.
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n index)(w2n count)) as[In|Out];
cbn [negb] in E.
- change(evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t)) in E || idtac.
rewrite ?(evaluate_eqn Skip) in E;right;auto.
- change(evaluate(no_item,s)=(Some(panSem.Return ret),t)) in E || idtac.
rewrite ?(evaluate_eqn no_item) in E;cbn [no_item evaluate_body eval extra.OPT_MMAP] in E.
change((Some(panSem.Return empty_item),empty_locals s)=(Some(panSem.Return ret),t)) in E.
injection E as <- _;left;reflexivity.
Qed.
End Qz663.

Module Qz664.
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
Import list.
Import asm.
Import Qz196 Qz662 Qz661 Qz660 Qz1d Qz663 Qz1a3.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition binds_item(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "htab_item")|_=>false end.
Example item_scope_layout:
scope_route item_route union_exact_set union_body /\
forallb(excluded_entry binds_item union_helper)(functions guestAst)=true /\
local_path_check(strlit "src")union_helper union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma item_call_words {F} (x:state 64 F) ls rt src:
code x=guest_table ->has_word x(strlit "src")src ->Qz7e.entry_call x(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt ->
exists i,FLOOKUP ls(strlit "t")=Some(ValWord src) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C Src (vals & Args & Look & Clock);cbn [extra.OPT_MMAP eval] in Args;rewrite Src in Args.
destruct(FLOOKUP(locals x)(strlit "i")) as[v|] eqn:Idx in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Good in Look;[|discriminate Look].
injection Look as <- <-;apply andb_true_iff in Good as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of v |- _=>destruct(shaped_one v(eq_sym H)) as(i & ->) end.
eexists;split;reflexivity.
Qed.
End Qz664.

Module Qz665.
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
Import list.
Import asm.
Import Qz196 Qz662 Qz661 Qz660 Qz1d Qz663 Qz1a3.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz664 Qz46 Qz63 Qz15c Qz183.
Local Opaque evaluate guest_table.
Definition classified_rows {F} (s:state 64 F) tab (accept:word 64 -> Prop) :=
exists count,leaf_table_slot s tab 24 count /\ forall index,w2n index<w2n count ->
exists keys stride ord leaf,leaf_table_slot s tab 32 keys /\leaf_table_slot s tab 8 stride /\
leaf_table_slot s tab 48 ord /\memory s(order_slot ord index)=Word leaf /\accept (keys+leaf*stride)%w.
Theorem classified_item_return {F}(s t:state 64 F) tab index accept ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
classified_rows s tab accept ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/ exists key value,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;value] /\
accept key.
Proof.
intros T I (count & C & Rows) Run;destruct(item_return_cases _ _ _ _ _ _ T I C Run) as [E|(In & Body)];
[now left|right]. destruct(Rows index In)as(keys & stride & ord & leaf & K & S & O & Read & Fits).
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T I K S O Read Body) as(v & E).
do 2 eexists;split;[exact E|exact Fits].
Qed.

Theorem classified_union_operands {F}(initial start entry:state 64 F) src dst accept:
code initial=guest_table ->reached Qz1d.entry_call initial union_body start ->
has_word start(strlit "src")src ->has_word start(strlit "dst")dst ->reached union_body start setter entry ->
classified_rows entry src accept ->
exists key value,has_word entry(strlit "t")dst /\has_word entry(strlit "key")key /\
has_word entry(strlit "value")value /\ accept key.
Proof.
intros C Scope Src Dst At Placed;pose proof(path_code _ _ C _ _ Scope) as Code.
destruct(union_setter_arguments start entry dst Code Dst At) as(caller & key & value & Site & T & K & V & Project & Frame).
destruct(scoped_key_from_item _ initial start caller key C Scope (proj1 item_scope_layout) Site Project)
as(x & en & finish & ret & (ls & rt & Enter & ->) & X & En & Run & -> & flag & Flag & Nonzero).
pose proof(checked_local_at_site binds_item union_helper (strlit "src") union_body start
(proj1(proj2 item_scope_layout)) Code (proj2(proj2 item_scope_layout)) item_binding x X eq_refl) as Eq.
assert(Sx:has_word x(strlit "src")src) by(unfold has_word;rewrite Eq;exact Src).
destruct(item_call_words x ls rt src (path_code _ _ Code _ _ X) Sx Enter) as(i & Tab & Ord).
pose proof(read_only_observation (fun s:state 64 F=>s)(fun _=>false)
ltac:(intros f H;discriminate H) item_body eq_refl _ _ _ (path_code _ _ Code _ _ En) Run) as Fr.
assert(P:classified_rows(set_locals ls(dec_clock x))src accept).
{ change(classified_rows(state_frame(set_locals ls(dec_clock x)))src accept).
change(classified_rows(state_frame entry)src accept) in Placed.
rewrite Frame in Placed;change(classified_rows(state_frame finish)src accept) in Placed.
rewrite <-Fr;exact Placed. }
destruct(classified_item_return (set_locals ls(dec_clock x)) finish src i accept ret Tab Ord P Run) as[->|(other & v & -> & Fits)].
- change(eval (set_var(strlit "s")empty_item(set_locals(locals x)finish))
(Cmp NotEqual (RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)))=Some(ValWord flag)) in Flag;cbn [eval set_var set_locals locals empty_item] in Flag;rewrite FLOOKUP_UPDATE in Flag.
injection Flag as <-;exfalso;apply Nonzero;reflexivity.
- cbn [eval set_var set_locals locals] in Project;rewrite FLOOKUP_UPDATE in Project;injection Project as <-.
exists other,value;repeat split;assumption.
Qed.
End Qz665.

Module Qz666.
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
Section Union.
Context {F:Type} (initial start:state 64 F) (src dst:word 64).
Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz1d.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.








End Union.
End Qz666.

Module Qz667.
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
Import Qz328 Qz57e Qz185 Qz162 Qz53e Qz17 Qz46.
Import Qz17f Qz15c Qz183.
Import Qz180.
Import Qz181 Qz577 Qz51c Qz538 Qz543.
Import Qz57d.
Import Qz581 Qz582.
Theorem grow_call_order_cells {F} (s t:state 64 F) tab heap old cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
gas_cell s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
exists nodes,gas_cell t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall i,w2n i<=cap ->memory t(order_slot nodes i)=memory s(order_slot old i).
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Old Al Lo Hi Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grown_table_preserves_order_slots entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
Lemma grow_call_preserves_root {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) ->gas_cell t tab 56=gas_cell s tab 56.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(growth_root_header entry u tab heap cap stride 56 _ eq_refl C eq_refl Hp Low Lim D Cap Ds S Fit Large R).
Qed.
End Qz667.

Module Qz668.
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
Import Qz644 Qz579 Qz51c.
Import Qz667 Qz538 Qz580.
Theorem growing_allocator_contents {F} (s t:state 64 F) tab heap old order idx cap stride ret:
code s=guest_table ->array_ranges tab old order cap ->gas_cell s tab 40=Word old ->gas_cell s tab 48=Word order ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,gas_cell t tab 40=Word nodes /\gas_cell t tab 48=Word ord /\
aligned 3 nodes /\aligned 3 ord /\w2n heap<=w2n nodes /\array_ranges tab nodes ord (2*cap) /\
gas_cell t tab 56=gas_cell s tab 56 /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word nodes i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane)))) /\forall j,w2n j<=cap ->memory t(order_slot ord j)=memory s(order_slot order j).
Proof.
intros Code R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run.
pose proof R as (Lo & NR & OR);assert(Low:w2n tab+88<=w2n heap) by lia.
assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).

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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & R2 & _ & _ & _ & NP & OP) & _) & _).
destruct(grow_call_node_cells two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia) Fit Large Guard) as (copied & Ptr & AN & Above & Copy).
destruct(grow_call_order_cells two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia) ltac:(lia) Fit Large Guard) as (slots & OPtr & AOrd & _ & OrdCopy).
rewrite NP in Ptr;injection Ptr as <-;rewrite OP in OPtr;injection OPtr as <-.
pose proof R2 as (Lo2 & NR2 & OR2).
pose proof(finish_node_footprint u finish tab idx ret Tu Slot End) as Keep.
assert(Header:forall f,f<64 ->gas_cell finish tab f=gas_cell u tab f).
{ intros f SmallF;unfold gas_cell;apply Keep;intro Eq;apply offset_equal in Eq;[lia|change(f<18446744073709551616);lia|reflexivity]. }
exists nodes,ord;split;[change(gas_cell finish tab 40=Word nodes);rewrite Header by lia;exact NP|].
split;[change(gas_cell finish tab 48=Word ord);rewrite Header by lia;exact OP|].
split;[exact AN|split;[exact AOrd|split;[exact Above|split;[exact R2|]]]].
split;[change(gas_cell finish tab 56=gas_cell two tab 56);rewrite Header by lia;exact(grow_call_preserves_root two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)|split].
- intros i lane I L;change(memory finish(node_field_word nodes i(n2w(8*lane)))=memory two(node_field_word old i(n2w(8*lane)))).
rewrite Keep;[exact(Copy i lane I L)|intro Eq;apply(f_equal w2n) in Eq;rewrite array_field_address,!frame_slot_offset in Eq by(pose proof(w2n_lt ord);lia);lia].
- intros j J;change(memory finish(order_slot ord j)=memory two(order_slot order j)).
rewrite Keep;[exact(OrdCopy j J)|intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned ord j (2*cap) OR2 ltac:(lia)),frame_slot_offset in Eq by(pose proof(w2n_lt nodes);lia);lia].
Qed.
End Qz668.

Module Qz669.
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
Import Qz583 Qz15a Qz15c Qz56f Qz570.
Theorem relocate_staged_leaf {F} (s t:state 64 F) tab old prior nodes order root bytes pos nl cap live tag p n d:
mapped t ->sourceBase<=w2n nodes ->aligned 3 nodes ->array_ranges tab nodes order (2*cap) ->
memaddrs t=memaddrs s ->gas_cell t tab 56=gas_cell s tab 56 ->
(forall i k,w2n i<=cap ->k<4 ->memory t(node_field_word nodes i(n2w(8*k)))=memory s(node_field_word old i(n2w(8*k)))) ->
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot prior j)) ->
w2n nl<=cap ->w2n(pos+n2w 1)%w<=cap ->
staged_leaf_index s tab old prior root bytes pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
staged_leaf_index t tab nodes order root bytes pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n.
Proof.
intros M Base Al (Lo & NR & OR) Dom H Copy OC BL Count ((D & Root) & Tree & (Tag & DT) & Back & Entries) Par.
change(w2n heap_limit) with 2952790016 in OR;pose proof Tree as (_ & _ & B & _).
assert(Domain:forall i k,w2n i<=cap ->k<4 ->memaddrs t(node_field_word nodes i(n2w(8*k)))).
{ intros i k Ix K;rewrite(proj2 M);apply heap_word_access;rewrite array_field_address.
- rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);change(w2n nodes+8*(4*w2n i+k)<2952790016);lia.
- apply aligned_iff;rewrite frame_slot_offset by(pose proof(w2n_lt order);lia).
apply aligned_iff in Al;change(w2n nodes mod 8=0) in Al;change((w2n nodes+8*(4*w2n i+k)) mod 8=0);lia. }
assert(Tr:rollback_tree t nodes root(bytes*n2w 8)%w cap live tag).
{ apply(rollback_tree_lane_transfer s t old nodes root _ cap live tag Tree).
intros i off L In;assert(Ix:w2n i<=cap) by exact(B i L).
assert(Lane:exists k,off=8*k /\ k<4).
{ destruct In as [<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as (k & -> & K);split;[exact(Copy i k Ix K)|intros _;exact(Domain i k Ix K)]. }
split.
- split;[split;[rewrite Dom;exact D|rewrite H;exact Root]|split].
+ destruct Tr as (O & Top & Bound & Parents);split;[exact O|split;[exact Top|split]].
* intros i L;specialize(Bound i L);lia.
* intros i L Leaf;destruct(Parents i L Leaf) as (Ord & Parent);split;[lia|].
intros Diff;destruct(Parent Diff) as (V & Internal & Grand);split;[exact V|split;[exact Internal|lia]].
+ split;[split;[unfold node_link;change 24 with (8*3);rewrite Copy by lia;exact Tag|exact(Domain nl 3 BL ltac:(lia))]|].
split;[unfold node_link;change 16 with (8*2);rewrite Copy by lia;exact Back|].
intros j J;destruct(Entries j J) as (i & Val & L);exists i;split;[rewrite OC by lia;exact Val|exact L].
- destruct Par as [R|(V & Cut & Edge)];[left;exact R|right;split;[exact V|split;[exact Cut|]]].
pose proof(Copy p 1 (B p V) ltac:(lia)) as Left;pose proof(Copy p 2 (B p V) ltac:(lia)) as Right.
change(8*1) with 8 in Left;change(8*2) with 16 in Right;unfold recorded_edge,node_link in *;rewrite Left,Right;exact Edge.
Qed.
End Qz669.

Module Qz66a.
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
Theorem growing_staged_allocator {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,insertion_table_layout t tab heap nodes ord count size stride (2*cap) /\
staged_leaf_index t tab nodes ord root(n2w size)pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n.
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End [Greater Bound] BL Fit Large Run.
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
split;[exact(proj1(unused_allocation_header s t tab heap idx cap stride ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run))|exists nodes,ord;auto].
Qed.
End Qz66a.

Module Qz66b.
Import Base Classical.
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
Import Qz53e Qz15a.
Import Qz563 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.




Import Qz561 Qz589 Qz58e Qz598 Qz560.
Import Qz564 Qz535.
Import Qz59c.
Import Qz5a9 Qz583.
Lemma move_staged_key_facts {F G}(s:state 64 F)(t:state 64 G) old nodes bits live tag stored copied n witness d nl key side:
ordered_nodes s old bits live tag ->ordered_nodes t nodes bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t old nodes bits live tag ->
(forall i q,(live i \/i=nl) ->w2n q<w2n bits ->key_bit t(copied i)q=key_bit s(stored i)q) ->
key_bit t key d=key_bit s key d ->
staged_key_facts s old bits live tag stored n witness d nl key side ->
staged_key_facts t nodes bits live tag copied n witness d nl key side.
Proof.
intros Old New Sub Small Links Stable External (Facts & Query & Copied & Prior).
pose proof(move_split_key_facts s t old nodes bits live tag stored copied n witness d side Old New Sub Small Links
(fun i q L _ B=>Stable i q (or_introl L) B) Facts) as Part.
destruct Facts as(Path & _).
assert(Witness:live witness) by(exact(proj1(transport_descendant s s old old bits live tag Old n witness ltac:(intros i b _ _;reflexivity) Path Sub))).
split;[exact Part|split;[exact(eq_trans External Query)|split]].
- rewrite(Stable nl d (or_intror eq_refl) Small);exact Copied.
- intros q Before;rewrite(Stable nl q (or_intror eq_refl) ltac:(lia)),(Stable witness q (or_introl Witness) ltac:(lia));exact(Prior q Before).
Qed.
End Qz66b.

Module Qz66c.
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
Import Qz644 Qz579 Qz51c.
Import Qz667 Qz538 Qz580.
Import Qz553 Qz598 Qz642 Qz646 Qz54d Qz560 Qz640.
Lemma heap_key_byte_not_header (tab heap nodes:word 64) cap stride size (i q:word 64):
w2n tab+88<=w2n heap ->w2n heap+(2*cap+1)*stride<=w2n nodes ->size<=stride ->w2n i<=cap ->w2n q<size*8 ->
byte_align(slot_address heap i stride+n2w(w2n q/8))%w<>(tab+n2w 64)%w.
Proof.
intros Low End Width Bound Q Eq;set(j:=w2n q/8) in *;assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Bound).
pose proof(w2n_lt nodes) as Limit.
assert(Slot:w2n(slot_address heap i stride)=w2n heap+w2n i*stride) by(unfold slot_address;apply byte_offset_value;nia).
apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n(slot_address heap i stride+n2w j)%w) with (w2n(byte_offset(slot_address heap i stride)j)) in Eq.
rewrite byte_offset_value in Eq by nia;rewrite Slot,(frame_slot_offset tab 64) in Eq by lia;change((w2n heap+w2n i*stride+j)/8*8=w2n tab+64) in Eq;lia.
Qed.
Lemma grown_call_key_bit {F}(s t:state 64 F) tab heap keys cap stride lanes size :
stride=8*lanes ->size<=stride ->mapped s ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->
w2n heap<=w2n heap_limit ->aligned 3 keys ->aligned 3 heap ->gas_cell s tab 32=Word keys ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->key_bit t(slot_address heap i stride)q=key_bit s(slot_address keys i stride)q.
Proof.
intros Str Width M T (Hp & Dc & Cap & Ds & St) Base Low SrcEnd Lim Ak Ah Keys Fit Large E;pose proof(proj1 M) as Code.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
exact(grown_table_preserves_key_bits en mid tab heap keys cap stride lanes size ret Str Width M eq_refl Hp Base Low SrcEnd Lim Ak Ah Dc Cap Ds St Keys Fit Large Body).
Qed.
Theorem growing_node_key_bit {F}(s t:state 64 F) tab heap keys idx cap stride lanes size ret :
stride=8*lanes ->size<=stride ->mapped s ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->
heap_ptr_at s heap ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->
w2n heap<=w2n heap_limit ->aligned 3 keys ->aligned 3 heap ->gas_cell s tab 32=Word keys ->
cap<w2n idx ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->key_bit t(slot_address heap i stride)q=key_bit s(slot_address keys i stride)q.
Proof.
intros Str Width M T Head Hp Base Header SrcEnd Lim Ak Ah Keys Grow Fit Large Run;pose proof(proj1 M) as Code.
assert(Low:w2n tab+88<=w2n heap) by lia;assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).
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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & _ & _ & KeyEnd & _) & _) & _).
pose proof(grown_call_key_bit two u tab heap keys cap stride lanes size Str Width M T2 H Base Header SrcEnd Lim Ak Ah Keys Fit Large Guard) as Copied.
intros i q I Q;transitivity(key_bit u(slot_address heap i stride)q);[|exact(Copied i q I Q)].
change(key_bit finish(slot_address heap i stride)q=key_bit u(slot_address heap i stride)q).
unfold key_bit;f_equal;apply(frame_byte_from_cell _ _ _ _ _ End);apply(finish_node_footprint u finish tab idx ret Tu Slot End).
apply(heap_key_byte_not_header tab heap nodes cap stride size i q Low KeyEnd Width I Q).
Qed.
End Qz66c.

Module Qz66d.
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
Import Qz66a Qz66b Qz66c Qz5a9 Qz59c Qz598 Qz560 Qz54d Qz553.
Import Qz39b Qz646 Qz645 Qz649.
Definition query_words(key:word 64)(size:N):footprint:=fun a=>exists j,j<size /\a=byte_align(byte_offset key j).
Definition allocated_query (tab heap key:word 64)(size:N):=
forall a,query_words key size a ->w2n a+8<=w2n heap /\outside_array a tab 88.
Lemma query_cell_address key size j:
w2n key+size<=dimword 64 ->j<size ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8.
Proof. intros;unfold byte_align;rewrite w2n_align,byte_offset_value by lia;reflexivity. Qed.
Lemma query_below_header (tab heap key:word 64) size:
w2n key+size+7<=w2n tab ->w2n tab<=w2n heap ->allocated_query tab heap key size.
Proof.
intros B H a (j & J & ->);rewrite (query_cell_address key size j) by(pose proof(w2n_lt tab);lia).
unfold outside_array;rewrite (query_cell_address key size j) by(pose proof(w2n_lt tab);lia).
split;[lia|left;lia].
Qed.


Lemma allocating_node_preserves_query {F}(s t:state 64 F) tab heap cap stride next ret key size d:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
allocated_query tab heap key size ->w2n d/8<size ->key_bit t key d=key_bit s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run Foot J.
unfold key_bit;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(node_allocation_outside s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run).
all:destruct(Foot (byte_align(byte_offset key(w2n d/8)))(ex_intro _ (w2n d/8)(conj J eq_refl))) as(Below & Apart).
- exact Below.
- intros off O Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by
(unfold growth_header_offset in O;pose proof(w2n_lt heap);intuition subst;lia).
unfold growth_header_offset in O;unfold outside_array in Apart;change
(w2n(byte_align(byte_offset key(w2n d/8)))=w2n tab+off) in Eq;intuition subst;lia.
Qed.
End Qz66d.

Module Qz66e.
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
Import Qz66a Qz66b Qz66c Qz5a9 Qz59c Qz598 Qz560 Qz54d Qz553.
Import Qz39b Qz646 Qz645 Qz649.
Import Qz538 Qz66d Qz63f Qz562 Qz561.
Definition disjoint_table_query (tab keys nodes ord:word 64) cap stride key size :=
(w2n key+size<=w2n keys \/ w2n keys+(cap+1)*stride<=w2n key) /\
forall a,query_words key size a ->
outside_array a tab 88 /\outside_array a keys((cap+1)*stride) /\
outside_array a nodes((cap+1)*32) /\outside_array a ord((cap+1)*8).
Lemma query_before_arrays {F}(s:state 64 F) tab keys nodes ord pos size stride cap key:
insertion_table_layout s tab keys nodes ord pos size stride cap ->
allocated_query tab keys key size ->w2n key+size<=w2n keys ->
disjoint_table_query tab keys nodes ord cap stride key size.
Proof.
intros ((Low & NR & OR) & K & KR & _) Foot End;split;[left;exact End|].
intros a Read;destruct(Foot a Read) as(B & H);split;[exact H|].
split;[left;lia|split;left;lia].
Qed.
Lemma region_byte_addresses tab keys nodes ord cap stride key size:
array_ranges tab nodes ord cap ->disjoint_table_query tab keys nodes ord cap stride key size ->
forall j,j<size ->let a:=byte_align(byte_offset key j) in
outside_array a keys((cap+1)*stride) /\away_from_links tab nodes cap a /\
forall i,w2n i<=cap ->a<>order_slot ord i.
Proof.
intros R (_ & All) j J a;destruct(All a(ex_intro _ j(conj J eq_refl))) as(H & K & N & O).
pose proof R as(Low & NR & OR);split;[exact K|split;[split|]].
- intros off B E;apply(f_equal w2n) in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt nodes);lia);destruct H;lia.
- intros i off I B E;apply(f_equal w2n) in E;assert(S:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
rewrite(bounded_node_field nodes i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia) I ltac:(lia)),S in E;destruct N;lia.
- intros i I E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ OR I) in E;destruct O;lia.
Qed.
Theorem leaf_preserves_disjoint_query {F}(s t:state 64 F) tab next size stride keys nodes ord pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes ord pos size stride cap ->
disjoint_table_query tab keys nodes ord cap stride key size ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->key_bit t key d=key_bit s key d.
Proof.
intros M T V Head Bound Pos Layout Apart Run d Width.
set(j:=w2n d/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(region_byte_addresses tab keys nodes ord cap stride key size (proj1 Layout) Apart j J)
as(K & (H & N) & O).
pose proof Layout as(_ & _ & _ & _ & W & _).
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(unused_leaf_write_exclusions s t tab next size stride keys nodes ord pos cap value ret M T V Head Bound Pos Layout Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n(byte_align(byte_offset key j))).
destruct K as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Bound);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- intros(off & In & Eq);apply(N next off Bound ltac:(cbn [List.In] in In;lia));exact Eq.
- apply O;lia.
- apply H;lia.
- apply H;lia.
Qed.
End Qz66e.

Module Qz66f.
Import Base Classical.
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
Import Qz54c Qz66b Qz519 Qz5ab Qz5ac.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz186 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6.
Import Qz66e.
Theorem initialize_region_split {F}(s t:state 64 F) tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
leaf_array_layout s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->
w2n d<w2n bits ->staged_key_facts s nodes bits live tag stored n witness d nl key side ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "n")ni ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\initialized_split t tab keys nodes order root size stride pos ni nl n p d cap live tag /\
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(initialized_split_after_alloc s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run) as(Ret & Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Result as(_ & (_ & (Tree2 & _) & _) & _).
destruct(initialize_internal_frame s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run) as(_ & _ & _ & Other & _).
destruct(initialize_internal_effect s t tab nodes ni d ret T Id Bit Ns Run) as(_ & _ & Writes).
assert(Bytes:forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a).
{ intros a (_ & Nodes);apply(frame_byte_from_cell _ _ _ _ _ Run);rewrite Writes,initialized_word_elsewhere;[reflexivity|].
intros(off & In & Eq);apply(Nodes ni off BI ltac:(cbn [List.In] in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(move_staged_key_facts s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold node_word;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite <-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap) by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia.
- unfold key_bit;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Range Sep (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.

Theorem publish_region_split {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
initialized_split s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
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
exact(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above (w2n d/8) B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(relink_preserves_key_routing s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T (header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) I L N P K D Run)].
Qed.
Theorem region_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab(n2w 0)nl cap stride ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);destruct (proj1 Above);nia. }
pose proof(unused_leaf_bits s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above j J)))64);lia)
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
split;[rewrite(leaf_preserves_disjoint_query s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qz66f.

Module Qz670.
Import Base Classical.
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
Theorem region_internal_routed_spare {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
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
apply(publish_region_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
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

Theorem region_pair_routed_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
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
pose proof(region_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(region_internal_routed_spare pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia) ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia) LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.

Theorem region_search_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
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
{ apply(region_pair_routed_spare u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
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

Theorem region_comparison_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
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
destruct(region_search_spare pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as (p & Layout & Post).
set(ni:=(next+n2w 1)%w) in *;set(count:=(pos+n2w 1)%w) in *.
split;[change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists (splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split.
+ change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite Frame;exact Post.
+ pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.

Theorem region_public_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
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
apply(region_comparison_spare st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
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
End Qz670.

Module Qz671.
Import Base Classical.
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
Import Qz186 Qz518.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz556.
Import Qz646 Qz547 Qz5c7 Qz5c8.
Import Qz51c Qz5bc Qz5bb Qz548 Qz544 Qz5ab Qz519 Qz5ca Qz563.
Theorem growing_internal_fresh {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists ns ord,fresh_layout t tab heap ns ord pos size stride (2*cap)(idx+n2w 1)%w.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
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
destruct(grown_node_table_layout entry z tab heap idx size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n idx));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
pose proof Lz as (Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(Id & Dom & Hdr).
split;[exact Id|exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride (2*cap)(idx+n2w 1)%w)].
apply(transport_fresh_layout pre fin);[|exact(conj Lz Header)].
intros off w SmallOff _ [D W];split;[rewrite Dom;exact D|exact(eq_trans(Hdr off SmallOff)W)].
Qed.
Theorem internal_resize_layout {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w.
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_fresh entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & ns & ord & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=2*cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|lia].
- exists nl;split;[apply bind_other;[discriminate|exact L]|lia].
- exists n;split;[apply bind_other;[discriminate|exact N]|lia].
- exists p;split;[apply bind_other;[discriminate|exact P]|lia]. }
exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w).
apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab ns ord (2*cap) w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End Qz671.

Module Qz672.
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
Import Qz644 Qz579 Qz51c.
Import Qz667 Qz538 Qz580.
Import Qz5d0 Qz643 Qz646 Qz526 Qz93 Qz17e.
Lemma grow_call_frontier {F}(s t:state 64 F) tab heap cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
gas_cell t tab 32=Word heap /\exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\w2n ord+(2*cap+1)*8<=w2n stop /\aligned 3 stop.
Proof.
intros Code T (Hp & Dc & Cap & Ds & St) Low Lim Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(grow_relocation_frontier en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds St Fit Large Body)
as(((ns & oo & R & Below & Room & K & N & O) & _) & ord & stop & Order & Stop & Bound & Limit & Align).
split;[exact K|exists ord,stop;exact(conj Order(conj Stop(conj Bound Align)))].
Qed.
Theorem growing_node_storage {F} (s t:state 64 F) tab heap old order idx cap stride ret:
code s=guest_table ->array_ranges tab old order cap ->gas_cell s tab 40=Word old ->gas_cell s tab 48=Word order ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 heap ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros Code R Old OldOrd T Head Hp Lim Ah Al AO Size Grow Fit Large Run.
pose proof R as (Lo & NR & OR);assert(Low:w2n tab+88<=w2n heap) by lia.
assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).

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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & R2 & _ & _ & _ & NP & OP) & _) & _).
destruct(grow_call_frontier two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as(Key & oo & stop & Order & Stop & Bound & As).
destruct(grow_call_node_cells two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia) Fit Large Guard) as(nn & Ptr & AN & Above & Copy).
destruct(grow_call_order_cells two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia) ltac:(lia) Fit Large Guard) as(oo' & PtrO & AO' & _).
rewrite NP in Ptr;injection Ptr as <-;rewrite OP in Order,PtrO;injection Order as <-;injection PtrO as <-.
assert(Gl:globals finish=globals u) by(exact(globals_check_sound _ copy_globals_env node_finish eq_refl u finish _ (eq_trans(evaluate_code_invariant _ _ _ _ Guard) Code) End)).
pose proof(finish_node_footprint u finish tab idx ret Tu Slot End) as Keep.
assert(Hdr:forall f,f<64 ->gas_cell finish tab f=gas_cell u tab f).
{ intros f B;unfold gas_cell;apply Keep;intro E;apply offset_equal in E;[lia|change(f<18446744073709551616);lia|reflexivity]. }
change(table_array_storage finish tab (2*cap));exists heap,nodes,ord,stop.
rewrite !Hdr by lia;split;[exact Key|split;[exact NP|split;[exact OP|]]].
split;[exact Ah|split;[exact AN|split;[exact AO'|split;[unfold heap_ptr_at;rewrite Gl;exact Stop|]]]].
exact(conj As Bound).
Qed.
End Qz672.

Module Qz673.
Import Base Classical.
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
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz556.
Import Qz646 Qz547 Qz5c7 Qz5c8.
Import Qz51c Qz5bc Qz5bb Qz548 Qz544 Qz5ab Qz519 Qz5ca Qz563.
Import Qz5d0 Qz672 Qz17e Qz93.
Import alignment.
Import Qz671.
Definition array_storage_bounds {F}(s:state 64 F) (keys nodes order:word 64) cap:=aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n order+(cap+1)*8<=w2n hp.
Lemma storage_bounds {F}(s:state 64 F) tab keys nodes order pos size stride cap:
insertion_table_layout s tab keys nodes order pos size stride cap ->table_array_storage s tab cap ->array_storage_bounds s keys nodes order cap.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & (_ & K) & (_ & N) & _ & (_ & O))
(k & n & o & hp & K0 & N0 & O0 & Ak & An & Ao & Hp & Ah & End).
rewrite K in K0;injection K0 as <-;rewrite N in N0;injection N0 as <-;rewrite O in O0;injection O0 as <-.
exact(conj Ak(conj An(conj Ao(ex_intro _ hp(conj Hp(conj Ah End)))))).
Qed.
Lemma bounds_storage {F}(s:state 64 F) tab keys nodes order pos size stride cap:
insertion_table_layout s tab keys nodes order pos size stride cap ->array_storage_bounds s keys nodes order cap ->table_array_storage s tab cap.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & (_ & K) & (_ & N) & _ & (_ & O))
(Ak & An & Ao & hp & Hp & Ah & End).
exists keys,nodes,order,hp;auto 9.
Qed.
Lemma storage_same_fields {F}(s t:state 64 F) tab cap:
globals t=globals s ->(forall off,off=32 \/off=40 \/off=48 ->gas_cell t tab off=gas_cell s tab off) ->
table_array_storage s tab cap ->table_array_storage t tab cap.
Proof.
intros G H (k & n & o & hp & K & N & O & Ak & An & Ao & Hp & Ah & End).
exists k,n,o,hp;rewrite !H by auto;unfold heap_ptr_at in *;rewrite G;auto 10.
Qed.
Theorem growing_internal_storage {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Ah An Ao Bound Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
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
destruct(grown_node_table_layout entry z tab heap idx size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n idx));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
pose proof Lz as (Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(Id & Dom & Hdr).
pose proof(growing_node_storage entry z tab heap nodes order idx cap stride _ (proj1 M) Ranges (proj2 N)(proj2 O) eq_refl Head Hp Lim Ah An Ao Bound (proj1 Grow) Fit Large Node) as At.
change(table_array_storage fin tab (2*cap));refine(storage_same_fields pre fin tab (2*cap) _ _ At).
- exact(globals_check_sound _ copy_globals_env internal_after_alloc eq_refl pre fin _ Cp Tail).
- intros off Cases;apply Hdr;lia.
Qed.
Theorem internal_resize_storage {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->table_array_storage t tab (2*cap).
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Ah An Ao Bound Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(growing_internal_storage entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Ah An Ao Bound Call) as Arrays.
destruct(growing_internal_fresh entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & ns & ord & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=2*cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|lia].
- exists nl;split;[apply bind_other;[discriminate|exact L]|lia].
- exists n;split;[apply bind_other;[discriminate|exact N]|lia].
- exists p;split;[apply bind_other;[discriminate|exact P]|lia]. }
assert(Final:fresh_layout fin tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w).
{ apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab ns ord (2*cap) w off ret Small Keep Range Tp Read Slot Binds Tail). }
destruct(storage_bounds pre tab heap ns ord pos size stride (2*cap) (proj1 New) Arrays) as(Ak & Am & Ao' & stop & Hstop & As' & Space).
change(table_array_storage fin tab (2*cap));apply(bounds_storage fin tab heap ns ord pos size stride _ (proj1 Final));split;[exact Ak|split;[exact Am|split;[exact Ao'|]]].
exists stop;split;[unfold heap_ptr_at;rewrite(globals_check_sound _ copy_globals_env insertion_relink eq_refl pre fin _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) Code) Tail);exact Hstop|auto].
Qed.
End Qz673.

Module Qz674.
Import Base Classical.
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
Import Qz5d0 Qz673.
Theorem internal_growth_pair_storage {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Ah An Ao Bound Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_storage pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Ah An Ao Bound Tail).
Qed.
End Qz674.

Module Qz675.
Import Base Classical.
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
Theorem internal_growth_pair_layout {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,fresh_layout t tab heap ns ord (pos+n2w 1)%w size stride (2*cap)((next+n2w 1)+n2w 1)%w.
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_layout pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail).
Qed.
End Qz675.

Module Qz676.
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
Theorem growing_internal_ready {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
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
destruct(initialized_split_after_alloc pre fin tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as (Ret & Done).
split;[exact Ret|exists nodes,ord;exact Done].
Qed.
End Qz676.

Module Qz677.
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
Import Qz66a Qz66b Qz66c Qz646 Qz5a9 Qz59c Qz598 Qz560 Qz54d Qz553.
Import Qz66d.
Theorem allocated_staged_key_facts {F}(s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->
sourceBase<=w2n keys ->allocated_query tab heap key size ->live n ->w2n d<w2n bits ->
staged_key_facts s old bits live tag (fun i=>slot_address keys i stride) n witness d nl key side ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists ns ord,insertion_table_layout t tab heap ns ord count size stride (2*cap) /\
staged_leaf_index t tab ns ord root(n2w size)pos nl (2*cap) live tag /\
insertion_parent live tag(recorded_edge t ns)root d p n /\
staged_key_facts t ns bits live tag (fun i=>slot_address heap i stride) n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(growing_staged_allocator s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run) as(_ & ns & ord & Lay2 & Stage2 & Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R & KeyLow & KeyEnd & _ & Width & _ & _ & Ks & Ns & _ & Os).
pose proof R as(HLow & NR & OR);pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Stage2 as(_ & (Tree2 & _) & _).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 Ns)(proj2 Os) T Head Hp Lim An Ao End (proj1 Grow) Fit Large Run) as(moved & ord2 & Ptr & _ & _ & _ & _ & _ & _ & Copy & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & Ptr2) & _);rewrite Ptr2 in Ptr;injection Ptr as <-.
assert(Keys:=growing_node_key_bit s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia) Lim Ak Ah (proj2 Ks) (proj1 Grow) Fit Large Run).
assert(SmallBits:w2n bits<=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(move_staged_key_facts s t old ns bits live tag (fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride) n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold node_word;destruct b;f_equal;[pose proof(Copy i 2 (Bounds i V) ltac:(lia)) as E|pose proof(Copy i 1 (Bounds i V) ltac:(lia)) as E];cbn in E;rewrite E;reflexivity.
- intros i q [V| ->] B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(allocating_node_preserves_query s t tab heap cap stride idx ret key size d (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End Qz677.

Module Qz678.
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
Import Qz46 Qz578 Qz535.
Import Qz8c Qz579 Qz15f Qz150.
Import Qz160 Qz17b Qz170 Qz7d Qz107.
Import Qz162 Qz15d Qz4b Qz15b Qz64 Qz1b Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz337.
Import Qz57a Qz57b.
Import Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Parameters SourceSemantics.
Import Qz328 Qz57d Qz57e Qz53e.
Import Qz581 Qz582 Qz15c Qz183.
Import Qz180.
Import Qz17c Qz15e Qz556 Qz181.
Import Qz186.
Import Qz668 Qz669 Qz583 Qz56f Qz570.
Import Qz519 Qz5ad Qz66a Qz547.
Import Qz5a9 Qz598.

Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz17d Qz564 Qz676 Qz576 Qz56b Qz56d.
Import Qz599 Qz5b8 Qz59c.
Import Qz66d Qz66e Qz677 Qz66f.
Lemma relocated_query_regions tab heap nodes ord cap stride key size:
allocated_query tab heap key size ->w2n key+size<=w2n heap ->w2n heap<=w2n nodes ->w2n nodes<=w2n ord ->
disjoint_table_query tab heap nodes ord cap stride key size.
Proof.
intros Q End NS OS;split;[now left|intros a J]. destruct(Q a J) as(B & H).
split;[exact H|split;[left;exact B|split;left;lia]].
Qed.
Theorem region_internal_keys {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->allocated_query tab heap key size ->w2n key+size<=w2n heap ->live n ->
w2n d<w2n(n2w size*n2w 8:word 64)%w ->staged_key_facts s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag /\w2n heap+(2*cap+1)*stride<=w2n nodes /\staged_key_facts t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_staged_key_facts entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call) as(nodes & ord & Layout2 & Stage2 & Parent & Moved).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp ltac:(pose proof(proj1 Layout) as(G0 & G1 & G2);lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Call) as(-> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
pose proof Layout2 as(_ & _ & Room & _ & Width & _).
destruct(initialize_region_split pre fin tab heap nodes ord size stride (2*cap) root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia) Sub Small Moved Room Width (query_before_arrays _ _ _ _ _ _ _ _ _ _ Layout2 Foot Space) ltac:(pose proof(w2n_lt heap);lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as(Ret & Done & Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.

Theorem region_internal_routed {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->allocated_query tab heap key size ->w2n key+size<=w2n heap ->
has_word s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->
staged_key_facts s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,routed_index t tab nodes ord(splice_root p idx root)size count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Space Key Small Facts Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(region_internal_keys entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Call) as(-> & ns & ord & Ready & AllKeys & (Located & Leaf & Part & Prefix & Opp) & Query & NewBit & Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Ready as((Range & BoundI & CPos & Low & KeyRoom & Size & _) & _).
exists ns,ord;change(routed_index fin tab ns ord(splice_root p idx root)size count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(publish_region_split pre fin tab heap ns ord root size stride pos idx nl n p d (2*cap) live tag key witness side ret Ready NZ ltac:(lia) ltac:(lia) Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_ & _ & _ & _ & Width & _);exact Width.
- eapply relocated_query_regions;[exact Foot|exact Space|lia|destruct Range as(_ & NR & _);lia].
- pose proof(w2n_lt heap);lia.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact Key].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qz678.

Module Qz679.
Import Base Classical.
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
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.
Import Qz5b9 Qz5a9 Qz598 Qz560 Qz561 Qz599.


Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz671 Qz5c5 Qz5bb.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz58a Qz589 Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba Qz58e.
Import Qz5bd.
Import Qz674 Qz5d0 Qz675.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a1 Qz176 Qz189 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz553.



Import Qz656.
Import Qz5c4.
Import Qz66d Qz66e Qz66f Qz678.
Definition resident_table_query tab heap keys nodes ord cap stride key size :=
allocated_query tab heap key size /\ w2n key+size<=w2n heap /\disjoint_table_query tab keys nodes ord cap stride key size.
Theorem resident_pair_routed {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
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
exists ns ord,routed_index t tab ns ord(splice_root p ni root)size count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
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
pose proof(region_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier (proj2(proj2 Sep)) ltac:(pose proof(w2n_lt heap);pose proof(proj1(proj2 Sep));lia) M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
exact(region_internal_routed pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret
(mapped_preserved _ _ _ _ Call M) ltac:(destruct Ranges as(_ & NR & _);lia) Layout Stage Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim An Ao End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict (proj1 Fits)(proj2 Fits) Str Ak Ah KB (proj1 Sep) (proj1(proj2 Sep))
ltac:(apply bind_other;[discriminate|exact K]) ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))) KF Tail).
Qed.

Theorem resident_pair_ready {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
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
exists ns ord,ready_routed_table t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
destruct(resident_pair_routed s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run) as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d value ret (conj Lay Head) Hp ltac:(destruct Ranges as(A & B & _);lia) Lim Min Room Pos BN BP M T Bit V N P Run) as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
exists nodes2,order2;split;[exact Layout|exists(splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split;[exact Routed|]].
pose proof Ranges as(_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(NI:w2n ni=cap+1) by(unfold ni;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0) as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Theorem resident_search_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,ready_routed_table t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w /\table_array_storage t tab (2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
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
assert(Post:exists ns ord,ready_routed_table fin tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w).
{ apply(resident_pair_ready u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(heap_ptr_at(state_frame u)heap)|change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:table_array_storage fin tab (2*cap)).
{ apply(internal_growth_pair_storage u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(state_frame u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite <-Final;exact Frame];change(ready_routed_table(state_frame t)tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Theorem resident_comparison_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->growing_set_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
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
destruct(resident_search_growth pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite Frame;exact Storage];change(ready_routed_table(state_frame t)tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem resident_public_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
growing_set_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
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
change(growing_set_result last tab heap keys nodes order size stride cap pos next).
apply(resident_comparison_growth st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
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
End Qz679.

Module Qz67a.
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
Import Qz658 Qz670 Qz679.
Definition live_heap_table {F} (s:state 64 F) (heap tab:word 64) size stride :=
exists keys nodes order half pos next, let cap:=2*half in
ready_routed_table s tab keys nodes order size stride cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\w2n order+(cap+1)*8<=w2n heap.

Definition owned_heap_table {F} (s:state 64 F) (heap tab:word 64) size stride (P:word 64 ->word 64 ->word 64 ->N ->Prop) :=
exists keys nodes order half pos next, let cap:=2*half in
P keys nodes order cap /\
ready_routed_table s tab keys nodes order size stride cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\w2n order+(cap+1)*8<=w2n heap.

Theorem insert_owned_heap_table {F} (s t:state 64 F) tab heap key value ret size stride lanes P:
owned_heap_table s heap tab size stride P ->
(forall oldk oldn oldo cap ns ord, P oldk oldn oldo cap ->w2n heap<=w2n ns ->w2n heap<=w2n ord ->P heap ns ord (2*cap)) ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,ready_routed_table s tab keys nodes ord size stride cap pos next -> P keys nodes ord cap ->
resident_table_query tab heap keys nodes ord cap stride key size) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\ w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride P.
Proof.
intros (keys & nodes & order & half & pos & next & Protected & Ready & Bounds & Twice & Min & Ak & An & Ao & End)
Growth Hp Ah Limit Base Width Lanes Query M T K V Run.
set(cap:=2*half) in *.
pose proof Ready as((((TL & NR & ORoom) & KL & _ ) & _) & _).
change(w2n heap_limit) with 2952790016 in ORoom.
pose proof(Query keys nodes order cap pos next Ready Protected) as Regions.
assert(Front:allocated_through(w2n heap)(globals s)) by(exists heap;split;[exact Hp|lia]).
destruct(setter_keeps_frontier (w2n heap) s t _ M Front Run Logic.I) as(stop & Ptr & Grows & Fits).
destruct(setter_keeps_heap_alignment s t _ M (ex_intro _ heap (conj Hp Ah)) Run Logic.I) as(h & Other & Al).
rewrite Ptr in Other;injection Other as <-. exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]].
assert(Next:w2n((next+n2w 1)+n2w 1)%w=w2n next+2).
{ rewrite !frame_slot_offset by(change(dimword 64) with 18446744073709551616;
try rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia);lia. }
assert(Count:w2n(pos+n2w 1)%w=w2n pos+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(Hit:ready_routed_table t tab keys nodes order size stride cap pos next ->owned_heap_table t stop tab size stride P).
{ intro R;exists keys,nodes,order,half,pos,next;split;[exact Protected|split];[exact R|].
repeat split;try assumption;unfold cap in *;lia. }
destruct(N.eq_dec(w2n next)cap) as [Edge|Spare].
- destruct(resident_public_growth s t tab heap keys nodes order pos size stride lanes cap next value key ret Ready
ltac:(lia) Edge ltac:(lia) Hp Limit ltac:(lia) Ak An Ao Ah End Lanes ltac:(unfold cap;lia) Regions M T V K Width Run)
as[Same|(ns & ord & New & Storage)];[exact(Hit Same)|].
destruct(grown_storage_alignment _ _ _ _ _ _ _ _ _ _ New Storage) as(hp & HP & AK & AN & AO & Room).
unfold heap_ptr_at in HP;rewrite Ptr in HP;injection HP as <-.
exists heap,ns,ord,cap,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
+ pose proof New as((((NT & NN & NO) & NK & KN & _) & _) & _).
assert(HN:w2n heap<=w2n ns) by(exact(N.le_trans _ _ _ (N.le_add_r _ _) KN)).
eapply Growth;[exact Protected|exact HN|exact(N.le_trans _ _ _ HN (N.le_trans _ _ _ (N.le_add_r _ _) NN))].
+ split;[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in *;lia.
- destruct(region_public_spare s t tab keys nodes order pos size stride cap next value key ret Ready
ltac:(lia) ltac:(lia) ltac:(lia) (proj2(proj2 Regions)) ltac:(pose proof(proj1(proj2 Regions));pose proof(w2n_lt heap);lia) M T V K Width Run)
as[Same|New];[exact(Hit Same)|].
exists keys,nodes,order,half,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact Protected|split];[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in *;lia.
Qed.

Theorem insert_live_heap_table {F} (s t:state 64 F) tab heap key value ret size stride lanes:
live_heap_table s heap tab size stride ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,ready_routed_table s tab keys nodes ord size stride cap pos next ->
resident_table_query tab heap keys nodes ord cap stride key size) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\ w2n heap<=w2n stop<=w2n heap_limit /\
live_heap_table t stop tab size stride.
Proof.
intros (keys & nodes & ord & half & pos & next & Layout) Hp Ah Lim Base Width Str Query M T K V Run.
eassert(Entry:owned_heap_table s heap tab size stride (fun _ _ _ _=>True)).
{ exists keys,nodes,ord,half,pos,next;auto. }
destruct(insert_owned_heap_table s t tab heap key value ret size stride lanes _ Entry
ltac:(intros;exact Logic.I) Hp Ah Lim Base Width Str (fun k n o c p nx R _=>Query k n o c p nx R) M T K V Run)
as(stop & Ptr & Al & Grows & ks & ns & os & h & p & n & _ & Post).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Grows|]]].
exists ks,ns,os,h,p,n;exact Post.
Qed.
End Qz67a.

Module Qz67b.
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
Import Qz666.
Import Qz649.
Definition segment_apart (base:word 64) bytes (other:word 64) len :=
w2n base+bytes<=w2n other \/w2n other+len<=w2n base.
Definition contained_word (base:word 64) bytes (a:word 64) :=
w2n base<=w2n a /\w2n a+8<=w2n base+bytes.
Lemma segment_packet base bytes a heap:
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(heap:word 64) ->contained_word base bytes a ->
exists out:word 64,w2n base<=w2n out+80 /\w2n out+96<=w2n base+bytes /\
cells(saved_arena_packet out(n2w 0)(n2w 0))a.
Proof.
intros Low Size Room (Start & End);pose proof(w2n_lt heap) as Top;pose proof(w2n_lt a) as Fit.
destruct(N.le_gt_cases(w2n a+16)(w2n base+bytes)) as[First|Last].
- exists(n2w(w2n a-80));assert(Off:w2n(n2w(w2n a-80):word 64)=w2n a-80)
by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|left;apply w2n_11;rewrite frame_slot_offset,Off;lia]].
- exists(n2w(w2n a-88));assert(Off:w2n(n2w(w2n a-88):word 64)=w2n a-88)
by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|right;apply w2n_11;rewrite frame_slot_offset,Off;lia]].
Qed.
Definition table_outside_segment base bytes tab keys nodes ord cap stride:=
segment_apart base bytes tab 88 /\segment_apart base bytes keys((cap+1)*stride) /\
segment_apart base bytes nodes((cap+1)*32) /\segment_apart base bytes ord((cap+1)*8).
Lemma setter_segment_frame {F}(s t:state 64 F) tab keys nodes ord pos size stride cap next heap key value ret base bytes:
mapped s ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
((root_known_empty s tab /\node_header s tab(n2w 0)next cap stride /\w2n next<=cap /\w2n pos<cap /\
insertion_table_layout s tab keys nodes ord pos size stride cap) \/
(table_key_width size /\ready_routed_table s tab keys nodes ord size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->table_outside_segment base bytes tab keys nodes ord cap stride ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,contained_word base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Size Fits (HT & KS & NS & OS) Run a Own.
destruct(segment_packet _ _ _ _ Base Size Fits Own) as(out & Low & End & Cell).
refine(separated_setter_keeps_cell s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia) Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+ intros c Includes;destruct Includes as[->| ->];unfold outside_array;
rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);unfold segment_apart in KS,NS,OS;repeat split;lia.
+ destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
End Qz67b.

Module Qz67c.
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
Import Qz66a Qz66b Qz66c Qz5a9 Qz59c Qz598 Qz560 Qz54d Qz553.
Import Qz39b Qz646 Qz645 Qz649.
Import Qz538 Qz66d Qz63f Qz562 Qz561.
Import Qz66e Qz67a Qz679.
Definition table_regions tab keys nodes ord cap stride:footprint :=
fun a=>~outside_array a tab 88 \/ ~outside_array a keys((cap+1)*stride) \/
~outside_array a nodes((cap+1)*32) \/ ~outside_array a ord((cap+1)*8).
Lemma disjoint_query_intervals keys bytes key size:
w2n key+size<=dimword 64 ->(forall a,query_words key size a ->outside_array a keys bytes) ->
w2n key+size<=w2n keys \/ w2n keys+bytes<=w2n key \/bytes=0 \/size=0.
Proof.
intros Fit Apart;destruct(N.le_gt_cases(w2n key+size)(w2n keys)) as[L|L];[now left|right].
destruct(N.le_gt_cases(w2n keys+bytes)(w2n key)) as[R|R];[now left|right].
destruct(N.eq_dec bytes 0) as[->|B];[now left|];destruct(N.eq_dec size 0) as[->|S];[now right|exfalso].
set(b:=N.max(w2n keys)(w2n key));set(j:=b-w2n key).
assert(J:j<size /\w2n key+j=b /\w2n keys<=b<w2n keys+bytes) by(unfold j,b;lia).
specialize(Apart _ (ex_intro _ j(conj (proj1 J) eq_refl)));unfold outside_array in Apart.
rewrite(query_cell_address key size j Fit (proj1 J)) in Apart;lia.
Qed.
Lemma resident_from_separation tab heap keys nodes ord cap stride key size:
0<size ->size<=stride ->w2n key+size<=dimword 64 ->
(forall a,query_words key size a ->w2n a+8<=w2n heap) ->
disjoint_cells(query_words key size)(table_regions tab keys nodes ord cap stride) ->
resident_table_query tab heap keys nodes ord cap stride key size.
Proof.
intros Width S Fit Below Apart.
assert(Ranges:forall a,query_words key size a ->outside_array a tab 88 /\
outside_array a keys((cap+1)*stride) /\outside_array a nodes((cap+1)*32) /\outside_array a ord((cap+1)*8)).
{ intros a Own;specialize(Apart a Own);unfold table_regions in Apart.
repeat split;apply NNPP;intro Bad;apply Apart;tauto. }
assert(J:size-1<size) by lia.
pose proof(Below _ (ex_intro _ (size-1)(conj J eq_refl))) as End.
rewrite(query_cell_address key size (size-1) Fit J) in End.
split;[intros a Own;split;[exact(Below a Own)|exact(proj1(Ranges a Own))]|split;[lia|split;[|exact Ranges]]].
destruct(disjoint_query_intervals keys ((cap+1)*stride) key size Fit
(fun a H=>proj1(proj2(Ranges a H)))) as[L|[R|[Z|Z]]];try tauto;nia.
Qed.
End Qz67c.

Module Qz67d.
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
Import Qz666.
Import Qz649.
Import Qz67a Qz67b Qz67c Qz679 Qz66d.
Definition separated_segments (owns:word 64 -> N -> Prop) tab stride keys nodes ord cap :=
forall base bytes,owns base bytes ->table_outside_segment base bytes tab keys nodes ord cap stride.

Lemma contained_outside base bytes a other len:
contained_word base bytes a -> segment_apart base bytes other len ->outside_array a other len.
Proof. unfold contained_word,segment_apart,outside_array;intros [? ?] [?|?];[left|right];lia. Qed.

Theorem insert_around_segments {F} (s t:state 64 F) tab heap key value ret size stride lanes
(owns:word 64 ->N ->Prop):
owned_heap_table s heap tab size stride (separated_segments owns tab stride) ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall a,query_words key size a ->exists base bytes,owns base bytes /\contained_word base bytes a) ->
w2n key+size<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride (separated_segments owns tab stride)) /\
forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a.
Proof.
intros Entry Bounds Query Fit Hp Ah Limit Base Width Str M T K V Run.
split.
- eapply insert_owned_heap_table;[exact Entry| |exact Hp|exact Ah|exact Limit|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+ intros ks ns os cap ns' os' Sep Nodes Order b len Hb.
destruct(Sep b len Hb) as(Header & _);destruct(Bounds b len Hb) as(_ & _ & End).
split;[exact Header|split;[left;exact End|split;left;lia]].
+ intros ks ns os cap pos next Ready Sep.
pose proof Ready as (((_ & _ & _ & _ & Small & _) & _) & _).
apply resident_from_separation;[unfold table_key_width in Width;lia|exact Small|exact Fit| |].
* intros a H;destruct(Query a H) as(b & len & Hb & [_ End]);specialize(Bounds b len Hb);lia.
* intros a H;destruct(Query a H) as(b & len & Hb & Own).
destruct(Sep b len Hb) as(A & B & C & D);unfold table_regions.
pose proof (contained_outside _ _ _ _ _ Own A);pose proof (contained_outside _ _ _ _ _ Own B);
pose proof (contained_outside _ _ _ _ _ Own C);pose proof (contained_outside _ _ _ _ _ Own D);tauto.
- intros b len a Hb Cell;destruct Entry as(ks & ns & os & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
destruct(Bounds b len Hb) as(Low & Size & Below).
pose proof Ready as((((Floor & NR & ORoom) & _ ) & _) & _).
eapply setter_segment_frame with(tab:=tab)(heap:=heap)(keys:=ks)(nodes:=ns)(ord:=os)(cap:=2*half)(stride:=stride)(pos:=pos)(size:=size)(next:=next)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit| |exact T|exact K|exact V| |exact Low|exact Size|exact Below|exact(Sep b len Hb)|exact Run|exact Cell].
+ lia.
+ right;split;[exact Width|split;[exact Ready|]];lia.
Qed.
End Qz67d.

Module Qz67e.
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
Section ProtectedUnion.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).
Definition owned_query key:=w2n key+size<=dimword 64 /\
forall a,query_words key size a ->exists b len,owns b len /\contained_word b len a.
Definition source_view (s:state 64 F) := forall t:state 64 F,memaddrs t=memaddrs s ->
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) ->
classified_rows t src owned_query.


Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz1d.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End ProtectedUnion.
End Qz67e.

Module Qz67f.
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
Import Qz67e Qzdb Qz15c Qz183 Qz66d.
Lemma row_query_segment (keys leaf:word 64) size stride lanes cap:
aligned 3 keys ->stride=8*lanes ->size<=stride ->w2n leaf<=cap ->
w2n keys+(cap+1)*stride<dimword 64 ->
let key:=(keys+leaf*n2w stride)%w in
w2n key+size<=dimword 64 /\
forall a,query_words key size a ->contained_word keys ((cap+1)*stride) a.
Proof.
intros A Step Width Index End key.
assert(I:w2n leaf*stride+stride<=(cap+1)*stride) by nia.
assert(E:w2n key=w2n keys+w2n leaf*stride).
{ unfold key;rewrite <-(n2w_w2n leaf) at 1;rewrite word_mul_n2w,frame_slot_offset by lia;reflexivity. }
apply aligned_iff in A;change(w2n keys mod 8=0) in A.
assert(R:((cap+1)*stride) mod 8=0) by(rewrite Step;replace ((cap+1)*(8*lanes)) with (((cap+1)*lanes)*8) by ring;apply N.mod_mul;discriminate).
split;[lia|]. intros a (j & J & ->);unfold contained_word;rewrite(query_cell_address key size j) by lia.
lia.
Qed.

Theorem routed_source_view {F} (s:state 64 F) src keys nodes ord size stride lanes cap pos next
(owns:word 64 -> N ->Prop):
ready_routed_table s src keys nodes ord size stride cap pos next ->
w2n next<=cap ->aligned 3 keys ->stride=8*lanes ->
owns src 88 ->owns keys ((cap+1)*stride) ->owns ord ((cap+1)*8) ->
source_view src size owns s.
Proof.
intros ((Lay & _) & root & live & tag & (Index & _) & Live) Next Al Step Header KeyArray OrdArray.
destruct Lay as((NR & ORoom & Fit) & Tab & Nodes & Pc & Small & _ & Str & Ks & _ & Count & Order).
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
change(w2n heap_limit) with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s src off v ->leaf_table_slot t src off v).
{ intros off v B [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same src 88 _ Header);[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In) as(leaf & Read & Valid).
specialize(Live leaf Valid);exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord ((cap+1)*8) _ OrdArray);[exact Read|].
unfold contained_word,order_slot;rewrite <-(n2w_w2n i) at 1 2;rewrite !word_mul_n2w,!frame_slot_offset by
(change(dimword 64) with 18446744073709551616;lia);lia.
- destruct(row_query_segment keys leaf size stride lanes cap Al Step Small ltac:(lia)
ltac:(change(dimword 64) with 18446744073709551616;lia)) as(End & Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.
End Qz67f.
