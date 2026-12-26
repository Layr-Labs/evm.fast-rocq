From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0001 ProofBatch0022 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0018 ProofBatch0030 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0023 ProofBatch0028 ProofBatch0025.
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
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src Require combin.
From Galette.HOL.src.list.src Require list.

Module Qz440.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.

Import Qz43b Qz43c Qz43d.
Import Qz43e Qz43f Qz3f2.
Theorem measured_branch_packet {F} (s t:state 64 F) frame node hp fp sp payload st pad child tag len value vlen vf ret:
let width:=slot_width child tag len in let sz:=branch_offset width 0 16 in
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 3) ->
has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->w2n payload=sz+string_width vlen vf ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(header_measure_entry s t payload ret M Pay Run) as (entry & fin & Body & Out & Loc & Me & G & Mem & BE).
assert(K:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct K as (N & KindE & H & PayE).
assert(D:memaddrs entry=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:first_at entry value vlen vf) by(apply(first_at_frame s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
rewrite Out;apply(allocated_branch_packet entry fin frame node hp fp sp payload st pad child tag len value vlen vf ret);
try assumption;try solve[unfold arena_pointers;rewrite G;exact P|rewrite G;assumption|rewrite Mem;assumption].
- exact(eq_trans(Field 160)V).
- exact(eq_trans(Field 168)L).
Qed.
End Qz440.

Module Qz441.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz159 Qz3de Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import Qz437 Qz40c Qz3e1 Qz3df.
Theorem branch_value_sum {F} (s t:state 64 F) n value len first:
code s=guest_table ->has_word s payload_key(n2w n) ->eval s value_ptr_expr=Some(ValWord value) ->
eval s value_size_expr=Some(ValWord len) ->first_at s value len first ->evaluate(value_add,s)=(None,t) ->
has_word t payload_key(n2w(n+string_width len first)).
Proof.
intros Code Base Ptr Len Read Run;destruct(normal_bind _ _ _ _ _ _ _ Run)
as (vs & pc & ls & rt & val & z & fin & A & L & Call & Update & ->).
cbn [extra.OPT_MMAP] in A;rewrite Ptr,Len in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "rlp_value_encoded_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_rlp_value_encoded_len,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "rlp_value_encoded_len")[ValWord value;ValWord len]=Some(pc,(ls,rt))) in L.
rewrite Code in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ D L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Keys:has_word entry(strlit "p")value /\has_word entry(strlit "n")len).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(First:first_octet entry(strlit "p")len first).
{ unfold first_octet,first_at in *;destruct((n2w 0<+len)%w);[cbn [eval];rewrite(proj1 Keys)|];exact Read. }
pose proof(exact_value_measure entry z len first val Code (proj2 Keys) First Call) as ->.
lazymatch type of Update with evaluate(_,?st)=_=>set(resumed:=st) in Update end.
assert(K:has_word resumed payload_key(n2w n) /\has_word resumed(strlit "vl2")(n2w(string_width len first))).
{ unfold resumed,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
apply leave_word;[discriminate|exact(payload_add _ _ _ _ _ (proj1 K)(proj2 K) Update)].
Qed.

Theorem branch_payload_measure {F} (s t:state 64 F) frame node child tag len value vlen vf base:
let width:=slot_width child tag len in
branch_reads frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->
mapped s ->holds frame(memory s) ->has_word s(strlit "node")node ->has_word s payload_key(n2w base) ->
eval s value_ptr_expr=Some(ValWord value) ->eval s value_size_expr=Some(ValWord vlen) ->first_at s value vlen vf ->
evaluate(branch_sizes,s)=(None,t) ->
has_word t payload_key(n2w(branch_offset width base 16+string_width vlen vf)).
Proof.
intros width Reads Dom M Own Node P Ptr Len First E;destruct(normal_decl _ _ _ _ _ _ E) as (x & z & [= <-] & Body & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
destruct(sequence_normal _ _ _ _ Body) as (u & Loop & Last).
assert(K:has_word start(strlit "node")node /\has_word start(strlit "i")(n2w 0) /\has_word start payload_key(n2w base)).
{ unfold start,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Id & Pay).
pose proof(exact_branch_measure start u frame node child tag len base 0 Reads Dom M Own ltac:(lia) Nd Id Pay Loop) as Sum.
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") child_size_loop eq_refl start u None Loop Logic.I);exact Nd).
pose proof(f_equal fst(scan_keeps_data start u None (proj1 M) Loop)) as Mem;change(memory u=memory s) in Mem.
pose proof(evaluate_invariants _ _ _ _ Loop) as (D & _ & Endian & _).
assert(Fld:forall i,eval u(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s u node _ Node Nu D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:first_at u value vlen vf) by(apply(first_at_frame s u _ _ _ D Endian);[exact(f_equal(fun m=>m(byte_align value))Mem)|exact First]).
apply leave_word;[discriminate|exact(branch_value_sum u z _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M))
Sum (eq_trans(Fld 160) Ptr)(eq_trans(Fld 168) Len) Fir Last)].
Qed.
End Qz441.

Module Qz442.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.

Import Qz43b Qz43c Qz43d.
Import Qz43e Qz43f Qz3f2.
Import Qz440 Qz419 Qz441 Qz3e3 Qz3e1 Qz163 Qz3df.
Lemma branch_sizing_pure {F} (s t:state 64 F):code s=guest_table ->evaluate(branch_sizes,s)=(None,t) ->memory_globals t=memory_globals s.
Proof.
intros C Run;destruct(normal_decl _ _ _ _ _ _ Run) as (x & z & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
destruct(seq_done _ _ _ _ Body) as (u & Loop & V).
assert(Read:@preserves_data F value_add) by(apply(arithmetic_body_sound (arithmetic_function 6)(arithmetic_functions_sound 6));vm_compute;reflexivity).
exact(eq_trans(Read u z None(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) V)(scan_keeps_data entry u None C Loop)).
Qed.
Theorem finish_branch_frame {F} (s t:state 64 F) frame fr node hp fp sp st pad child tag len value vlen vf ret:
let width:=slot_width child tag len in let sz:=branch_offset width 0 16 in
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->
sz+string_width vlen vf+9<dimword 64 ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let count:=sz+string_width vlen vf in let bytes:=header_width(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run count bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 3)) by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A) as (pay & v & Rp0 & B & ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 40 (n2w 0) pay);[|exact Initial|exact Rp0] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B) as (cbuf & w & Rc & D0 & ->).
destruct(returned_decl _ _ _ _ _ _ _ D0) as (clen & last & Rl & E & ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
change(evaluate(Seq(when_tag 2 extension_sizes)(Seq(when_tag 3 branch_sizes)prepend_header),entry)=(Some(panSem.Return ret),last)) in E.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 2 extension_sizes) eq_refl a b (Some(panSem.Return v)) R) E) as (mid & Ext & Later).
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry payload_key(n2w 0)).
{ unfold entry,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (Ne & Ke & Pe).
rewrite evaluate_eqn in Ext;cbn [when_tag evaluate_body eval] in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid)) in Ext;rewrite evaluate_eqn in Ext;injection Ext as <-.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 3 branch_sizes) eq_refl a b (Some(panSem.Return v)) R) Later) as (mid & Scan & Header).
rewrite evaluate_eqn in Scan;cbn [when_tag evaluate_body eval] in Scan;rewrite Ke in Scan;change(evaluate(branch_sizes,entry)=(None,mid)) in Scan.
assert(Fe:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node i Node Ne);reflexivity).
pose proof(branch_payload_measure entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe (eq_trans(Fe 160)V)(eq_trans(Fe 168)L) First Scan) as Measured.
pose proof(branch_sizing_pure entry mid (proj1 M) Scan) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as G;change(memory mid=memory s) in Mem;change(globals mid=globals s) in G.
pose proof(evaluate_invariants _ _ _ _ Scan) as (D & _ & BE & _).
assert(Nm:has_word mid(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") branch_sizes eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:has_word mid(strlit "k")(n2w 3)) by(unfold has_word;rewrite(framed_sound(strlit "k") branch_sizes eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:first_at mid value vlen vf) by(apply(first_at_frame s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(measured_branch_packet mid last frame node hp fp sp (n2w count) st pad child tag len value vlen vf ret
(mapped_preserved _ _ _ _ Scan M) ltac:(unfold arena_pointers;rewrite G;exact Ptrs) Ord ltac:(rewrite G;exact StG) ltac:(rewrite G;exact Pg)
Nm Km Measured ltac:(rewrite C;exact Small) C (eq_trans(Fm 160)V)(eq_trans(Fm 168)L) Fir
ltac:(rewrite Mem;exact Sources) Outside ltac:(rewrite Mem;exact Own) Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Header) as Result.
cbn zeta in Result;rewrite C in Result;exact Result.
Qed.
End Qz442.

Module Qz443.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Definition extension_ref_output:=match after_compact with Seq _ (If _ _ p)=>p|_=>panLang.Skip end.
Example actual_extension_ref:extension_ref_output=DecCall(strlit "w3") One(strlit "node_write_ref")
[leaf_field 48;fill_cursor](advance_output(strlit "w3")).
Proof. reflexivity. Qed.
Theorem extension_ref_advance {F} (s t:state 64 F) child buf off:
mapped s ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->eval s(leaf_field 48)=Some(ValWord child) ->
w2n buf+off+33<=dimword 64 ->evaluate(extension_ref_output,s)=(None,t) ->
let width:=w2n(reference_width s child) in
has_word t offset_key(n2w(off+width)) /\(guest_arenas s ->guest_arenas t) /\
forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n buf+off)width) ->
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O Child Room E width;rewrite actual_extension_ref in E.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off) by(apply frame_slot_offset;lia).
destruct(reference_binding s t (strlit "w3") (leaf_field 48) fill_cursor (advance_output(strlit "w3"))
child (buf+n2w off)%w M Child (cursor_value s buf off B O) ltac:(rewrite Pos;lia) E)
as (mid & last & Update & -> & L & _ & Safe & Keep).
assert(Keys:has_word mid offset_key(n2w off) /\has_word mid(strlit "w3")(n2w width)).
{ unfold has_word,width,offset_key;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
pose proof(offset_add mid last _ off width (proj1 Keys)(proj2 Keys) Update) as New.
destruct(assignment_state _ _ _ _ Update) as (v & _ & ->).
split;[apply leave_word;[discriminate|exact New]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End Qz443.

Module Qz444.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159.
Import Qz443 Qz438.
Lemma digest_area_transport {F} (s t:state 64 F) child len frame:
globals t=globals s ->memaddrs t=memaddrs s ->digest_area s child len frame ->digest_area t child len frame.
Proof. intros G D;unfold digest_area;rewrite G,D;auto. Qed.
Theorem extension_output_effect {F} (s t:state 64 F) frame node buf off compact clen cf child tag len:
mapped s ->guest_arenas s ->has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 2) ->
has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->first_at s compact clen cf ->
eval s(leaf_field 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
let start:=w2n buf+off in let ks:=string_width clen cf in let rs:=w2n(ref_model child tag len) in
start+ks+128<dimword 64 ->w2n clen+9<dimword 64 ->outside_packet frame buf ->
start+ks+rs<=w2n heap_limit ->(needs_digest child tag len ->digest_area s child len frame) ->
holds frame(memory s) ->evaluate(nonbranch_output,s)=(None,t) ->
has_word t offset_key(n2w(off+ks+rs)) /\guest_arenas t /\holds frame(memory t).
Proof.
intros Map Arena Node Kind Buf Off Compact Length CFirst Ptr Saved start ks rs Room CS Away Fit Perm Own Run.
assert(KAt:w2n(buf+n2w off)%w=start) by(unfold start;apply frame_slot_offset;lia).
destruct(encoding_binding s t (strlit "w") fill_cursor (Var Local(strlit "cbuf")) (Var Local(strlit "clen"))
after_compact (buf+n2w off)%w compact clen cf Map (cursor_value _ _ _ Buf Off) Compact Length
CFirst ltac:(rewrite KAt;lia) CS Run) as (st & last & Tail & -> & G & L & Ms & Endian & Frame).
change(unchanged_around_bytes s st (w2n(buf+n2w off)%w) ks) in Frame;rewrite KAt in Frame.
destruct(seq_done _ _ _ _ Tail) as (mid & Adv & Choice).
assert(Old:has_word st offset_key(n2w off)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Off).
assert(Emit:has_word st(strlit "w")(n2w ks)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(offset_add st mid (strlit "w") off ks Old Emit Adv) as New.
destruct(assignment_state _ _ _ _ Adv) as (v & _ & ->).
lazymatch type of Choice with evaluate(_,?mid)=_=>set(current:=mid) in * end.
assert(Keys:has_word current(strlit "k")(n2w 2) /\has_word current(strlit "buf")buf /\has_word current(strlit "node")node).
{ unfold current,has_word;cbn [set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;auto. }
destruct Keys as (K & B & N).
rewrite evaluate_eqn in Choice;cbn [evaluate_body eval] in Choice;rewrite K in Choice.
change(evaluate(extension_ref_output,current)=(None,last)) in Choice.
assert(D:memaddrs current=memaddrs s) by(exact(eq_trans(proj2 Ms)(eq_sym(proj2 Map)))).
assert(Kept:holds frame(memory current)).
{ apply(holds_local frame (memory s)(memory current));[intros a Live;apply Frame;specialize(Away a Live);unfold start in *;lia|exact Own]. }
destruct(Saved _ Kept) as (ChildEq & Tag & Len).
assert(Field:eval current(leaf_field 48)=eval s(leaf_field 48)) by(exact(leaf_field_frame s current node 48 Node N D ChildEq)).
assert(Tg:child_tag current child=tag) by(unfold child_tag;rewrite Tag;reflexivity).
assert(Ln:child_length current child=len) by(unfold child_length;rewrite Len;reflexivity).
assert(W:w2n(reference_width current child)=rs) by(unfold reference_width;rewrite Tg,Ln;reflexivity).
destruct(extension_ref_advance current last child buf (off+ks) Ms B New (eq_trans Field Ptr) ltac:(unfold start in Room;lia) Choice) as (Cursor & Safe & FrameEnd).
rewrite W in Cursor,FrameEnd;rewrite Tg,Ln in FrameEnd.
split;[apply leave_word;[discriminate|exact Cursor]|split].
- apply Safe;apply(globals_give_arenas s current (eq_sym G) Arena).
- apply FrameEnd;[intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;unfold start in Fit;lia|intros Need;apply(digest_area_transport s current _ _ _ G D (Perm Need))|exact Kept].
Qed.
End Qz444.

Module Qz445.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.

Import Qz43e Qz43c Qz3f2.
Theorem measured_packet_reservation {F} (s t:state 64 F) hp fp sp payload st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in let floor:=w2n hp+bytes in
exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\locals entry=(locals s |+ (strlit "hl",ValWord(n2w(header_width payload)))) |+ (strlit "buf",ValWord hp) /\
mapped entry /\guest_arenas entry /\workspace_layout entry floor st pad /\floor<=w2n heap_limit /\
memory entry=memory s /\be entry=be s.
Proof.
intros M P Ord St Pad Pay Small Run.
destruct(header_measure_entry s t payload ret M Pay Run) as (u & last & Fill & Out & Loc & Mu & G & Mem & BE).
assert(K:has_word u(strlit "hl")(n2w(header_width payload)) /\has_word u(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct(fill_packet_reservation u last hp fp sp payload st pad ret Mu ltac:(unfold arena_pointers;rewrite G;exact P) Ord
ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) (proj1 K)(proj2 K) Small Fill) as
(entry & fin & Body & Out2 & L & M2 & A & W & Hi & Mem2 & BE2).
exists entry,fin;rewrite Out,Out2,L,Loc;split;[exact Body|split;[reflexivity|split;[reflexivity|split;[exact M2|split;[exact A|split;[exact W|split;[exact Hi|split;congruence]]]]]]].
Qed.
End Qz445.

Module Qz446.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159.
Import Qz443 Qz438.
Theorem packet_digest_area {F} (s:state 64 F) frame buf floor st pad child len:
mapped s ->workspace_layout s floor st pad ->w2n buf<=floor ->outside_packet frame buf ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
ordinaryDomain(child+n2w 16)%w ->w2n len+136<dimword 64 ->~cells frame(child+n2w 24)%w ->digest_area s child len frame.
Proof.
intros Map ((hp & Hp & Above & High) & St & Pad) Buf Away Al Ap Rs Rp DS DP D Size Sep.
exists hp,st,pad;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;lia.
Qed.
End Qz446.

Module Qz447.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz444.
Theorem extension_buffer_effect {F} (s t:state 64 F) frame node buf payload compact clen cf child tag len ret:
mapped s ->guest_arenas s ->holds frame(memory s) ->has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 2) ->
has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n buf) ->
eval s(leaf_field 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
outside_packet frame buf ->(needs_digest child tag len ->digest_area s child len frame) ->
let hw:=header_width payload in let ks:=string_width clen cf in let rs:=w2n(ref_model child tag len) in
w2n buf+hw+ks+rs<=w2n heap_limit ->w2n clen+9<dimword 64 ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\memory t(node+n2w 16)%w=panSem.Word(n2w(hw+ks+rs)) /\holds frame(memory t).
Proof.
intros Map Arena Own Node Kind Buf Hl Pay Comp Cl First Low Ptr Sources Outside Perm hw ks rs Fit Size C8 C16 E.
assert(R:w2n buf+hw+ks+128<dimword 64) by(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia).
destruct(seq_return_after fill_header_call _ s t ret (fun a b v R=>ordinary_or_raise_sound fill_header_call eq_refl a b (Some(panSem.Return v)) R) E) as (u & Header & Rest).
destruct(fill_header_frame s u buf payload (proj1 Map) Buf Pay ltac:(unfold hw in R;lia) Header) as (L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off) in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;
destruct(seq_return_after p _ entry fin ret (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) Body) as (mid & Choose & Publish) end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 2) /\has_word entry(strlit "buf")buf /\has_word entry offset_key(n2w hw) /\has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;auto 8. }
destruct Keys as (N & K & B & Off & C & Clen).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame (memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);unfold hw in Fit;lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header) as (D & _ & Byte & _).
destruct(Sources _ Owned) as (Field & _).
assert(Fir:first_at entry compact clen cf).
{ destruct((n2w 0<+clen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s entry _ _ _ D Byte);[apply HF;left;apply Low;reflexivity|exact First]. }
rewrite evaluate_eqn in Choose;cbn [evaluate_body eval] in Choose;rewrite K in Choose.
change(evaluate(nonbranch_output,entry)=(None,mid)) in Choose.
destruct(extension_output_effect entry mid frame node buf hw compact clen cf child tag len (mapped_preserved _ _ _ _ Header Map)
(globals_give_arenas s entry (eq_sym G) Arena) N K B Off C Clen Fir
(eq_trans(leaf_field_frame s entry node 48 Node N D Field) Ptr)
ltac:(intros m H;rewrite Field;exact(Sources m H)) R Size Outside Fit
ltac:(intros Need;exact(digest_area_transport s entry _ _ _ G D (Perm Need))) Owned Choose) as (Written & _ & Kept).
assert(NM:has_word mid(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") nonbranch_output eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:has_word mid(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound(strlit "buf") nonbranch_output eq_refl _ _ _ Choose Logic.I);exact B).
destruct(publish_rlp_effect mid fin node buf _ ret NM BM Written Publish) as (-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame (memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End Qz447.

Module Qz448.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz444.
Import Qz445 Qz446 Qz447 Qz3f2.
Theorem measured_extension_packet {F} (s t:state 64 F) frame node hp fp sp st pad payload compact clen cf child tag len ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->holds frame(memory s) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 2) ->has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->
eval s(leaf_field 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
outside_packet frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(needs_digest child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) ->
w2n payload=string_width clen cf+w2n(ref_model child tag len) ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros M P Ord Own StG Pg Node Kind Pay C Cl First Low Ptr Sources Out As Ap Rs Rp St Pad Digest Sum Size CS C8 C16 E bytes.
destruct(measured_packet_reservation s t hp fp sp payload st pad ret M P Ord StG Pg Pay Size E) as
(entry & fin & Body & MemOut & Loc & Me & A & Work & Limit & Mem & BE).
assert(K:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 2) /\has_word entry(strlit "buf")hp /\
has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload /\has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as (N & KindE & B & H & PayE & Ce & ClE).
assert(D:memaddrs entry=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:eval entry(leaf_field 48)=eval s(leaf_field 48)) by(apply(leaf_field_frame s entry node _ Node N D);rewrite Mem;reflexivity).
assert(Fir:first_at entry compact clen cf) by(apply(first_at_frame s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(Perm:needs_digest child tag len ->digest_area entry child len frame).
{ intro Need;destruct(Digest Need) as (Dom & Room & Sep);apply(packet_digest_area entry frame hp (w2n hp+bytes) st pad child len);try assumption;lia. }
destruct(extension_buffer_effect entry fin frame node hp payload compact clen cf child tag len ret Me A ltac:(rewrite Mem;exact Own)
N KindE B H PayE Ce ClE Fir Low (eq_trans Field Ptr) ltac:(rewrite Mem;exact Sources) Out Perm ltac:(lia) CS C8 C16 Body)
as (-> & Cache & Count & Keep).
assert(Eq:header_width payload+string_width clen cf+w2n(ref_model child tag len)=bytes) by(unfold bytes;lia).
rewrite Eq in Count;rewrite MemOut;auto 6.
Qed.
End Qz448.

Module Qz449.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz159 Qz3de Qz3df Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import Qz3e3 Qz3e1.
Theorem extension_payload_sum {F} (s t:state 64 F) n child:code s=guest_table ->has_word s payload_key(n2w n) ->
eval s(leaf_field 48)=Some(ValWord child) ->evaluate(extension_sizes,s)=(None,t) ->
has_word t payload_key(n2w(n+w2n(reference_width s child))) /\memory_globals t=memory_globals s.
Proof.
intros C Len Child E;split.
- destruct(normal_bind _ _ _ _ _ _ _ E)
as (vs & b & ls & rt & val & z & u & A & L & Call & Run & ->).
change(extra.OPT_MMAP(eval s)[leaf_field 48]=Some vs) in A;cbn [extra.OPT_MMAP] in A;rewrite Child in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_ref_len")=Some([(strlit "child",One)],(function_body guestFn_node_ref_len,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (m & [= <-] & Key & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st) in Call end.
pose proof(measured_reference_model start z child (child_tag s child)(child_length s child) val C Key (identify_word _)(identify_word _) Call) as Ret.
change(val=ValWord(reference_width s child)) in Ret;rewrite Ret in Run.
set(k:=w2n(reference_width s child));assert(W:n2w k=reference_width s child) by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(P:has_word entry payload_key(n2w n) /\has_word entry(strlit "rl")(n2w k)).
{ unfold entry,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,W;auto. }
apply leave_word;[discriminate|exact(payload_add entry u _ n k (proj1 P)(proj2 P) Run)].
- apply(length_reader_sound (reader_env scan_readers)(checked_readers_sound scan_readers ltac:(vm_compute;reflexivity)) extension_sizes ltac:(vm_compute;reflexivity) s t None C E).
Qed.
End Qz449.

Module Qz44a.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz444.
Import Qz445 Qz446 Qz447 Qz3f2.
Import Qz448 Qz449 Qz419 Qz3e3 Qz3e1 Qz3df.
Theorem finish_extension_frame {F} (s t:state 64 F) frame fr node hp fp sp st pad compact clen cf child tag len ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->holds frame(memory s) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(string_width clen cf)) ->
memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->
first_at s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->
eval s(leaf_field 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
outside_packet frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(needs_digest child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) ->
let count:=string_width clen cf+w2n(ref_model child tag len) in count+9<dimword 64 ->w2n clen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 2)) by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A) as (pay & v & Rp & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (buf & w & Rc & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as (clvalue & last & Rl & E & ->).
assert(Vp:pay=ValWord(n2w(string_width clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 40 (n2w(string_width clen cf)) pay);[|exact Initial|exact Rp] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 24 compact buf);[|exact Compact|exact Rc] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 32 clen clvalue);[|exact Length|exact Rl] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
change(evaluate(Seq(when_tag 2 extension_sizes)(Seq(when_tag 3 branch_sizes)prepend_header),entry)=(Some(panSem.Return ret),last)) in E.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 2 extension_sizes) eq_refl a b (Some(panSem.Return v)) R) E) as (mid & Ext & Later).
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 2) /\has_word entry(strlit "payload")(n2w(string_width clen cf)) /\
has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as (Ne & K & Pa & Co & Cl).
rewrite evaluate_eqn in Ext;cbn [when_tag evaluate_body eval] in Ext;rewrite K in Ext;change(evaluate(extension_sizes,entry)=(None,mid)) in Ext.
assert(Fe:eval entry(leaf_field 48)=eval s(leaf_field 48)) by(apply(leaf_field_frame s entry node 48 Node Ne);reflexivity).
destruct(extension_payload_sum entry mid (string_width clen cf) child (proj1 M) Pa (eq_trans Fe Ptr) Ext) as (Measured & Data).
destruct(Sources _ Own) as (_ & Tg & Le0).
assert(W:reference_width entry child=ref_model child tag len) by(unfold reference_width,child_tag,child_length;change(memory entry) with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as G;change(memory mid=memory s) in Mem;change(globals mid=globals s) in G.
pose proof(evaluate_invariants _ _ _ _ Ext) as (D0 & _ & BE & _).
assert(Keep:forall key w,has_word entry key w ->framed key extension_sizes=true ->has_word mid key w).
{ intros key word Prev Check;unfold has_word;rewrite(framed_sound key extension_sizes Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:has_word mid(strlit "k")(n2w 2)) by(exact(Keep _ _ K eq_refl)).
assert(Nm:has_word mid(strlit "node")node) by(exact(Keep _ _ Ne eq_refl)).
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 3 branch_sizes) eq_refl a b (Some(panSem.Return v)) R) Later) as (after & Skip & Header).
rewrite evaluate_eqn in Skip;cbn [when_tag evaluate_body eval] in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after)) in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(C:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Field:eval mid(leaf_field 48)=eval s(leaf_field 48)) by(apply(leaf_field_frame s mid node _ Node Nm D0);rewrite Mem;reflexivity).
assert(Fir:first_at mid compact clen cf) by(apply(first_at_frame s mid _ _ _ D0 BE);[rewrite Mem;reflexivity|exact First]).
pose proof(measured_extension_packet mid last frame node hp fp sp st pad (n2w count) compact clen cf child tag len ret
(mapped_preserved _ _ _ _ Ext M) ltac:(unfold arena_pointers;rewrite G;exact P) Ord ltac:(rewrite Mem;exact Own)
ltac:(rewrite G;exact StG) ltac:(rewrite G;exact Pg) Nm Km Measured
(Keep _ _ Co eq_refl)(Keep _ _ Cl eq_refl) Fir Low (eq_trans Field Ptr)
ltac:(rewrite Mem;exact Sources) Out As Ap Rs Rpad St Pad Digest C ltac:(rewrite C;exact Small) CS C8 C16 Header) as Result.
cbn zeta in Result;rewrite C in Result;exact Result.
Qed.
End Qz44a.

Module Qz44b.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz43a Qz442 Qz41b Qz41a Qz3f0 Qz3f4 Qzf5 Qz3aa.
Import Qz44a.
Definition extension_cells (node child a:word64):=In a[(node+n2w 48)%w;child;(child+n2w 16)%w].
Definition saved_extension_cells (m:word_heap)(node child:word64):heap_assertion.
Proof.
refine {|cells:=fun a=>extension_cells node child a \/w2n heap_limit<=w2n a;
holds:=fun m'=>forall a,extension_cells node child a \/w2n heap_limit<=w2n a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition finish_extension_data {F} (s:state 64 F) fr node:=
exists hp fp sp st pad compact clen cf child tag len,
let frame:=saved_extension_cells(memory s)node child in
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
memory s node=panSem.Word(n2w 2) /\memory s(fr+n2w 40)%w=panSem.Word(n2w(string_width clen cf)) /\
memory s(fr+n2w 24)%w=panSem.Word compact /\memory s(fr+n2w 32)%w=panSem.Word clen /\
first_at s compact clen cf /\((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\
memory s(node+n2w 48)%w=panSem.Word child /\memaddrs s(node+n2w 48)%w /\
memory s child=panSem.Word tag /\memory s(child+n2w 16)%w=panSem.Word len /\
outside_packet frame hp /\aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
(needs_digest child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) /\
string_width clen cf+w2n(ref_model child tag len)+9<dimword 64 /\w2n clen+9<dimword 64 /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w.
Theorem extension_finish_links {F} (s t:state 64 F) sp fr rest node:mapped s ->
packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->finish_extension_data s fr node ->
evaluate(fill_finish_call,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map (_ & Low & Top & Links) Nd (hp & fp & scratch & st & pad & compact & clen & cf & child & tag & len &
P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside &
As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16) Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
rewrite(proj1 Map) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ finish_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "fr")fr /\has_word entry(strlit "node")node) by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval entry _ _ _ (proj2 Keys)).
cbn [ValWord mem_load mem_load_f];change(memaddrs entry) with(memaddrs s);change(memory entry) with(memory s);
destruct(classical_dec _) as [Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=saved_extension_cells(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold extension_cells;cbn;auto. }
destruct(finish_extension_frame entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret
Map P Ord ltac:(intros a _;reflexivity) StG Pg (proj2 Keys)(proj1 Keys) Kind Pay Comp Len First Before (Field 48 child Ptr Pm)
Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run) as (_ & _ & _ & _ & Saved).
intros a InA;apply Saved;right;pose proof(member_above_scratch _ _ _ Links a InA);change(w2n heap_limit) with scratchStart;lia.
Qed.
End Qz44b.

Module Qz44c.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz40c Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz112 Qzd7 ProtectedGlobal.
Import Qz411 Qz414 Qz415 Qz3e0.
Example begin_stores_global key:call_global_check key(preserves_key key 0)begin_stores=true.
Proof. reflexivity. Qed.
Theorem branch_begin_globals {F} (s t:state 64 F) ret:code s=guest_table ->eval s begin_tag=Some(ValWord(n2w 3)) ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros Code Tag E;destruct(returned_decl _ _ _ _ _ _ _ E) as (tag & u & Read & A & ->).
change(eval s begin_tag=Some tag) in Read;rewrite Tag in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A) as (x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C) as (zz & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(K:has_word entry(strlit "k")(n2w 3)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run.
cbn [evaluate_body eval] in Run;rewrite K in Run;change(evaluate(begin_stores,entry)=(Some(panSem.Return ret),last)) in Run ||
(change(evaluate(panLang.Skip,entry)) with (None,entry) in Run;change(evaluate(begin_stores,entry)=(Some(panSem.Return ret),last)) in Run).
change(globals last=globals entry);apply fmap_eq_flookup;intro key.
exact(full_globals_sound key _ (preserves_key_sound _ 0) begin_stores (begin_stores_global key) entry last _ Code Run).
Qed.
Example begin_keeps_workspace key:In key(map strlit ["frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"]) ->
call_global_check key(preserves_key key 16)(function_body guestFn__node_rlp_begin)=true.
Proof. intros [<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem begin_workspace_cells {F} (s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
forall key,In key(map strlit ["frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"]) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E key H;exact(full_globals_sound key _ (preserves_key_sound _ 16) _ (begin_keeps_workspace key H) s t _ C E). Qed.
End Qz44c.

Module Qz44d.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz40c Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413 Qz3e0.
Import Qz414 Qz416 Qz41b.
Import Qz422 Qz42a Qz42f Qz423 Qz3c6 Qz41c Qz44b Qz44c Qz3f6 Qz41f.
Definition extension_input {F} (s:state 64 F) (node hp st pad:word64):=exists child tag len,
let frame:=saved_extension_cells(memory s)node child in
memory s node=panSem.Word(n2w 2) /\w2n node+56<=w2n hp /\memory s(node+n2w 48)%w=panSem.Word child /\memaddrs s(node+n2w 48)%w /\
memory s child=panSem.Word tag /\memory s(child+n2w 16)%w=panSem.Word len /\
(forall a,extension_cells node child a ->w2n a+8<=w2n hp) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
(needs_digest child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w.
Lemma ref_width_ceiling child tag len:w2n(ref_model child tag len)<=33.
Proof.
unfold ref_model,reference_word;destruct(bool_decide(child=n2w 0));[vm_compute;discriminate|].
destruct(bool_decide(tag=n2w 0));[reflexivity|];destruct((len<+n2w 32)%w) eqn:Small;[|reflexivity].
rewrite word_lo_w2n in Small;apply N.ltb_lt in Small;change (w2n len<32) in Small;lia.
Qed.
Theorem begin_installs_extension_data {F} (s t:state 64 F) fr node hp fp sp st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->eval s begin_tag=Some(ValWord(n2w 2)) ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->extension_input s node hp st pad ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->finish_extension_data t fr node.
Proof.
intros M P Ord StG Pg Fr Node Tag Low High (child & tag & len & Kind & Before & Ptr & Pd & ChildTag & Length & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16) Run.
destruct(initialized_compact_frontier s t fr node hp fp sp _ ret M P Ord Fr Node Tag (or_intror eq_refl) Run) as (next & Next & Adv & Fit).
assert(Base:w2n hp<=w2n heap_limit) by lia.
assert(R:w2n fr+48<=dimword 64) by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp) by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n heap_limit ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i [<-|[<-|[<-|[]]]] Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;change(w2n heap_limit) with scratchStart in Lo;lia. }
destruct(initialize_measured_node s t fr node hp (n2w 2) 0 ret M (proj1 P) Base Fr Node Tag (or_introl(conj eq_refl eq_refl)) (Apart (byte_align hp) ltac:(lia)) Run)
as (clen & cf & Buf & Cl & Pay & Clsize & CF & Keep);rewrite N.add_0_r in Pay.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a) by(intros a H;apply Keep;[left;exact H|apply Apart;lia]).
assert(Saved:forall a,extension_cells node child a ->memory t a=memory s a) by(intros a H;apply Old,Below;exact H).
assert(AT:guest_arenas t).
{ apply(arena_check_sound walk_helpers walk_helpers_sound (function_body guestFn__node_rlp_begin) ltac:(vm_compute;reflexivity) s t (Some(panSem.Return ret)) M);[exists hp,fp,sp;auto|exact Run|exact Logic.I]. }
destruct AT as (h2 & f2 & s2 & Pt & Ot);pose proof(proj1 Pt) as H;rewrite Next in H;injection H as <-.
pose proof(begin_workspace_cells s t ret (proj1 M) Run) as G;pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as D.
exists next,f2,s2,st,pad,hp,clen,cf,child,tag,len;split;[exact Pt|split;[exact Ot|split;[rewrite G by(cbn;auto);exact StG|split;[rewrite G by(cbn;auto);exact Pg|]]]].
split;[rewrite Old by lia;exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[lia|]]]]]].
split;[rewrite Saved by(unfold extension_cells;cbn;auto);exact Ptr|split;[rewrite D;exact Pd|split;[rewrite Saved by(unfold extension_cells;cbn;auto);exact ChildTag|split;[rewrite Saved by(unfold extension_cells;cbn;auto);exact Length|]]]].
split;[intros a [Meta|Hi];[left;specialize(Below a Meta);lia|right;exact Hi]|].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(ref_width_ceiling child tag len);pose proof(width_room clen cf);change heapEnd with 33806089704 in Clsize.
change(dimword 64) with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
Qed.
End Qz44d.

Module Qz44e.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz43a Qz442 Qz41b Qz41a Qz3f0 Qz3f4 Qzf5 Qz3aa.
Definition finish_branch_data {F} (s:state 64 F) fr node:=
exists hp fp sp st pad child tag len value vlen vf,
let frame:=saved_branch_cells(memory s)node child tag value vlen in
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
memory s node=panSem.Word(n2w 3) /\memory s(fr+n2w 40)%w=panSem.Word(n2w 0) /\
branch_offset(slot_width child tag len)0 16+string_width vlen vf+9<dimword 64 /\
memory s(node+n2w 160)%w=panSem.Word value /\memory s(node+n2w 168)%w=panSem.Word vlen /\
memaddrs s(node+n2w 160)%w /\memaddrs s(node+n2w 168)%w /\first_at s value vlen vf /\
(forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->w2n a+8<=w2n hp) /\
w2n vlen+9<dimword 64 /\~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(forall i,i<16 ->ordinaryDomain(slot_address node i)) /\
(forall i,i<16 ->memory s(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->memory s(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->memory s(child i+n2w 16)%w=panSem.Word(len i)))) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w).
Theorem branch_finish_links {F} (s t:state 64 F) sp fr rest node:mapped s ->
packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->finish_branch_data s fr node ->
evaluate(fill_finish_call,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map (_ & Low & Top & Links) Nd (hp & fp & scratch & st & pad & child & tag & len & value & vlen & vf &
P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 &
Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash) Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
rewrite(proj1 Map) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ finish_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "fr")fr /\has_word entry(strlit "node")node) by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval entry _ _ _ (proj2 Keys)).
cbn [ValWord mem_load mem_load_f];change(memaddrs entry) with(memaddrs s);change(memory entry) with(memory s);
destruct(classical_dec _) as [Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
destruct(finish_branch_frame entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret
Map P Ord StG Pg (proj2 Keys)(proj1 Keys) Tag Initial Small (Field 160 value Ptr Pm)(Field 168 vlen Len Lm) First
ltac:(intros m H a Source;apply H;right;left;exact Source)
(saved_branch_outside _ _ _ _ _ _ _ Below) ltac:(intros a _;reflexivity) Size C8 C16 Table
(saved_branch_reads _ _ _ _ _ _ _ Reads) As Ap Rs Rp St Pad Hash Run) as (_ & _ & _ & _ & Saved).
intros a InA;apply Saved;right;right;pose proof(member_above_scratch _ _ _ Links a InA);change(w2n heap_limit) with scratchStart;lia.
Qed.
End Qz44e.

Module Qz44f.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz43a Qz442 Qz41b Qz41a Qz3f0 Qz3f4 Qzf5 Qz3aa.
Import Qz44e Qz44d Qz41c Qz44c Qz3e0.
Definition slot_at (m:word_heap) node i:=theWord(m(slot_address node i)).
Definition tag_at (m:word_heap) node i:=theWord(m(slot_at m node i)).
Definition length_at (m:word_heap) node i:=theWord(m(slot_at m node i+n2w 16)%w).
Lemma prefix_ref_ceiling child tag len k:slot_prefix(slot_width child tag len)0 k<=33*N.of_nat k.
Proof. induction k;[reflexivity|cbn [slot_prefix];rewrite Nat2N.inj_succ;assert(W:slot_width child tag len(N.of_nat k)<=33) by apply ref_width_ceiling;lia]. Qed.
Lemma first_at_from_domain {F} (s:state 64 F) value vlen:
((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) ->exists vf,first_at s value vlen vf.
Proof.
intros D;unfold first_at;destruct((n2w 0<+vlen)%w) eqn:Pos;[|exists(n2w 0);reflexivity].
cbn [eval ValWord];unfold mem_load_byte;destruct(memory s(byte_align value));destruct(classical_dec _) as [Yes|No];[eexists;reflexivity|exfalso;apply No,D;reflexivity].
Qed.
Definition branch_input {F} (s:state 64 F) (node hp st pad:word64):=
let m:=memory s in let child:=slot_at m node in let tag:=tag_at m node in let len:=length_at m node in
let value:=theWord(m(node+n2w 160)%w) in let vlen:=theWord(m(node+n2w 168)%w) in
let frame:=saved_branch_cells m node child tag value vlen in
m node=panSem.Word(n2w 3) /\memaddrs s(node+n2w 160)%w /\memaddrs s(node+n2w 168)%w /\
((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) /\w2n vlen<=heapEnd /\
(forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->w2n a+8<=w2n hp) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(forall i,i<16 ->ordinaryDomain(slot_address node i)) /\aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w).
Theorem branch_cells_give_finish {F} (s:state 64 F) fr node hp fp sp st pad:
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->branch_input s node hp st pad ->finish_branch_data s fr node.
Proof.
intros P O Sg Pg Pay;unfold branch_input.
set(m:=memory s);set(child:=slot_at m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros (Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash).
destruct(first_at_from_domain s value vlen D) as (vf & First).
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[exact Kind|split;[exact Pay|]]]]]].
pose proof(prefix_ref_ceiling child tag len 16) as Ref;change(branch_offset(slot_width child tag len)0 16<=528) in Ref.
pose proof(width_room vlen vf) as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64) with 18446744073709551616;lia|split;[apply identify_word|split;[apply identify_word|split;[exact DV|split;[exact DL|split;[exact First|split;[exact Below|]]]]]]].
split;[change(dimword 64) with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros;split;[apply identify_word|intros;split;[apply identify_word|intros;apply identify_word]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End Qz44f.

Module Qz450.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz43a Qz442 Qz41b Qz41a Qz3f0 Qz3f4 Qzf5 Qz3aa.
Import Qz44e Qz44d Qz41c Qz44c Qz3e0.
Import Qz44f.
Theorem branch_finish_from_snapshot {F} (s t:state 64 F) fr node hp fp sp st pad:
arena_pointers t hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals t)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals t)(strlit "keccak_pad")=Some(ValWord pad) ->
memory t(fr+n2w 40)%w=panSem.Word(n2w 0) ->memory t node=memory s node ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
branch_input s node hp st pad ->finish_branch_data t fr node.
Proof.
intros P O Sg Pg Pay Node Dom BE Same;unfold branch_input.
set(m:=memory s);set(child:=slot_at m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros (Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash).
destruct(first_at_from_domain s value vlen D) as (vf & First).
assert(Keep:forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->memory t a=m a) by(intros a H;exact(Same a(Below a H))).
assert(V:memory t(node+n2w 160)%w=panSem.Word value).
{ rewrite Keep by(right;left;cbn;auto);apply identify_word. }
assert(L:memory t(node+n2w 168)%w=panSem.Word vlen).
{ rewrite Keep by(right;left;cbn;auto);apply identify_word. }
assert(Fir:first_at t value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s t _ _ _ Dom BE);[apply Keep;right;right;auto|exact First]. }
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[rewrite Node;exact Kind|split;[exact Pay|]]]]]].
pose proof(prefix_ref_ceiling child tag len 16) as Ref;change(branch_offset(slot_width child tag len)0 16<=528) in Ref.
pose proof(width_room vlen vf) as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64) with 18446744073709551616;lia|split;[exact V|split;[exact L|split;[rewrite Dom;exact DV|split;[rewrite Dom;exact DL|split;[exact Fir|split;[exact Below|]]]]]]].
split;[change(dimword 64) with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros i I;assert(K:forall a,a=slot_address node i \/child i<>n2w 0 /\(a=child i \/tag i<>n2w 0 /\a=(child i+n2w 16)%w) ->memory t a=m a).
{ intros;apply Keep;left;exists i;auto. }
split;[rewrite K by auto;apply identify_word|intros N;split;[rewrite K by auto;apply identify_word|intros Tg;rewrite K by auto 6;apply identify_word]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End Qz450.

Module Qz451.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz43a Qz442 Qz41b Qz41a Qz3f0 Qz3f4 Qzf5 Qz3aa.
Import Qz44e Qz44d Qz41c Qz3e0.
Import Qz44f.
Import Qz450 Qz44c.
Theorem begin_installs_branch_data {F} (s t:state 64 F) fr node hp fp sp st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "fr")fr ->eval s begin_tag=Some(ValWord(n2w 3)) ->w2n node+8<=w2n hp ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->branch_input s node hp st pad ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->finish_branch_data t fr node.
Proof.
intros M P Ord St Pad Fr Tag Head Low High Input Run;destruct(initialize_branch_frame s t fr ret Fr Tag Run) as (Pay & Away).
pose proof(branch_begin_globals s t ret (proj1 M) Tag Run) as G.
pose proof(evaluate_invariants _ _ _ _ Run) as (D & _ & BE & _).
assert(End:w2n fr+48<=dimword 64) by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below;apply Away;intro E;apply(f_equal w2n) in E;rewrite frame_slot_offset in E by lia;destruct Ord as (_ & Hi & _);lia. }
exact(branch_finish_from_snapshot s t fr node hp fp sp st pad ltac:(unfold arena_pointers;rewrite G;exact P) Ord ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) Pay (Old node Head) D BE Old Input).
Qed.
End Qz451.

Module Qz452.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz41a Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Definition finish_data {F} (s:state 64 F) fr node:=finish_leaf_data s fr node \/finish_extension_data s fr node \/finish_branch_data s fr node.
Definition begin_input {F} (s:state 64 F) node hp:=
leaf_input s hp node \/exists st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
(extension_input s node hp st pad \/(w2n node+8<=w2n hp /\branch_input s node hp st pad)).
Theorem begin_establishes_finish_data {F} (s t:state 64 F) fr node hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->begin_input s node hp ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->finish_data t fr node.
Proof.
intros M P O Fr Node Low Room Input Run.
assert(Tag:forall kind,memory s node=panSem.Word kind ->eval s begin_tag=Some(ValWord kind)).
{ intros kind H;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & Read & _).
assert(V:v=ValWord kind) by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact H|exact Read]);exact(eq_trans Read(f_equal Some V)). }
destruct Input as [(value & vlen & vf & K & Before & Ptr & Len & Pd & Ld & First & Sep & Bound)|(st & pad & St & Pad & [Ext|[Below Branch]])].
- left;exact(begin_installs_leaf_data s t fr node hp fp sp value vlen vf ret M P O Fr Node (Tag _ K) K Before Low Room Ptr Len Pd Ld First Sep Bound Run).
- right;left;apply(begin_installs_extension_data s t fr node hp fp sp st pad ret M P O St Pad Fr Node);try assumption.
apply Tag;destruct Ext as (child & tag & len & K & _);exact K.
- right;right;exact(begin_installs_branch_data s t fr node hp fp sp st pad ret M P O St Pad Fr (Tag _ (proj1 Branch)) Below Low Room Branch Run).
Qed.
Theorem begin_call_installs {F} (s t:state 64 F) fr_expr node_expr fr node hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->eval s fr_expr=Some(ValWord fr) ->eval s node_expr=Some(ValWord node) ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->begin_input s node hp ->
evaluate(panLang.Call(Some(None,None))(strlit "_node_rlp_begin")[fr_expr;node_expr],s)=(None,t) ->finish_data t fr node.
Proof.
intros M P O Fr Node Low Room Input E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & rt & ret & z & A & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in A;rewrite Fr,Node in A;injection A as <-.
rewrite(proj1 M) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ begin_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "fr")fr /\has_word entry(strlit "node")node) by(split;reflexivity).
exact(begin_establishes_finish_data entry z fr node hp fp sp ret M P O (proj1 Keys)(proj2 Keys) Low Room Input Run).
Qed.
End Qz452.

Module Qz453.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz43a Qz442 Qz41b Qz41a Qz3f0 Qz3f4 Qzf5 Qz3aa.
Import Qz44e Qz44d Qz41c Qz44c Qz3e0.
Import Qz44f.
Record same_branch_slots (m m':word_heap) node:Prop:={
same_slot:forall i,i<16 ->slot_at m' node i=slot_at m node i;
same_tag:forall i,i<16 ->slot_at m node i<>n2w 0 ->tag_at m' node i=tag_at m node i;
same_length:forall i,i<16 ->slot_at m node i<>n2w 0 ->tag_at m node i<>n2w 0 ->length_at m' node i=length_at m node i
}.
Lemma preserved_branch_slots m m' node:
(forall a,branch_metadata node(slot_at m node)(tag_at m node)a ->m' a=m a) ->same_branch_slots m m' node.
Proof.
intros Keep;assert(Ptr:forall i,i<16 ->slot_at m' node i=slot_at m node i).
{ intros i I;unfold slot_at;rewrite Keep;[reflexivity|exists i;auto]. }
constructor;[exact Ptr| |].
- intros i I N;unfold tag_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 6].
- intros i I N T;unfold length_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 7].
Qed.
Lemma same_metadata m m' node:same_branch_slots m m' node ->forall a,
branch_metadata node(slot_at m' node)(tag_at m' node)a <->branch_metadata node(slot_at m node)(tag_at m node)a.
Proof.
intros [P T L] a;split;intros (i & I & [Slot|(N & [Self|(Tag & Cell)])]);exists i;split;try exact I;try(left;exact Slot).
- rewrite P in N,Self by exact I;auto.
- rewrite P in N,Cell by exact I;rewrite T in Tag by assumption;auto 6.
- rewrite P by exact I;auto.
- rewrite P by exact I;rewrite T by assumption;auto 6.
Qed.
Lemma same_reference_needs_digest m m' node i:same_branch_slots m m' node ->i<16 ->
needs_digest(slot_at m' node i)(tag_at m' node i)(length_at m' node i) ->
needs_digest(slot_at m node i)(tag_at m node i)(length_at m node i) /\length_at m' node i=length_at m node i.
Proof.
intros [P T L] I (NZ & Tag & Long);rewrite P in NZ by exact I;rewrite T in Tag by assumption.
rewrite L in Long by assumption;split;[exact(conj NZ(conj Tag Long))|apply L;assumption].
Qed.
End Qz453.

Module Qz454.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz43a Qz442 Qz41b Qz41a Qz3f0 Qz3f4 Qzf5 Qz3aa.
Import Qz44e Qz44d Qz41c Qz44c Qz3e0.
Import Qz44f.
Import Qz453.
Theorem branch_input_frame {F} (s t:state 64 F) node hp next st pad:
branch_input s node hp st pad ->memaddrs t=memaddrs s ->w2n hp<=w2n next ->memory t node=memory s node ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->branch_input t node next st pad.
Proof.
unfold branch_input;set(m:=memory s);set(other:=memory t).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros (Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash) Dom Rise Tag Same.
assert(Keep:forall a,branch_metadata node(slot_at m node)(tag_at m node)a \/branch_value_sources node value vlen a ->other a=m a) by(intros a Src;apply Same,Below;exact Src).
assert(E160:other(node+n2w 160)%w=m(node+n2w 160)%w) by(apply Keep;right;left;cbn;auto).
assert(E168:other(node+n2w 168)%w=m(node+n2w 168)%w) by(apply Keep;right;left;cbn;auto).
rewrite E160,E168;fold value vlen;rewrite Dom;change(memory t node=memory s node) in Tag;change(other node=m node) in Tag;rewrite Tag.
assert(Slots:same_branch_slots m other node) by(apply preserved_branch_slots;intros a H;apply Keep;auto).
assert(H:forall a,cells(saved_branch_cells other node(slot_at other node)(tag_at other node)value vlen)a ->
cells(saved_branch_cells m node(slot_at m node)(tag_at m node)value vlen)a).
{ intros a [Meta|[V|High]];[left;exact(proj1(same_metadata m other node Slots a)Meta)|right;auto|right;auto]. }
split;[exact Kind|split;[exact DV|split;[exact DL|split;[exact D|split;[exact Bound|split]]]]].
- intros a [Meta|V];[pose proof(Below a(or_introl(proj1(same_metadata m other node Slots a)Meta)))|pose proof(Below a(or_intror V))];lia.
- split;[intros Live;apply C8,H,Live|split;[intros Live;apply C16,H,Live|split;[exact Table|]]].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[intros a A;apply St,H,A|split;[intros a A;apply Pad,H,A|]]]]]].
intros i I Need;destruct(same_reference_needs_digest m other node i Slots I Need) as (Old & L).
rewrite(same_slot _ _ _ Slots i I),L;destruct(Hash i I Old) as (Ptr & Safe & Sep);split;[exact Ptr|split;[exact Safe|intros A;apply Sep,H,A]].
Qed.
End Qz454.

Module Qz455.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz41a Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz452 Qz454.
Lemma extension_input_frame {F} (s t:state 64 F) node hp st pad:extension_input s node hp st pad ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->extension_input t node hp st pad.
Proof.
intros(child & tag & len & K & Bounds & Ptr & Dom & Tag & Len & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16) D Same.
assert(Keep:forall a,extension_cells node child a ->memory t a=memory s a) by(intros a H;apply Same,Below;exact H).
exists child,tag,len;rewrite Same by lia;split;[exact K|split;[exact Bounds|]].
split;[rewrite Keep by(unfold extension_cells;cbn;auto);exact Ptr|split;[rewrite D;exact Dom|split;[rewrite Keep by(unfold extension_cells;cbn;auto);exact Tag|split;[rewrite Keep by(unfold extension_cells;cbn;auto);exact Len|]]]].
exact(conj Below(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad(conj Digest(conj C8 C16))))))))).
Qed.
Theorem begin_input_frame {F} (s t:state 64 F) node hp:begin_input s node hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->begin_input t node hp.
Proof.
intros [Leaf|(st & pad & S & P & [Ext|[Lo Br]])] D BE G Same.
- left;exact(leaf_input_frame s t hp node D BE Same Leaf).
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|left;exact(extension_input_frame s t node hp st pad Ext D Same)]].
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|right;split;[exact Lo|exact(branch_input_frame s t node hp hp st pad Br D (N.le_refl _) (Same node Lo) Same)]]].
Qed.
End Qz455.

Module Qz456.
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
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz41a Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz3f5.
Import Qz452 Qz455.
Import Qz2e9 Qz9a Qz99 Qz25d.
Theorem scratch_frame_call {F} (s t:state 64 F) hp fp sp pc ls rt value:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
lookup_code guest_table(strlit "scratch_alloc")[ValWord(n2w 48)]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),t) ->
let q:=scratch_base(n2w 48)sp in value=ValWord q /\arena_pointers t hp fp q /\ordered_arenas hp fp q /\
w2n q+48<=w2n sp /\memory t=memory s /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros M P O L Run q;destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L) as (n & [= <-] & Arg & ->).
assert(A:guest_arenas(set_locals ls(dec_clock s))) by(exists hp,fp,sp;exact(conj P O)).
destruct(scratch_preserves_arenas (set_locals ls(dec_clock s)) t (n2w 48) value A (proj1 M) Arg Run) as (hh & ff & ss & P2 & O2).
destruct(scratch_sized_return (n2w 48) (set_locals ls(dec_clock s)) t value (proj1 M) Arg Run) as (p & f & Sp & Fp & Above & Room & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in Sp;rewrite(proj2(proj2 P)) in Sp;injection Sp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord f)) in Fp;rewrite(proj1(proj2 P)) in Fp;injection Fp as <-.
change(globals t=globals s |+ (strlit "scratch_ptr",ValWord q)) in G.
assert(Pt:arena_pointers t hp fp q).
{ unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;destruct P as (H & Fp & Sp);auto. }
destruct P2 as (H & Fp & Sp);rewrite(proj1 Pt) in H;injection H as <-;rewrite(proj1(proj2 Pt)) in Fp;injection Fp as <-;rewrite(proj2(proj2 Pt)) in Sp;injection Sp as <-.
destruct O as (_ & _ & _ & Order & _);exact(conj eq_refl(conj Pt(conj O2(conj(Room Order)(conj Mem G))))).
Qed.
End Qz456.

Module Qz457.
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
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import combin.
Definition field_address key off:exp 64:=Op Add [Var Local key;panLang.Const off].
Inductive field_source:=field_literal (w:word64)|field_local (key:decname).
Definition field_expr f:exp 64:=match f with field_literal w=>panLang.Const w|field_local k=>Var Local k end.
Definition field_value {F} (s:state 64 F) f:=match f with field_literal w=>Some(ValWord w)|field_local k=>FLOOKUP(locals s)k end.
Fixpoint constructor_tail key (fs:list(word64*field_source)):prog 64:=
match fs with []=>panLang.Return(Var Local key)|(off,f)::rest=>Seq(panLang.Store(field_address key off)(field_expr f))(constructor_tail key rest) end.
Fixpoint constructor_word {F} (s:state 64 F) base (fs:list(word64*field_source)) (addr:word64) (old:word_lab 64):option(word_lab 64):=
match fs with []=>Some old|(off,f)::rest=>match field_value s f with
|Some(Val v)=>constructor_word s base rest addr (if decide(addr=(base+off)%w) then v else old)
|_=>None end end.
Lemma constructor_word_locals {F} (s t:state 64 F) base fs addr old:locals s=locals t ->
constructor_word s base fs addr old=constructor_word t base fs addr old.
Proof. intros L;induction fs as [|[off f] rest IH] in old|-*;[reflexivity|].
cbn [constructor_word];assert(E:field_value s f=field_value t f) by(destruct f;cbn [field_value];congruence).
rewrite E;destruct(field_value t f) as [[]|];auto. Qed.
Lemma constructor_word_sound {F} key fs (s t:state 64 F) base ret:
has_word s key base -> (forall off f,In (off,f) fs ->exists v,field_value s f=Some(Val v)) ->
evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->
forall a,constructor_word s base fs a(memory s a)=Some(memory t a).
Proof.
induction fs as [|[off f] rest IH] in s|-*;intros W Values Run a.
- cbn [constructor_tail] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite W in Run;destruct (_<=?_);[now injection Run as _ <-|discriminate].
- destruct(Values off f (or_introl eq_refl)) as (v & V).
change(evaluate(Seq(panLang.Store(field_address key off)(field_expr f))(constructor_tail key rest),s)=(Some(panSem.Return ret),t)) in Run.
assert(A:eval s(field_address key off)=Some(ValWord(base+off)%w)) by(exact(increment_eval s key base off W)).
assert(B:eval s(field_expr f)=Some(Val v)) by(destruct f;exact V).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _)) in Run;cbn [evaluate_body] in Run;rewrite A,B in Run;cbn [ValWord flatten mem_stores] in Run.
unfold mem_store in Run;destruct(classical_dec _) as [Valid|];[|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(u:=st) in Run end.
cbn [constructor_word];rewrite V;rewrite(constructor_word_locals s u base rest a _ eq_refl).
assert(Update:memory u a=(if decide(a=(base+off)%w) then v else memory s a)) by(unfold u;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;repeat destruct(decide _);congruence).
rewrite <-Update;eapply IH;[exact W|intros i g Member;apply(Values i g);right;exact Member|exact Run].
Qed.
End Qz457.

Module Qz458.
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
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import combin.
Import Qz457.
Theorem stored_fields_in_domain {F} key fs (s t:state 64 F) base ret:
has_word s key base ->(forall off f,In(off,f) fs ->exists v,field_value s f=Some(Val v)) ->
evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->
forall off f,In(off,f) fs ->memaddrs s(base+off)%w.
Proof.
induction fs as [|[i g] rest IH] in s|-*;intros W Values Run off f Member;[contradiction|].
destruct(Values i g(or_introl eq_refl)) as (v & V).
assert(A:eval s(field_address key i)=Some(ValWord(base+i)%w)) by(exact(increment_eval s key base i W)).
assert(B:eval s(field_expr g)=Some(Val v)) by(destruct g;exact V).
change(evaluate(Seq(panLang.Store(field_address key i)(field_expr g))(constructor_tail key rest),s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _)) in Run;cbn [evaluate_body] in Run;rewrite A,B in Run;cbn [ValWord flatten mem_stores] in Run.
unfold mem_store in Run;destruct(classical_dec _) as [Valid|];[|discriminate].
destruct Member as [Pair|Member];[injection Pair as <- <-;exact Valid|].
lazymatch type of Run with evaluate(_,?st)=_=>exact(IH st W (fun j h Inside=>Values j h(or_intror Inside)) Run off f Member) end.
Qed.
End Qz458.

Module Qz459.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz248 Qz1d0 Qzf Qzd Qz1e Qzaf Qzed Qz1dd.
Lemma reach_first {F} p (s:state 64 F) q u:reached p s q u ->
(p=q /\ s=u) \/ exists a t,child_run p s a t /\ reached a t q u.
Proof.
induction 1;[left;auto|right;destruct IHreached as [(-> & ->)|(a & t & A & Tail)]].
- exists q,u;split;[assumption|constructor].
- exists a,t;split;[exact A|eapply reached_child;eassumption].
Qed.

Definition initializer_safe {F} (p:prog 64) (s:state 64 F):=
forall u,reached p s (function_body guestFn_state_init) u ->guest_arenas u.
Definition arena_path {F} p:=forall s:state 64 F,mapped s ->guest_arenas s ->initializer_safe p s.
Definition excluded:=excludes_site state_init_mark outside_state_init.
Lemma excluded_safe {F} p (s:state 64 F):code s=guest_table ->excluded p=true ->initializer_safe p s.
Proof.
intros C E u R;pose proof(excluded_reach _ _ state_init_exclusions _ _ _ _ C E R) as Off;discriminate Off.
Qed.
Lemma safe_children {F} p (s:state 64 F):state_init_mark p=false ->
(forall q u,child_run p s q u ->initializer_safe q u) ->initializer_safe p s.
Proof.
intros Off Step u R;destruct(reach_first _ _ _ _ R) as [(-> & ->)|(a & b & A & B)].
- discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma arena_path_skip {F} p:excluded p=true ->@arena_path F p.
Proof. intros Q s M _;apply excluded_safe;[exact(proj1 M)|exact Q]. Qed.
Lemma arena_path_decl {F} k sh e p:@arena_path F p ->@arena_path F (Dec k sh e p).
Proof.
intros Path s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma arena_path_seq {F} a b:state_init_mark(Seq a b)=false ->
@arena_path F a -> @arena_path F b ->
(forall s t:state 64 F,mapped s ->guest_arenas s ->evaluate(a,s)=(None,t) ->guest_arenas t) ->
@arena_path F (Seq a b).
Proof.
intros Off L R Keep s M A;apply safe_children;[exact Off|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply mapped_preserved;eassumption|eapply Keep;eassumption].
Qed.
Lemma excluded_call {F} (s:state 64 F) f args pc ls rt:code s=guest_table ->
outside_state_init f=true ->entry_call s f args pc ls rt ->initializer_safe pc (set_locals ls(dec_clock s)).
Proof.
intros C Filt E;apply excluded_safe;[exact C|exact(excluded_body _ _ state_init_exclusions _ _ _ _ _ _ C E Filt)].
Qed.
Lemma arena_path_bind {F} k sh f args p:outside_state_init f=true ->
@arena_call_effect F f -> @arena_path F p ->@arena_path F (DecCall k sh f args p).
Proof.
intros Off Keep Path s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- eapply excluded_call;[exact(proj1 M)|exact Off|eassumption].
- match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & Cl);rewrite(proj1 M) in L end.
apply Path.
+ match goal with E:evaluate(_,?entry)=_ |- _=>exact(mapped_preserved _ entry _ _ E M) end.
+
match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L (dec_clock s) z v M A E) end.
Qed.
End Qz459.

Module Qz45a.
Import Base Classical.
Import string.
Import mlstring.
Import Qzed Qz1f1.

Definition entry_routines := map strlit [
"sha256_init";"keccak_init";"ssz_init";"keccak_f1600";
"keccak_absorb_block";"memcpy";"memzero";"keccak256";
"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";
"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";
"blake2_init";"header_init";"heap_mark";"st_be32";
"bswap64";"st_be64";"addr_from_words";"fork_init";
"ssz_fail";"ssz_split_var_list";"decode_bytes_list";"ssz_check_offsets";
"udivmod";"ssz_fixed_list_count";"decode_payload";"decode_requests";
"decode_stateless_input";"input_blob";"host_input_byte";"host_input_le32";
"precheck_host_ssz_header";"decode_host_input";"ceil_log2";"max";
"sha256_pair";"st_le32";"st_le64";"mix_in_length";
"pack_bytes";"htr_u64_at"].
Definition entry_arenas := fold_left add_arena_routine entry_routines arena_primitives.
Lemma entry_arena_checked {F} : @arena_env F entry_arenas.
Proof. exact (@fold_arena_env F _ _ (@primitive_arena_env F)). Qed.
End Qz45a.

Module Qz45b.
Import Base Classical.
Import string.
Import mlstring.
Import Qzed Qz45a Qz1f0.
Definition checkpoint_routines := map strlit ["evm_init";"merkleize";"htr_bytes_list";"htr_bytes_vector";"merkleize_progressive";"htr_plist_chunks";"htr_pbytes";"htr_pcontainer";"htr_withdrawal";"htr_payload";"htr_bdep";"htr_bexit";"htr_cons";"htr_deposit";"htr_wdreq";"htr_request_list";"htr_requests";"htr_new_payload_request"].
Definition checkpoint_env := fold_left add_marked_routine checkpoint_routines entry_arenas.
Lemma checkpoint_env_sound {F} : @arena_env F checkpoint_env.
Proof. exact (@fold_marked_env F _ _ (@entry_arena_checked F)). Qed.

Lemma checkpoint_members : forallb checkpoint_env checkpoint_routines=true.
Proof. vm_compute;reflexivity. Qed.
End Qz45b.

Module Qz45c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz45b Qzed Qzaf Qzf Qzd Qz1e Qzc1 Qz12 Qze Qz14.

Definition first_initializer := panLang.Call (Some(None,None)) (strlit "mem_init") [] : prog 64.
Definition following_initializers := match startup_prefix with Seq _ tail=>tail | other=>other end.

Lemma init_lookup : FLOOKUP guest_table (strlit "mem_init")=Some([],(function_body guestFn_mem_init,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma first_initializer_arenas {F} (s t:state 64 F) : mapped s -> base_addr s=n2w sourceBase ->
evaluate(first_initializer,s)=(None,t) -> guest_arenas t.
Proof.
intros M Base E;unfold first_initializer in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;unfold lookup_code in E;rewrite init_lookup in E;destruct (_ && _)%bool;[|discriminate E].
destruct (N.eqb (clock s) 0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(function_body guestFn_mem_init,_)) as [[exit|] u] eqn:B;[destruct exit|];try discriminate.
destruct (negb _);[discriminate|injection E as <-].
match type of B with evaluate(_,?start)=_=>exact (init_arenas start _ _ Base B) end.
Qed.
End Qz45c.

Module Qz45d.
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
Definition after_keccak_init (f:funname):bool:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "keccak_init")).
Definition scratch_key_table key:=List.forallb(entry_ok key after_keccak_init)(functions guestAst).
Example checked_scratch_keys:scratch_key_table(strlit "keccak_st") && scratch_key_table(strlit "keccak_pad")=true.
Proof. vm_compute;reflexivity. Qed.

Definition after_sponge_startup:=match function_body guestFn_main with Seq _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Example checked_main_suffix:keeps_key(strlit "keccak_st") after_keccak_init after_sponge_startup &&
keeps_key(strlit "keccak_pad") after_keccak_init after_sponge_startup=true.
Proof. vm_compute;reflexivity. Qed.
Lemma runtime_layout {F} (s u:state 64 F) st pad frontier p:
code s=guest_table ->keccak_scratch_layout s st pad frontier ->reached after_sponge_startup s p u ->
keccak_scratch_layout u st pad frontier.
Proof.
intros C (S & P & Bounds) R.
destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys) as (Cs & Cp).
destruct(proj1(Bool.andb_true_iff _ _) checked_main_suffix) as (Qs & Qp).
pose proof(proj2(reached_keeps_key _ _ Cs after_sponge_startup s p u C Qs R)) as L.
pose proof(proj2(reached_keeps_key _ _ Cp after_sponge_startup s p u C Qp R)) as M.
unfold keccak_scratch_layout;rewrite L,M;auto.
Qed.
Definition sha_start:=discard "sha256_init"[].
Definition sponge_start:=discard "keccak_init"[].
Example main_scratch_prefix:function_body guestFn_main=Seq first_initializer(Seq sha_start(Seq sponge_start after_sponge_startup)).
Proof. reflexivity. Qed.
End Qz45d.

Module Qz45e.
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
Lemma mem_start_pointer {F} (s a:state 64 F):
code s=guest_table ->evaluate(first_initializer,s)=(None,a) ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord(base_addr s)).
Proof.
intros C E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C init_lookup L) as ->.
unfold function_body in B;cbn [guestFn_mem_init body] in B.
do 3 (rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B;
rewrite(evaluate_eqn(Assign _ _ _)) in B;cbn [evaluate_body eval] in B;
match type of B with context[if ?c then _ else _]=>destruct c end;[|discriminate B]).
rewrite evaluate_eqn in B;cbn [evaluate_body eval] in B;destruct(_<=?_) in B;[injection B as _ <-|discriminate B].
cbn [empty_locals set_kvar set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma sha_start_pointer {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(sha_start,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(heap_next (heap_next hp(n2w 64))(n2w 128))).
Proof.
intros C Hp Hi E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "sha256_init")=Some([],(function_body guestFn_sha256_init,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e) in * end.
destruct(returning_sequence(allocate_global_bytes(strlit "sha_st")64) _ entry z rv eq_refl B) as (a & A & E1).
destruct(returning_sequence(allocate_global_bytes(strlit "sha_pad")128) _ a z rv eq_refl E1) as (b & P & End).
destruct(allocate_global_layout entry a _ 64 hp C Hp Hi eq_refl A) as (_ & Hi1 & _ & G).
set(next:=heap_next hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next)) by (rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout a b _ 128 next (eq_trans(evaluate_code_invariant _ _ _ _ A) C) Ha Hi1 eq_refl P) as (_ & _ & _ & G2).
destruct(encoding_return b z (panLang.Const(n2w 0))(n2w 0) rv eq_refl End) as (-> & ->).
cbn [set_locals empty_locals globals];rewrite G2,!FLOOKUP_UPDATE;reflexivity.
Qed.
Definition sponge_state_address:word 64:=n2w 2701132160.
Definition sponge_pad_address:word 64:=n2w 2701132360.
Definition sponge_frontier:word 64:=n2w 2701132496.
Theorem fixed_runtime_scratch_layout {F} (s a b c:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(first_initializer,s)=(None,a) ->
evaluate(sha_start,a)=(None,b) ->evaluate(sponge_start,b)=(None,c) ->
forall p u,reached after_sponge_startup c p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mem Sha Sponge p u Path.
pose proof(mapped_preserved _ _ _ _ Mem M) as Ma.
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
pose proof(mem_start_pointer s a (proj1 M) Mem) as Hp;rewrite Base in Hp.
pose proof(sha_start_pointer a b _ (proj1 Ma) Hp ltac:(vm_compute;discriminate) Sha) as Hb.
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(ordinary_call_exit _ _ _ _ _ Sponge Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "keccak_init")=Some([],(function_body guestFn_keccak_init,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn L) as ->.
destruct(keccak_init_layout (set_locals ls(dec_clock b)) z _ rv (proj1 Mb) Hb ltac:(vm_compute;discriminate) B) as (Layout & Rest).
refine(runtime_layout _ _ _ _ _ _ (proj1 Mc) _ Path).
exact Layout.
Qed.
End Qz45e.

Module Qz45f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzed Qzaf Qzf Qzd Qz1e Qzc1 Qz12 Qze.

Import Qz14 Qz45b Qz13 Qzd2 Qz1f1.
Local Opaque guest_table evaluate.

Lemma decoded_arenas {F} (s t:state 64 F) : mapped s -> guest_arenas s ->
evaluate(input_call,s)=(None,t) -> guest_arenas t.
Proof.
intros M A E;unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- destruct (negb _);[discriminate|];destruct (is_valid_value _ _ _ _);[injection E as <-|discriminate].
exact (checkpoint_env_sound (strlit "decode_host_input") ltac:(vm_compute;reflexivity) _ _ _ _ L (dec_clock s) _ _ M A B).
- destruct (bool_decide _);[|discriminate];destruct (FLOOKUP _ _);[|discriminate];destruct (_ && _)%bool;[|discriminate].
exfalso;eapply (ends_path_sound decode_handler);[reflexivity|exact E].
Qed.


Lemma declaration_base {F} ds (s t:state 64 F) : evaluate_decls s ds=Some t -> base_addr t=base_addr s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context [match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
End Qz45f.
