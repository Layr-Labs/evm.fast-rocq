From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0006 ProofBatch0018 ProofBatch0007 ProofBatch0002 ProofBatch0012 ProofBatch0001 ProofBatch0021 ProofBatch0028 ProofBatch0025 ProofBatch0004 ProofBatch0014 ProofBatch0020 ProofBatch0009 ProofBatch0005 ProofBatch0029 ProofBatch0010 ProofBatch0008 ProofBatch0011 ProofBatch0030 ProofBatch0031 ProofBatch0032 ProofBatch0023 ProofBatch0027 ProofBatch0026 ProofBatch0024 ProofBatch0017.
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

Module Qz420.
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
Import Qz41c.
Import Qz41d Qz41e Qz41f Qz3ca.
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
End Qz420.

Module Qz421.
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
Import Qz105 Qz3b6 Qz3b7 Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import Qz3bb Qz3b9.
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
End Qz421.

Module Qz422.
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
Import Qz41c.
Import Qz41d Qz41e Qz41f Qz3ca.
Import Qz420 Qz421 Qz3f1 Qz3bb Qz3b9 Qz3b7.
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
End Qz422.

Module Qz423.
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
Import Qz412 Qz41a Qz3f3 Qz3f2 Qz3c8 Qz3cc Qz7a Qz37e.
Import Qz422.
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
End Qz423.

Module Qz424.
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
Import Qz3e4 Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qzca Qza6 ProtectedGlobal.
Import Qz3e9 Qz3ec Qz3ed Qz3b8.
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
End Qz424.

Module Qz425.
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
Import Qz3e4 Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb Qz3b8.
Import Qz3ec Qz3ee Qz3f3.
Import Qz3fa Qz402 Qz407 Qz3fb Qz39b Qz3f4 Qz423 Qz424 Qz3ce Qz3f7.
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
End Qz425.

Module Qz426.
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
Import Qz412 Qz41a Qz3f3 Qz3f2 Qz3c8 Qz3cc Qz7a Qz37e.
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
End Qz426.

Module Qz427.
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
Import Qz412 Qz41a Qz3f3 Qz3f2 Qz3c8 Qz3cc Qz7a Qz37e.
Import Qz426 Qz425 Qz3f4 Qz424 Qz3b8.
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
End Qz427.

Module Qz428.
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
Import Qz412 Qz41a Qz3f3 Qz3f2 Qz3c8 Qz3cc Qz7a Qz37e.
Import Qz426 Qz425 Qz3f4 Qz424 Qz3b8.
Import Qz427.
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
End Qz428.

Module Qz429.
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
Import Qz412 Qz41a Qz3f3 Qz3f2 Qz3c8 Qz3cc Qz7a Qz37e.
Import Qz426 Qz425 Qz3f4 Qz3b8.
Import Qz427.
Import Qz428 Qz424.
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
End Qz429.

Module Qz42a.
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
End Qz42a.

Module Qz42b.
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
Import Qz412 Qz41a Qz3f3 Qz3f2 Qz3c8 Qz3cc Qz7a Qz37e.
Import Qz426 Qz425 Qz3f4 Qz424 Qz3b8.
Import Qz427.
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
End Qz42b.

Module Qz42c.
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
Import Qz412 Qz41a Qz3f3 Qz3f2 Qz3c8 Qz3cc Qz7a Qz37e.
Import Qz426 Qz425 Qz3f4 Qz424 Qz3b8.
Import Qz427.
Import Qz42b.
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
End Qz42c.

Module Qz42d.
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
Import Qz42a Qz42c.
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
End Qz42d.

Module Qz42e.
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
Import Qz3e4 Qz3b8 Qz3c5 Qz3c9 Qz3ec.
Import Qz3f7 Qz3cd.
Import Qz42a Qz42d.
Import Qz2f9 Qz4a Qz49 Qz2a8.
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
End Qz42e.

Module Qz42f.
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
End Qz42f.

Module Qz430.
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
Import combin.
Import Qz42f.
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
End Qz430.

Module Qz431.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2f4 Qz7e Qz5 Qz3 Qz17 Qz5f Qz72 Qz19d.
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
End Qz431.

Module Qz432.
Import Base Classical.
Import string.
Import mlstring.
Import Qz72 Qz1b0.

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
End Qz432.

Module Qz433.
Import Base Classical.
Import string.
Import mlstring.
Import Qz72 Qz432 Qz1af.
Definition checkpoint_routines := map strlit ["evm_init";"merkleize";"htr_bytes_list";"htr_bytes_vector";"merkleize_progressive";"htr_plist_chunks";"htr_pbytes";"htr_pcontainer";"htr_withdrawal";"htr_payload";"htr_bdep";"htr_bexit";"htr_cons";"htr_deposit";"htr_wdreq";"htr_request_list";"htr_requests";"htr_new_payload_request"].
Definition checkpoint_env := fold_left add_marked_routine checkpoint_routines entry_arenas.
Lemma checkpoint_env_sound {F} : @arena_env F checkpoint_env.
Proof. exact (@fold_marked_env F _ _ (@entry_arena_checked F)). Qed.

Lemma checkpoint_members : forallb checkpoint_env checkpoint_routines=true.
Proof. vm_compute;reflexivity. Qed.
End Qz433.

Module Qz434.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz433 Qz72 Qz5f Qz5 Qz3 Qz17 Qz71 Qz8 Qz4 Qza.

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
End Qz434.

Module Qz435.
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


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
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
End Qz435.

Module Qz436.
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


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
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
End Qz436.

Module Qz437.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz72 Qz5f Qz5 Qz3 Qz17 Qz71 Qz8 Qz4.

Import Qza Qz433 Qz9 Qza1 Qz1b0.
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
End Qz437.

Module Qz438.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2f4 Qz7e Qz5 Qz3 Qz17 Qz5f Qz72 Qz19d.
Import Qz431 Qz1b0 Qz19b Qz236.
Lemma path_last {F} a b:state_init_mark(Seq a b)=false ->@arena_path F a ->excluded b=true ->@arena_path F (Seq a b).
Proof.
intros Off Left Right s M A;apply safe_children;[exact Off|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply excluded_safe;[exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step))|exact Right].
Qed.
Lemma initializer_itself {F}:@arena_path F (function_body guestFn_state_init).
Proof.
intros s M A u R;destruct(reach_first _ _ _ _ R) as [(_ & ->)|(p & t & Step & Tail)];[exact A|].
assert(C:code t=guest_table) by (rewrite(reached_code _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step));exact(proj1 M)).
refine (excluded_safe p t C _ u Tail).
inversion Step;subst;vm_compute;reflexivity.
Qed.
Local Opaque guest_table evaluate function_body.
Lemma route_call {F} kind f args ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->@arena_path F body ->
(match kind with Some(_,Some(_,(_,h)))=>excluded h|_=>true end)=true ->
@arena_path F (panLang.Call kind f args).
Proof.
intros Decl Body Handler s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
apply Body;assumption.
- eapply excluded_safe;[rewrite(reached_code _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step));exact(proj1 M)|exact Handler].
Qed.
Local Transparent function_body.
Theorem attempt_initializer_path {F}:@arena_path F (function_body guestFn_run_attempt).
Proof.
unfold function_body;cbn [guestFn_run_attempt body].
repeat first [apply arena_path_decl
|eapply arena_path_bind;[reflexivity|first [apply headers_preserve_arenas|apply gas_limit_preserves_arenas|apply database_preserves_arenas]|]
|eapply path_last;[reflexivity| |vm_compute;reflexivity]
|eapply arena_path_seq;[reflexivity|apply arena_path_skip;vm_compute;reflexivity| |intros st fin M A E;eapply (arena_check_sound arena_primitives primitive_arena_env _ _ st fin None M A E Logic.I);reflexivity]
|eapply route_call;[exact(proj1 attempt_decls)|exact(@initializer_itself F)|reflexivity]].
Unshelve. all:reflexivity.
Qed.
End Qz438.

Module Qz439.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2f4 Qz7e Qz5 Qz3 Qz17 Qz5f Qz72 Qz19d.
Import Qz438 Qz431 Qz14.
Example attempt_unary:unary_decl "run_attempt" guestFn_run_attempt.
Proof. vm_compute;reflexivity. Qed.
Ltac wrapper_path fn decl path:=
unfold function_body;cbn [fn body];repeat apply arena_path_decl;
eapply path_last;[reflexivity| |reflexivity];
eapply route_call;[exact decl|exact path|reflexivity].
Theorem validation_initializer_path {F}:@arena_path F (function_body guestFn_verify_stateless_new_payload).
Proof.
destruct wrapper_declarations as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
assert(P1:@arena_path F (function_body guestFn_attempt_l1)) by (wrapper_path guestFn_attempt_l1 attempt_unary (@attempt_initializer_path F)).
assert(P2:@arena_path F (function_body guestFn_attempt_l2)) by (wrapper_path guestFn_attempt_l2 D1 P1).
assert(P3:@arena_path F (function_body guestFn_attempt_l3)) by (wrapper_path guestFn_attempt_l3 D2 P2).
assert(P4:@arena_path F (function_body guestFn_attempt_l4)) by (wrapper_path guestFn_attempt_l4 D3 P3).
assert(P5:@arena_path F (function_body guestFn_attempt_l5)) by (wrapper_path guestFn_attempt_l5 D4 P4).
assert(P6:@arena_path F (function_body guestFn_attempt_l6)) by (wrapper_path guestFn_attempt_l6 D5 P5).
assert(P7:@arena_path F (function_body guestFn_attempt_l7)) by (wrapper_path guestFn_attempt_l7 D6 P6).
wrapper_path guestFn_verify_stateless_new_payload D7 P7.
Qed.
End Qz439.

Module Qz43a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2f4 Qz7e Qz5 Qz3 Qz17 Qz5f Qz72 Qz19d.
Import Qz431 Qz1b0 Qz19b Qz236.
Import Parameters SourceSemantics.
Import Qz437 Qz438 Qz439 Qz14 Qz4 Qza Qz434 Qz433 Qz1d.
Local Opaque guest_table evaluate function_body.
Lemma route_bind_last {F} k sh f args p ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->@arena_path F body ->excluded p=true ->
@arena_path F (DecCall k sh f args p).
Proof.
intros Decl Body Tail s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
apply Body;assumption.
- exact(excluded_safe _ _ (path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step)) Tail).
Qed.
Definition after_mem_init:=match main_body with Seq _ b=>b|_=>Skip end.
Lemma main_after_memory_path {F}:@arena_path F after_mem_init.
Proof.
destruct wrapper_declarations as (_ & _ & _ & _ & _ & _ & _ & D).
unfold after_mem_init,main_body;cbn [guestFn_main body].
repeat first [apply arena_path_decl
|eapply route_bind_last;[exact D|exact(@validation_initializer_path F)|reflexivity]
|eapply arena_path_bind;[reflexivity|apply alloc_arena_call|]
|eapply arena_path_seq;[reflexivity|apply arena_path_skip;vm_compute;reflexivity| |first [apply decoded_arenas|intros st fin M A E;refine(arena_check_sound checkpoint_env checkpoint_env_sound _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Qed.
Lemma main_initialized_path {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->initializer_safe main_body s.
Proof.
intros M Base;change main_body with (Seq first_initializer after_mem_init);apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- apply excluded_safe;[exact(proj1 M)|reflexivity].
- apply main_after_memory_path;[eapply mapped_preserved;eassumption|eapply first_initializer_arenas;eassumption].
Qed.
Theorem source_initializer_path {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
initializer_safe Qz1d.entry_call s.
Proof.
intros M Base;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
exact(main_initialized_path (set_locals ls(dec_clock s)) M Base).
Qed.

Import panProps.
Import Qz22.
Local Transparent guest_table.
Local Opaque guestAst.
Lemma installed_initializer_arenas input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
forall st,reached Qz1d.entry_call (set_clock k s0)(function_body guestFn_state_init) st ->
guest_arenas st.
Proof.
intros D;apply(source_initializer_path (set_clock k s0)).
- split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)].
- exact(Qz437.declaration_base _ _ _ D).
Qed.
End Qz43a.

Module Qz43b.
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
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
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
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Let Valid p (s:state 64 F):=writes_other_heap p=true /\(lower<=clock s ->heap_in_range s).
Let Closed p:=excludes_site heap_observer writer_family p=true.
Lemma earlier_post p s q u:reached root start p s ->writes_other_heap p=true ->child_run p s q u ->
heap_post lower q u.
Proof.
intros Site Pure Edge;destruct(heap_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(heap_run_post root start lower Code Base Releases (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(reached_writer_post root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma ordinary_child p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->heap_in_range u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(earlier_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(earlier_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(earlier_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(earlier_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem reached_heap_observer:heap_in_range start ->writes_other_heap root=true ->
forall p s,reached root start p s ->heap_observer p=true ->lower<=clock s ->heap_in_range s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(ordinary_child _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body heap_observer writer_family observer_table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step heap_observer writer_family observer_table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach heap_observer writer_family observer_table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Reach.
End Qz43b.

Module Qz43c.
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


Definition init_only f:=bool_decide(f=strlit "mem_init").


Example post_init_marks:check_marks [] after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.
End Qz43c.

Module Qz43d.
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
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Theorem checked_heap_observer {F} root (start:state 64 F):code start=guest_table ->base_addr start=n2w sourceBase ->
heap_in_range start ->writes_other_heap root=true ->check_marks [] root=true ->
forall p s,reached root start p s ->heap_observer p=true ->heap_in_range s.
Proof.
intros C B Init Pure Checked;assert(Releases:releases_in_range_from root start 0).
{ apply(all_release_values_valid root start C Checked);intros lower Sites k sh tail s Visit Low.
exact(reached_heap_observer root start lower C B Sites Init Pure _ s Visit eq_refl Low). }
intros p s Path Mark;exact(reached_heap_observer root start 0 C B Releases Init Pure p s Path Mark (N.le_0_l _)).
Qed.
Import SourceSemantics.
Import Qz43c.
Example init_excludes_heap_observer:forallb(excluded_entry heap_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example post_init_heap_frame:writes_other_heap after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_observer_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
heap_observer p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach heap_observer init_only init_excludes_heap_observer first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
apply(checked_heap_observer after_mem_init a (eq_trans (evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base) (ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))) post_init_heap_frame post_init_marks p u More Mark) end.
Qed.
Local Transparent guest_table.
Local Opaque guestAst.


Theorem source_release_marks {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
releases_in_range_from Qz1d.entry_call s 0.
Proof.
intros M Base;apply(release_follows_capture Qz1d.entry_call s 0 (proj1 M) eq_refl).
intros k sh tail st Visit Earlier;exact(source_observer_heap s st (DecCall k sh(strlit "heap_mark")[] tail) M Base eq_refl Visit).
Qed.
End Qz43d.

Module Qz43e.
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
Import Qz31a Qz31b.
Section GlobalTransfer.
Context {F:Type}.
Variable keys:list mlstring.
Variable valid:fmap mlstring(panSem.v 64)->Prop.
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Definition global_post lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->valid(globals s) ->valid(globals t).
Definition global_child_posts lower p (s:state 64 F):=forall q u,child_run p s q u ->global_post lower q u.
Definition local_global_check p:=forall k,List.In k keys ->keeps_key k(fun _=>true)p=true.
Lemma valid_destination kind key v (s:state 64 F):(forall k,List.In k keys ->destination_ok k(Some(kind,key))=true) ->
valid(globals s) ->valid(globals(set_kvar kind key v s)).
Proof.
intros Safe;apply(agrees (globals s));intros k In;destruct kind;[reflexivity|].
specialize(Safe _ In);apply bool_decide_spec in Safe;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate.
Theorem global_call_post lower kind f args (s:state 64 F):
local_global_check(Call kind f args) ->global_child_posts lower (Call kind f args)s ->
global_post lower (Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (called_run kind _ _ _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
destruct kind as [[[[k key]|] h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|contradiction].
apply valid_destination;[|exact(Child I ltac:(destruct k;exact Lower) Range)].
intros x In;specialize(Q x In);change((true && (destination_ok x(Some(k,key)) && match h with Some(_,(_,b0))=>keeps_key x(fun _=>true)b0|None=>true end))%bool=true) in Q.
apply andb_true_iff in Q as [_ Q];apply andb_true_iff in Q;tauto.
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem global_binding_post lower key shape f args q (s:state 64 F):
global_child_posts lower (DecCall key shape f args q)s ->global_post lower (DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (bound_run key shape _ _ q _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as [res z] eqn:Tail;injection E as <- <-.
refine(Children _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T) _ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail) as Bound;change(clock z<=clock u) in Bound.
change(lower<=clock z) in Lower;lia.
Qed.
Lemma elementary_global_post lower p (s:state 64 F):code s=guest_table ->
(forall k,List.In k keys ->keeps_key k(fun _=>false)p=true) ->global_post lower p s.
Proof.
intros C Safe r t E _ _;apply agrees;intros k In;exact(run_keeps_key _ _ (no_callees_checked k) (p,s) C (Safe k In) _ _ E).
Qed.
Theorem global_step_post lower p (s:state 64 F):
code s=guest_table ->local_global_check p ->global_child_posts lower p s ->global_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_global_post;[exact C|intros k H;exact(Q k H)]|apply global_call_post;assumption|apply global_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End GlobalTransfer.
End Qz43e.

Module Qz43f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import Parameters.
Import Qz2f6 Qz2f9 Qz5f Qz31e Qz2f5 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate arena_functions guest_arenas release_mark_ok.
Definition resumes_caller {a} (r:option(panSem.result a)):=match r with
|Some(panSem.Return _)|Some(Exception _ _)=>True|_=>False end.
Theorem primitive_resume_arenas {F} f vs pc ls sh (s t:state 64 F) r:
List.In f arena_functions ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->code s=guest_table ->
base_addr s=n2w sourceBase ->guest_arenas s ->release_mark_ok f (set_locals ls s) ->
evaluate(pc,set_locals ls s)=(r,t) ->resumes_caller r ->guest_arenas t.
Proof.
intros In L C Base Arenas Marks Run Res;destruct r as [[| | | |val|tag x|ev]|];cbn [resumes_caller] in Res;try exact(False_rect _ Res).
- exact(@primitive_return_arenas F f vs pc ls sh s t val In L C Base Arenas Marks Run).
- unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(writer_exception_arenas (set_locals ls s)t f ps b rt tag x In D C Arenas Run).
Qed.
Definition locally_preserves_arenas p:=forall k,List.In k arena_fields ->keeps_key k (fun _=>true) p=true.


Lemma every_writer_listed:forallb (fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))arena_functions)(arena_writers k))arena_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reflected_membership (names keys:list mlstring) (writers:mlstring->list mlstring):
forallb (fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g)) names)(writers k))keys=true ->
forall k f,List.In k keys ->List.In f(writers k) ->List.In f names.
Proof.
intros T k f K W;apply forallb_forall with(x:=k) in T;[|exact K].
apply forallb_forall with(x:=f) in T;[|exact W].
apply existsb_exists in T as (g & In & Eq);apply bool_decide_spec in Eq;subst g;exact In.
Qed.
Lemma listed_writer k f:List.In k arena_fields ->List.In f(arena_writers k) ->List.In f arena_functions.
Proof. exact(reflected_membership arena_functions arena_fields arena_writers every_writer_listed k f). Qed.
Local Opaque arena_writers arena_fields.
Theorem guest_callee_arena_cases f ps p rt:
FLOOKUP guest_table f=Some(ps,(p,rt)) -> List.In f arena_functions \/ locally_preserves_arenas p.
Proof.
intros L;destruct(classic(List.In f arena_functions)) as [In|Outside];[left;exact In|right].
intros k K;destruct(direct_writer_or_keeps k f ps p rt L) as [W|OK];[exfalso;exact(Outside(listed_writer k f K W))|exact OK].
Qed.
End Qz43f.
