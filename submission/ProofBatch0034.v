From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0001 ProofBatch0022 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0030 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0032 ProofBatch0031 ProofBatch0033 ProofBatch0023 ProofBatch0028 ProofBatch0017 ProofBatch0025 ProofBatch0021.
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

Module QaTj.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import Qko QdG Qa1.
Import QVh QaRm Qlb Qk6 Qmd.
Theorem simple_reference_frame {F} (s t:state 64 F) child tag len dst ret:code s=guest_table ->
has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true ->w2n dst+33<=dimword 64 ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(ref_model child tag len) /\unchanged_around_bytes s t (w2n dst)(w2n(ref_model child tag len)).
Proof.
intros C Child Dst Tag Len Small Room Run;split;[exact(written_reference_model s t child tag len ret C Child Tag Len Run)|].
unfold ref_model;destruct(bool_decide(child=n2w 0)) eqn:Z.
- apply bool_decide_spec in Z;subst child;exact(proj2(empty_reference_footprint s t dst ret Child Dst Run)).
- cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl Run) as (w1 & G1 & R1) end.
rewrite(zero_guard_local _ _ _ _ Child G1),Z in R1;cbn [negb] in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl R1) as (w2 & G2 & R2) end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(zero_guard_field s _ child 0 tag w2 Child Tag0 G2) in R2.
unfold reference_word;destruct(bool_decide(tag=n2w 0)) eqn:Hash;cbn [negb] in R2.
+ exact(proj2(digest_reference_footprint s t dst (panLang.Load One(increment(strlit "child")(n2w 24))) ret C Dst Room R2)).
+ destruct Small as [Eq|[Eq|Inline]];[subst child;discriminate Z|subst tag;discriminate Hash|rewrite Inline].
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end.
apply mpt_fail_guard in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ch:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (got & ->);pose proof(finish_field_word saved _ child 16 len got Ch Len Read) as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Choice) as (w & G & Out) end.
assert(Keys:has_word entry(strlit "rl")len /\has_word entry(strlit "dst")dst).
{ unfold entry,saved,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
cbn [eval] in G;rewrite(proj1 Keys) in G;cbn [ValWord asm.word_cmp] in G;rewrite Inline in G;injection G as <-.
lazymatch type of Out with context[evaluate(Seq ?p (panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p (panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last)) in Out;
destruct(returning_sequence p _ _ _ _ eq_refl Out) as (z & Copy & Ret) end.
assert(L:eval entry(Var Local(strlit "rl"))=Some(ValWord(n2w(w2n len)))) by (rewrite n2w_w2n;exact(proj1 Keys)).
apply WORD_LO in Inline;change(w2n len<32) in Inline.
pose proof(QdG.copy_call_range entry z (Var Local(strlit "dst")) (Var Local(strlit "rp")) (Var Local(strlit "rl")) dst (w2n len)
C (proj2 Keys) L ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy) as Range.
rewrite evaluate_eqn in Ret;cbn [evaluate_body] in Ret;destruct(eval z _) as [rv|];[|discriminate];destruct(_<=?_) in Ret;[injection Ret as _ <-|discriminate].
exact Range.
Qed.
End QaTj.

Module QaTk.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko QVh Qlb.
Import QaSq QaRm.
Definition large_ref_output:=DecCall(strlit "h")One(strlit "node_hash_cached")[Var Local(strlit "child")]
(hash_reference_output(Var Local(strlit "h"))).
Theorem large_reference_frame {F} (s t:state 64 F) child dst hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
memory s(child+n2w 16)%w=panSem.Word(n2w n) ->memaddrs s(child+n2w 16)%w ->n+136<dimword 64 ->
evaluate(large_ref_output,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\forall frame,(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) ->~cells frame(child+n2w 24)%w ->
disjoint_cells(cells frame)(overlaps_bytes(w2n dst)33) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Ch Dst Room Cell Dom Size Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & v & z & fin & A & L & Hash & Write & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Ch in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash_cached")=Some([(strlit "node",One)],(function_body guestFn_node_hash_cached,One))) by(vm_compute;reflexivity).
rewrite(proj1 Map) in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (a & [= <-] & Arg & ->).
lazymatch type of Hash with evaluate(_,?st)=_=>set(entry:=st) in Hash end.
assert(Len:eval entry(leaf_field 16)=Some(ValWord(n2w n))).
{ unfold leaf_field;cbn [eval];rewrite(increment_eval entry _ _ (n2w 16) Arg).
cbn [ValWord mem_load mem_load_f];change(memaddrs entry) with(memaddrs s);change(memory entry) with(memory s);
destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
pose proof(evaluate_code_invariant _ _ _ _ Hash) as Cz.
destruct(cached_hash_frame entry z child hp st pad n v Map Hp Fit St Pad As Ap Rs Rp Arg Len Size Hash) as (h & -> & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(out:=st) in Write end.
assert(D:has_word out(strlit "dst")dst) by(unfold out,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dst).
destruct(digest_reference_footprint out fin dst (Var Local(strlit "h")) ret (eq_trans Cz(proj1 Map)) D Room Write) as (-> & Area).
split;[reflexivity|];intros frame Perm Sep Apart Own;exact(frame_byte_range out fin _ _ Area frame Apart (Keep frame Perm Sep Own)).
Qed.
End QaTk.

Module Qaqa.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Definition needs_digest (child tag len:word 64):=child<>n2w 0 /\tag<>n2w 0 /\(len<+n2w 32)%w=false.
Definition digest_area {F} (s:state 64 F) (child len:word 64) frame:=
exists hp st pad,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
memaddrs s(child+n2w 16)%w /\w2n len+136<dimword 64 /\(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) /\~cells frame(child+n2w 24)%w.
Theorem reference_frame {F} (s t:state 64 F) child tag len dst ret:
mapped s ->has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
w2n dst+33<=dimword 64 ->evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(ref_model child tag len) /\forall frame,
disjoint_cells(cells frame)(overlaps_bytes(w2n dst)(w2n(ref_model child tag len))) ->
(needs_digest child tag len ->digest_area s child len frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Child Dst Tag Len Room Run;pose proof(proj1 Map) as C.
split;[exact(written_reference_model s t child tag len ret C Child Tag Len Run)|].
intros frame Apart Writable Own;destruct(classical_dec(child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true)) as [Simple|Hard].
{ apply(frame_byte_range s t _ _ (proj2(simple_reference_frame s t child tag len dst ret C Child Dst Tag Len Simple Room Run)) frame Apart Own). }
assert(Z:bool_decide(child=n2w 0)=false) by(destruct(bool_decide(child=n2w 0)) eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(T:bool_decide(tag=n2w 0)=false) by(destruct(bool_decide(tag=n2w 0)) eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(Long:(len<+n2w 32)%w=false) by(destruct((len<+n2w 32)%w) eqn:B;[tauto|reflexivity]).
destruct(Writable ltac:(unfold needs_digest;tauto)) as (hp & st & pad & Hp & Fit & St & Pad & As & Ap & Rs & Rp & Dom & Size & Perm & Sep).
unfold ref_model,reference_word in Apart;rewrite Z,T,Long in Apart.
cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl Run) as (w1 & G1 & R1) end.
rewrite(zero_guard_local _ _ _ _ Child G1),Z in R1;cbn [negb] in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl R1) as (w2 & G2 & R2) end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(zero_guard_field s _ child 0 tag w2 Child Tag0 G2),T in R2;cbn [negb] in R2.
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end.
apply mpt_fail_guard in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ch:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (got & ->);pose proof(finish_field_word saved _ child 16 len got Ch Len Read) as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Choice) as (w & G & Out) end.
assert(Keys:has_word entry(strlit "rl")len /\has_word entry(strlit "dst")dst /\has_word entry(strlit "child")child).
{ unfold entry,saved,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (W & DstE & ChildE).
cbn [eval] in G;rewrite W in G;cbn [ValWord asm.word_cmp] in G;rewrite Long in G;injection G as <-.
change(evaluate(large_ref_output,entry)=(Some(panSem.Return ret),last)) in Out.
assert(Cell:memory entry(child+n2w 16)%w=panSem.Word(n2w(w2n len))) by(rewrite n2w_w2n;exact Len).
exact(proj2(large_reference_frame entry last child dst hp st pad (w2n len) ret Map Hp Fit St Pad As Ap Rs Rp
ChildE DstE Room Cell Dom Size Out) frame Perm Sep Apart Own).
Qed.
End Qaqa.

Module QauL.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Definition child_tag {F} (s:state 64 F) child:=theWord(memory s child).
Definition child_length {F} (s:state 64 F) child:=theWord(memory s(child+n2w 16)%w).
Definition reference_width {F} (s:state 64 F) child:=ref_model child(child_tag s child)(child_length s child).
Lemma identify_word (v:word_lab 64):v=panSem.Word(theWord v).
Proof. destruct v;reflexivity. Qed.

Theorem reference_binding {F} (s t:state 64 F) key child_expr dst_expr tail child dst:
mapped s ->eval s child_expr=Some(ValWord child) ->eval s dst_expr=Some(ValWord dst) ->w2n dst+33<=dimword 64 ->
evaluate(DecCall key One(strlit "node_write_ref")[child_expr;dst_expr]tail,s)=(None,t) ->
exists mid last,evaluate(tail,mid)=(None,last) /\t=leave_local s last key /\
locals mid=locals s |+ (key,ValWord(reference_width s child)) /\mapped mid /\
(guest_arenas s ->guest_arenas mid) /\
forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n dst)(w2n(reference_width s child))) ->
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory mid).
Proof.
intros M Ch Out Room E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & fin & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite Ch,Out in A;injection A as <-;rewrite(proj1 M) in L.
assert(Fn:FLOOKUP guest_table(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(function_body guestFn_node_write_ref,One))) by(vm_compute;reflexivity).
assert(Safe:guest_arenas s ->guest_arenas z).
{ intro H;exact(walk_helpers_sound (strlit "node_write_ref") ltac:(vm_compute;reflexivity) _ _ _ _ L (dec_clock s) z v M H Call). }
destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ Fn L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Keys:has_word entry(strlit "child")child /\has_word entry(strlit "dst")dst).
{ unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct(reference_frame entry z child (child_tag s child)(child_length s child) dst v M (proj1 Keys)(proj2 Keys)
(identify_word _) (identify_word _) Room Call) as (-> & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,fin end.
split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(mapped_preserved _ entry z _ Call M)|split;[exact Safe|exact Keep]]]]].
Qed.
End QauL.

Module QaXd.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Definition branch_child_expr:=match reference_write_step with DecCall _ _ _ (child::_) _=>child|_=>panLang.Const(n2w 0) end.
Definition after_branch_ref:=match reference_write_step with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Theorem branch_reference_advance {F} (s t:state 64 F) child buf off i:
mapped s ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->has_word s(strlit "j")(n2w i) ->
eval s branch_child_expr=Some(ValWord child) ->w2n buf+off+33<=dimword 64 ->
evaluate(reference_write_step,s)=(None,t) ->
let width:=w2n(reference_width s child) in
has_word t offset_key(n2w(off+width)) /\has_word t(strlit "j")(n2w(i+1)) /\(guest_arenas s ->guest_arenas t) /\
forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n buf+off)width) ->
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O J Ch Room E width.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off) by(apply frame_slot_offset;lia).
destruct(reference_binding s t (strlit "w4") branch_child_expr fill_cursor after_branch_ref
child (buf+n2w off)%w M Ch (cursor_value s buf off B O) ltac:(rewrite Pos;lia) E)
as (mid & last & Body & -> & L & _ & Safe & Keep).
destruct(seq_done _ _ _ _ Body) as (adv & Update & Inc).
assert(Keys:has_word mid offset_key(n2w off) /\has_word mid(strlit "w4")(n2w width) /\has_word mid(strlit "j")(n2w i)).
{ unfold has_word,width,offset_key;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
destruct Keys as (Om & W & Jm);pose proof(offset_add mid adv _ off width Om W Update) as New.
destruct(assignment_state _ _ _ _ Update) as (v & _ & ->).
lazymatch type of Inc with evaluate(?p,?st)=_=>set(cur:=st) in *;assert(Ju:has_word cur(strlit "j")(n2w i))
by(unfold cur,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Jm);
pose proof(counter_effect_sound(strlit "j") p 1 eq_refl cur _ Ju) as Adv;
rewrite Inc in Adv;cbn [effect_post] in Adv;rewrite word_add_n2w in Adv end.
destruct(assignment_state _ _ _ _ Inc) as (v2 & _ & ->).
split;[apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact New]|].
split;[apply leave_word;[discriminate|exact Adv]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End QaXd.

Module QaP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qag6.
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
End QaP.

Module QaYG.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Definition branch_slot_layout {F} frame floor st pad node buf (offset:N->N) :=
forall (s:state 64 F) i,i<16 ->mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s(strlit "j")(n2w i) ->
exists child,eval s branch_child_expr=Some(ValWord child) /\
offset(i+1)=offset i+w2n(reference_width s child) /\w2n buf+offset i+33<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n buf+offset i)(w2n(reference_width s child))) /\
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame).

Theorem all_branch_references {F} (s t:state 64 F) frame floor st pad node buf offset i:
@branch_slot_layout F frame floor st pad node buf offset ->mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->i<=16 ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s(strlit "j")(n2w i) ->
has_word s offset_key(n2w(offset i)) ->evaluate(reference_write_loop,s)=(None,t) ->
has_word t offset_key(n2w(offset 16)) /\guest_arenas t /\workspace_layout t floor st pad /\holds frame(memory t).
Proof.
remember(16-i) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Layout M Arena Work Own Bound N B J O Run;change(evaluate(While write_guard reference_write_step,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s write_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold write_guard,named;cbn [eval];rewrite J;cbn [ValWord asm.word_cmp].
destruct(i<?16) eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?i mod 18446744073709551616)=false /\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16) by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16) eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(reference_write_step,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound reference_write_step eq_refl _ _ _ Step) as Exit;destruct r;contradiction || discriminate Run. }
destruct(Layout (dec_clock s) i Small M Arena Work Own N B J) as (child & Ch & Eq & Room & Apart & Perm).
destruct(branch_reference_advance (dec_clock s) u child buf (offset i) i M B O J Ch Room Step) as (Ou & Ju & Au & Keep).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound (strlit "node") reference_write_step eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound (strlit "buf") reference_write_step eq_refl _ _ _ Step Logic.I);exact B).
rewrite <-Eq in Ou;exact(IH (16-(i+1)) ltac:(lia) u t (i+1) eq_refl Layout (mapped_preserved _ _ _ _ Step M)
(Au Arena) (reference_workspace_step (dec_clock s) u floor st pad M Work Step) (Keep frame Apart Perm Own) ltac:(lia) Nu Bu Ju Ou Run).
- apply N.ltb_ge in Active;assert(i=16) by lia;subst i;injection Run as <-;auto 5.
Qed.
End QaYG.

Module QpX.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Definition slot_address (node:word 64) i:=(node+n2w(32+i*8))%w.
Lemma branch_slot_read {F} (s:state 64 F) node i child:
has_word s(strlit "node")node ->has_word s(strlit "j")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s branch_child_expr=Some(ValWord child).
Proof.
intros N J D Cell.
set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "j");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(slot_address node i))).
{ unfold addr;cbn [eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some(ValWord child));cbn [eval];rewrite A.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
Definition slot_width (child tag len:N->word 64) i:=w2n(ref_model(child i)(tag i)(len i)).
Fixpoint slot_prefix (width:N->N)(base:N)(k:nat):N:=match k with
|O=>base|S j=>slot_prefix width base j+width(N.of_nat j) end.
Definition branch_offset width base i:=slot_prefix width base(N.to_nat i).
Lemma branch_offset_step width base i:branch_offset width base(i+1)=branch_offset width base i+width i.
Proof. unfold branch_offset;rewrite N.add_1_r,N2Nat.inj_succ;cbn [slot_prefix];rewrite N2Nat.id;reflexivity. Qed.

Definition branch_reads frame node (child tag len:N->word 64):=forall m,holds frame m ->forall i,i<16 ->
m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i))).
Lemma modeled_slot {F} (s:state 64 F) frame node child tag len i:
branch_reads frame node child tag len ->holds frame(memory s) ->i<16 ->
reference_width s(child i)=ref_model(child i)(tag i)(len i).
Proof.
intros R Own Small;destruct(R _ Own i Small) as (_ & Read).
unfold reference_width,ref_model;destruct(bool_decide(child i=n2w 0)) eqn:Empty;[reflexivity|].
assert(NZ:child i<>n2w 0) by(intro E;rewrite E in Empty;discriminate).
destruct(Read NZ) as (Tag & Len);unfold child_tag;rewrite Tag;cbn [theWord].
unfold reference_word;destruct(bool_decide(tag i=n2w 0)) eqn:Hash;[reflexivity|].
assert(T:tag i<>n2w 0) by(intro E;rewrite E in Hash;discriminate).
unfold child_length;rewrite(Len T);reflexivity.
Qed.
End QpX.

Module Qax2.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Definition outside_packet frame (buf:word64):=forall a,cells frame a ->w2n a+8<=w2n buf \/w2n heap_limit<=w2n a.
Theorem branch_layout_from_cells {F} frame floor st pad node buf base child tag len:
let width:=slot_width child tag len in let offset:=branch_offset width base in
w2n buf<=floor ->floor<=w2n heap_limit ->outside_packet frame buf ->
(forall i,i<16 ->w2n buf+offset i+width i<=floor) ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
@branch_slot_layout F frame floor st pad node buf offset.
Proof.
intros width offset Buf Floor Away Room Table Reads As Ap Rs Rp St Pad Hash s i Small Map Arena
((hp & Hp & Above & High) & StG & PadG) Own Node B J.
pose proof(modeled_slot s frame node child tag len i Reads Own Small) as Eq.
destruct(Reads _ Own i Small) as (Pointer & Fields).
exists(child i);split;[apply(branch_slot_read s node i _ Node J);[rewrite(proj2 Map);apply Table;exact Small|exact Pointer]|].
assert(W:w2n(reference_width s(child i))=width i) by(rewrite Eq;reflexivity).
assert(R:=Room i Small).
split;[rewrite W;apply branch_offset_step|split;[change(w2n heap_limit) with 2952790016 in Floor;change(dimword 64) with 18446744073709551616;lia|split]].
- rewrite W;intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;lia.
- intros(N & T & Long);destruct(Fields N) as (Tag & Len).
assert(Tg:child_tag s(child i)=tag i) by(unfold child_tag;rewrite Tag;reflexivity).
rewrite Tg in T;assert(Ln:child_length s(child i)=len i) by(unfold child_length;rewrite(Len T);reflexivity).
rewrite Ln in Long;destruct(Hash i Small (conj N(conj T Long))) as (D & Size & Sep).
exists hp,st,pad;rewrite Ln;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:try solve[intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;lia].
Qed.
End Qax2.

Module Qc9P.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qiw Qkh Qk6 Qmx QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Definition measure_child_expr:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma measure_slot_read {F} (s:state 64 F) node i child:
has_word s(strlit "node")node ->has_word s(strlit "i")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s measure_child_expr=Some(ValWord child).
Proof.
intros N J D Cell.
set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(slot_address node i))).
{ unfold addr;cbn [eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some(ValWord child));cbn [eval];rewrite A.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
Lemma measure_slot_step {F} (s t:state 64 F) i n child:code s=guest_table ->
has_word s(strlit "i")(n2w i) ->has_word s payload_key(n2w n) ->
eval s measure_child_expr=Some(ValWord child) ->evaluate(child_size_step,s)=(None,t) ->
has_word t(strlit "i")(n2w(i+1)) /\has_word t payload_key(n2w(n+w2n(reference_width s child))).
Proof.
intros C Id Len Child E;destruct(normal_bind _ _ _ _ _ _ _ E)
as (vs & b & ls & rt & val & z & u & A & L & Call & Run & ->).
change(extra.OPT_MMAP(eval s)[measure_child_expr]=Some vs) in A;cbn [extra.OPT_MMAP] in A;rewrite Child in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_ref_len")=Some([(strlit "child",One)],(function_body guestFn_node_ref_len,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (m & [= <-] & Key & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st) in Call end.
pose proof(measured_reference_model start z child (child_tag s child)(child_length s child) val C Key (identify_word _)(identify_word _) Call) as Ret.
change(val=ValWord(reference_width s child)) in Ret;rewrite Ret in Run.
set(k:=w2n(reference_width s child));assert(W:n2w k=reference_width s child) by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(sequence_normal _ _ _ _ Run) as (mid & Update & Inc).
assert(P:has_word entry payload_key(n2w n) /\has_word entry(strlit "rl2")(n2w k) /\has_word entry(strlit "i")(n2w i)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite W;auto. }
destruct P as (Nn & Mm & Ii);pose proof(payload_add entry mid _ n k Nn Mm Update) as Sum.
assert(Im:has_word mid(strlit "i")(n2w i)).
{ unfold has_word;lazymatch type of Update with evaluate(?p,_)=_=>rewrite(framed_sound(strlit "i") p eq_refl _ _ _ Update I) end;exact Ii. }
split.
- apply leave_word;[discriminate|].
lazymatch type of Inc with evaluate(?p,_)=_=>pose proof(counter_effect_sound(strlit "i") p 1 eq_refl mid _ Im) as Adv end;rewrite Inc in Adv;cbn [effect_post] in Adv;rewrite word_add_n2w in Adv;exact Adv.
- apply leave_word;[discriminate|].
unfold has_word;lazymatch type of Inc with evaluate(?p,_)=_=>rewrite(framed_sound payload_key p eq_refl _ _ _ Inc I) end;exact Sum.
Qed.
End Qc9P.

Module Qa47.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import Qc9P Qk6 Qmx.
Theorem exact_branch_measure {F} (s t:state 64 F) frame node child tag len base i:
let width:=slot_width child tag len in let offset:=branch_offset width base in
branch_reads frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->
mapped s ->holds frame(memory s) ->i<=16 ->has_word s(strlit "node")node ->
has_word s(strlit "i")(n2w i) ->has_word s payload_key(n2w(offset i)) ->
evaluate(child_size_loop,s)=(None,t) ->has_word t payload_key(n2w(offset 16)).
Proof.
intros width offset Reads Domain;remember(16-i) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i Fuel M Own Bound Node Id P Run;change(evaluate(While scan_guard child_size_step,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s scan_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold scan_guard,named;cbn [eval];rewrite Id;cbn [ValWord asm.word_cmp].
destruct(i<?16) eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?i mod 18446744073709551616)=false /\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16) by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16) eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(child_size_step,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound child_size_step eq_refl _ _ _ Step) as Exit;destruct r;contradiction || discriminate Run. }
pose proof(modeled_slot (dec_clock s) frame node child tag len i Reads Own Small) as Eq.
destruct(Reads _ Own i Small) as (Ptr & _).
assert(Ch:eval (dec_clock s) measure_child_expr=Some(ValWord(child i))).
{ apply(measure_slot_read (dec_clock s) node i _ Node Id);[change(memaddrs s(slot_address node i));rewrite(proj2 M);apply Domain;exact Small|exact Ptr]. }
destruct(measure_slot_step (dec_clock s) u i (offset i) (child i)(proj1 M) Id P Ch Step) as [Iu Pu].
rewrite Eq in Pu;change(has_word u payload_key(n2w(offset i+width i))) in Pu.
assert(O:offset(i+1)=offset i+width i) by apply branch_offset_step;rewrite <-O in Pu.
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") child_size_step eq_refl _ _ _ Step Logic.I);exact Node).
assert(Read:@preserves_data F child_size_step).
{ apply(length_reader_sound (reader_env scan_readers)(checked_readers_sound scan_readers ltac:(vm_compute;reflexivity)));vm_compute;reflexivity. }
pose proof(f_equal fst(Read (dec_clock s) u None (proj1 M) Step)) as Mem.
change(memory u=memory s) in Mem.
exact(IH (16-(i+1)) ltac:(lia) u t (i+1) eq_refl (mapped_preserved _ _ _ _ Step M) ltac:(rewrite Mem;exact Own) ltac:(lia) Nu Iu Pu Run).
- apply N.ltb_ge in Active;assert(i=16) by lia;subst i;injection Run as <-;exact P.
Qed.
End Qa47.

Module Qaa5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaN QgH QaF Qg3 QT QN QQ QcE Qq2.
Open Scope N_scope.

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Import QUT Qajj Qtv.
Local Opaque guest_table.
Import Qa3I Qzq.
Import Qa2z.
Import QDj.
Import Qb1J QGj.






Import Qo0 Qv5.


Lemma globals_give_arenas {F} (a b:state 64 F): globals a=globals b -> guest_arenas a -> guest_arenas b.
Proof.
intros G (hp & fp & sp & P & O);exists hp,fp,sp;split;[unfold arena_pointers in *;rewrite <-G;exact P|exact O].
Qed.
End Qaa5.

Module QaRn.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Definition branch_output:=Dec(strlit "j") One(panLang.Const(n2w 0))
(Seq reference_write_loop (emit_value(strlit "w5")(leaf_field 160)(leaf_field 168))).


Definition branch_value_sources (node value vlen a:word64):=
In a[(node+n2w 160)%w;(node+n2w 168)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value).
Theorem branch_output_effect {F} (s t:state 64 F) frame floor st pad node buf offset value vlen vf:
@branch_slot_layout F frame floor st pad node buf offset ->
mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w(offset 0)) ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame buf ->w2n buf+offset 16+string_width vlen vf<=w2n heap_limit ->
w2n vlen+9<dimword 64 ->evaluate(branch_output,s)=(None,t) ->
has_word t offset_key(n2w(offset 16+string_width vlen vf)) /\guest_arenas t /\workspace_layout t floor st pad /\holds frame(memory t).
Proof.
intros Layout M A W Own Node B O V L First Sources Outside Room Size Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (x & fin & [= <-] & Body & ->).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s) in *.
destruct(sequence_normal _ _ _ _ Body) as (u & Loop & Last).
assert(K:has_word start(strlit "node")node /\has_word start(strlit "buf")buf /\has_word start(strlit "j")(n2w 0) /\has_word start offset_key(n2w(offset 0))).
{ unfold start,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Bu & J & Off).
destruct(all_branch_references start u frame floor st pad node buf offset 0 Layout M A W Own ltac:(lia) Nd Bu J Off Loop) as (End & Au & Wu & Ou).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") reference_write_loop eq_refl start u None Loop Logic.I);exact Nd).
assert(Bu':has_word u(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound(strlit "buf") reference_write_loop eq_refl start u None Loop Logic.I);exact Bu).
pose proof(evaluate_invariants _ _ _ _ Loop) as (D & _ & Endian & _).
assert(Fld:forall i,In i[160;168] ->eval u(leaf_field i)=eval s(leaf_field i)).
{ intros i Inp;apply(leaf_field_frame s u node _ Node Nu D);apply(Sources _ Ou);left;destruct Inp as [<-|[<-|[]]];cbn;auto. }
assert(Fir:first_at u value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s u _ _ _ D Endian);[apply(Sources _ Ou);right;auto|exact First]. }
assert(R:w2n buf+offset 16+128<dimword 64) by(change(w2n heap_limit) with 2952790016 in Room;change(dimword 64) with 18446744073709551616;lia).
destruct(emit_value_interval u fin (strlit "w5")(leaf_field 160)(leaf_field 168) buf _ _ _ _ ltac:(discriminate) (mapped_preserved _ _ _ _ Loop M) Bu' End (eq_trans(Fld 160 ltac:(cbn;auto)) V) (eq_trans(Fld 168 ltac:(cbn;auto)) L) Fir R Size Last) as (Final & G & Range).
split;[apply leave_word;[discriminate|exact Final]|].
split;[apply(globals_give_arenas u fin (eq_sym G) Au)|split].
- change(workspace_layout fin floor st pad);unfold workspace_layout;rewrite G;exact Wu.
- apply(holds_local frame (memory u) (memory fin));[intros a Live;apply Range;specialize(Outside a Live);lia|exact Ou].
Qed.
End QaRn.

Module QaNX.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Definition branch_metadata (node:word64) (child tag:N->word64) a:=
exists i,i<16 /\ (a=slot_address node i \/
(child i<>n2w 0 /\ (a=child i \/(tag i<>n2w 0 /\a=(child i+n2w 16)%w)))).
Definition branch_live node child tag value vlen a:=
branch_metadata node child tag a \/branch_value_sources node value vlen a \/w2n heap_limit<=w2n a.
Definition saved_branch_cells (m:word_heap) (node:word64)(child tag:N->word64)(value vlen:word64):heap_assertion.
Proof.
refine {|cells:=branch_live node child tag value vlen;
holds:=fun other=>forall a,branch_live node child tag value vlen a ->other a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Lemma saved_branch_reads m node child tag len value vlen:
(forall i,i<16 ->m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i)))) ->
branch_reads(saved_branch_cells m node child tag value vlen) node child tag len.
Proof.
intros Table other Holds i Small;destruct(Table i Small) as (Slot & Child).
assert(Keep:forall a,(a=slot_address node i \/child i<>n2w 0 /\(a=child i \/tag i<>n2w 0 /\a=(child i+n2w 16)%w)) ->other a=m a).
{ intros a Here;apply Holds;left;exists i;auto. }
split;[rewrite Keep by auto;exact Slot|intros Present;destruct(Child Present) as (T & L);split].
- rewrite Keep by auto;exact T.
- intros Tagged;rewrite Keep by auto 6;apply L;exact Tagged.
Qed.
Lemma saved_branch_outside m node child tag value vlen hp:
(forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->w2n a+8<=w2n hp) ->
outside_packet(saved_branch_cells m node child tag value vlen)hp.
Proof. intros Before a [Meta|[Source|High]];[left;apply Before;auto|left;apply Before;auto|right;exact High]. Qed.
End QaNX.

Module QciR.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Theorem branch_buffer_effect {F} (s t:state 64 F) frame floor st pad node buf payload offset value vlen vf ret:
@branch_slot_layout F frame floor st pad node buf offset ->offset 0=header_width payload ->
mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 3) ->has_word s(strlit "buf")buf ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame buf ->w2n buf+header_width payload<=w2n heap_limit ->
w2n buf+offset 16+string_width vlen vf<=w2n heap_limit ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\
memory t(node+n2w 16)%w=panSem.Word(n2w(offset 16+string_width vlen vf)) /\holds frame(memory t).
Proof.
intros Layout Zero Map Arena Work Own Node Kind Buf Hl Pay Ptr Len First Sources Outside HeaderRoom Room Size C8 C16 E.
assert(R:w2n buf+128<dimword 64) by(change(w2n heap_limit) with 2952790016 in HeaderRoom;change(dimword 64) with 18446744073709551616;lia).
destruct(seq_return_after fill_header_call _ s t ret (fun a b v R=>ordinary_or_raise_sound fill_header_call eq_refl a b (Some(panSem.Return v)) R) E) as (u & Header & Rest).
destruct(fill_header_frame s u buf payload (proj1 Map) Buf Pay ltac:(lia) Header) as (L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off) in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;
destruct(seq_return_after p _ entry fin ret (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) Body) as (mid & Choose & Publish) end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry(strlit "buf")buf /\has_word entry offset_key(n2w(offset 0))).
{ unfold entry,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Zero;auto. }
destruct Keys as (N & K & B & Off).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame (memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header) as (D & _ & Byte & _).
assert(Same:forall a,branch_value_sources node value vlen a ->memory entry a=memory s a) by(exact(Sources _ Owned)).
assert(Fld:forall i,In i [160;168] ->eval entry(leaf_field i)=eval s(leaf_field i)).
{ intros i I;apply(leaf_field_frame s entry node i Node N D);apply Same;left;destruct I as [<-|[<-|[]]];cbn;auto. }
assert(Fir:first_at entry value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s entry _ _ _ D Byte);[apply Same;right;auto|exact First]. }
rewrite evaluate_eqn in Choose;cbn [evaluate_body eval] in Choose;rewrite K in Choose.
change(evaluate(branch_output,entry)=(None,mid)) in Choose.
assert(WorkE:workspace_layout entry floor st pad) by(unfold workspace_layout;change(globals entry) with(globals u);rewrite G;exact Work).
destruct(branch_output_effect entry mid frame floor st pad node buf offset value vlen vf Layout
(mapped_preserved _ _ _ _ Header Map)(globals_give_arenas s entry (eq_sym G) Arena) WorkE Owned N B Off
(eq_trans(Fld 160 ltac:(cbn;auto)) Ptr)(eq_trans(Fld 168 ltac:(cbn;auto)) Len) Fir
ltac:(intros m OK a Src;rewrite(Same a Src);apply(Sources _ OK _ Src)) Outside Room Size Choose) as (Written & _ & _ & Kept).
assert(NM:has_word mid(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") branch_output eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:has_word mid(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound(strlit "buf") branch_output eq_refl _ _ _ Choose Logic.I);exact B).
destruct(publish_rlp_effect mid fin node buf _ ret NM BM Written Publish) as (-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame (memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End QciR.

Module Qb9c.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.

Theorem fill_packet_reservation {F} (s t:state 64 F) hp fp sp payload st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(fill_buffer,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in let floor:=w2n hp+bytes in
exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\locals entry=locals s |+ (strlit "buf",ValWord hp) /\
mapped entry /\guest_arenas entry /\workspace_layout entry floor st pad /\floor<=w2n heap_limit /\
memory entry=memory s /\be entry=be s.
Proof.
intros Map P Ord St Pad Hl Pay PS E bytes floor.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & ->).
assert(Add:eval s fill_bytes=Some(ValWord(n2w bytes))).
{ unfold fill_bytes;cbn [eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(header_width payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload) at 2;rewrite word_add_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Add in A;injection A as <-.
rewrite(proj1 Map) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 Map) P Ord L Alloc) as (-> & Space & Pz & Oz & Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc) as (_ & _ & BE & _).
pose proof(mapped_preserved _ _ _ _ Alloc Map) as Mz.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (m & [= <-] & Key & ->).
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z (n2w bytes) _ (proj1 Map) Key Alloc) as (p & Gp & _ & Limit & V & _ & G).
injection V as <-.
assert(Small:bytes<dimword 64) by(unfold bytes;pose proof(header_width_bounds payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|split]]]].
- exists (Qae.heap_next hp(n2w bytes)),fp,sp;split;assumption.
- assert(W:workspace_layout entry floor st pad).
{ unfold workspace_layout;change(globals entry) with(globals z);rewrite G;cbn [set_locals dec_clock globals].
split;[exists(Qae.heap_next hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|unfold floor;lia]|rewrite !FLOOKUP_UPDATE;auto]. }
split;[exact W|split;[unfold floor;lia|split;assumption]].
Qed.
End Qb9c.

Module QciS.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Lemma slot_prefix_base width base k:slot_prefix width base k=base+slot_prefix width 0 k.
Proof. induction k;cbn [slot_prefix];lia. Qed.
Lemma slot_prefix_monotone width base j k:(j<=k)%nat ->
slot_prefix width base j<=slot_prefix width base k.
Proof. intros H;induction H;[lia|cbn [slot_prefix];lia]. Qed.
Theorem measured_packet_room width base buf floor:
w2n (buf:word64)+base+branch_offset width 0 16<=floor ->
forall i,i<16 ->w2n buf+branch_offset width base i+width i<=floor.
Proof.
intros Room i Small;
replace(w2n buf+branch_offset width base i+width i) with(w2n buf+branch_offset width base(i+1)) by(rewrite branch_offset_step;lia).
unfold branch_offset in *;rewrite slot_prefix_base.
assert(N.to_nat(i+1)<=N.to_nat 16)%nat by lia.
pose proof(slot_prefix_monotone width 0 _ _ H);lia.
Qed.
End QciS.

Module Qb9d.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import Qb1U QaZ0 Qk6 QbP Q6J QlK Qf8.
Theorem header_measure_entry {F} (s t:state 64 F) payload ret:
mapped s ->has_word s(strlit "payload")payload ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
exists entry fin:state 64 F,evaluate(fill_buffer,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
locals entry=locals s |+ (strlit "hl",ValWord(n2w(header_width payload))) /\mapped entry /\
globals entry=globals s /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Pay E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map) in L.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (w & [= <-] & Arg & ->).
assert(Pure:@preserves_data F(function_body guestFn_rlp_list_header_len)).
{ apply(arithmetic_body_sound (arithmetic_function 4) (arithmetic_functions_sound 4));vm_compute;reflexivity. }
pose proof(Pure (set_locals ls(dec_clock s)) z _ (proj1 Map) Measure) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl.
change(memory z=memory s) in Mem;change(globals z=globals s) in Gl.
pose proof(exact_list_length (set_locals ls(dec_clock s)) z payload rv (proj1 Map) Arg Measure) as ->.
pose proof(mapped_preserved _ _ _ _ Measure Map) as Mz;pose proof(evaluate_invariants _ _ _ _ Measure) as (D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]];auto.
Qed.
End Qb9d.

Module QcuD.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.

Import QciR Qb9c QciS.
Theorem allocated_branch_packet {F} (s t:state 64 F) frame node hp fp sp payload st pad child tag len value vlen vf ret:
let width:=slot_width child tag len in let sz:=branch_offset width 0 16 in
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 3) ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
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
evaluate(fill_buffer,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Hl Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(fill_packet_reservation s t hp fp sp payload st pad ret M P Ord StG Pg Hl Pay Size Run) as
(entry & fin & Body & Out & Loc & Me & Ae & Work & Limit & Mem & Byte).
set(hw:=header_width payload);set(offset:=branch_offset width hw).
assert(E0:offset 0=hw) by reflexivity.
assert(E16:offset 16=hw+sz) by(unfold offset,sz,branch_offset;apply slot_prefix_base).
assert(K:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry(strlit "buf")hp /\has_word entry(strlit "hl")(n2w hw) /\has_word entry(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto 6. }
destruct K as (N & K & B & H & PayE).
assert(D:memaddrs entry=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:first_at entry value vlen vf) by(apply(first_at_frame s entry _ _ _ D Byte);[rewrite Mem;reflexivity|exact First]).
set(floor:=w2n hp+bytes).
assert(Layout:@branch_slot_layout F frame floor st pad node hp offset).
{ apply(branch_layout_from_cells frame floor st pad node hp hw child tag len);try assumption.
- unfold floor;lia.
- apply measured_packet_room;change(w2n hp+hw+sz<=floor);unfold floor,bytes,hw;lia. }
assert(OutSize:offset 16+string_width vlen vf=bytes) by(unfold bytes;rewrite E16;unfold hw;lia).
destruct(branch_buffer_effect entry fin frame floor st pad node hp payload offset value vlen vf ret Layout E0 Me Ae Work
ltac:(rewrite Mem;exact Own) N K B H PayE (eq_trans(Field 160)V)(eq_trans(Field 168)L) Fir
ltac:(rewrite Mem;exact Sources) Outside ltac:(unfold bytes in *;lia) ltac:(rewrite <-N.add_assoc,OutSize;exact Limit) Len C8 C16 Body) as (-> & C & Sz & Fr).
rewrite OutSize in Sz;rewrite Out;auto 7.
Qed.
End QcuD.

Module QcLN.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.

Import QciR Qb9c QciS.
Import Qb9d QcuD QaZ0.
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
End QcLN.

Module QcLO.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qiw Qkh QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import Qa47 Qawu Qmx Qk6.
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
End QcLO.

Module Qa48.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.

Import QciR Qb9c QciS.
Import Qb9d QcuD QaZ0.
Import QcLN QaAz QcLO Qll Qmx Qf8 Qk6.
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
End Qa48.

Module QcLP.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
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
End QcLP.

Module Qb1V.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw.
Import QcLP Qaa5.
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
End Qb1V.

Module Qb9e.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.

Import Qb9d Qb9c QaZ0.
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
End Qb9e.

Module Qb9f.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw.
Import QcLP Qaa5.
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
End Qb9f.

Module Qb9g.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import Qb1V.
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
End Qb9g.

Module QcLQ.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import Qb1V.
Import Qb9e Qb9f Qb9g QaZ0.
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
End QcLQ.

Module QcLR.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qiw Qkh Qk6 QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import Qll Qmx.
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
End QcLR.

Module Qbea.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import Qb1V.
Import Qb9e Qb9f Qb9g QaZ0.
Import QcLQ QcLR QaAz Qll Qmx Qk6.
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
End Qbea.

Module QaNb.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import QaNX Qa48 Qazr Qakn Qj5 QlP QgS Qek.
Import Qbea.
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
End QaNb.

Module Qb1W.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import Qk6 Qll Qai6.
Import Qawu Qml.
Import Qmu QaSo QaSp.
Import QaUr Qmm Qmp Qmr.
Import Qeu QgQ ProtectedGlobal.
Import QaVf QaV6 QcLM Qma.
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
End Qb1W.
