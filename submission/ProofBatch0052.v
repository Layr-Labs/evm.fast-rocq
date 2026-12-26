From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0022 ProofBatch0030 ProofBatch0047 ProofBatch0005 ProofBatch0004 ProofBatch0014 ProofBatch0049 ProofBatch0034 ProofBatch0009 ProofBatch0001 ProofBatch0040 ProofBatch0038 ProofBatch0050 ProofBatch0039 ProofBatch0044 ProofBatch0013 ProofBatch0033 ProofBatch0051 ProofBatch0042 ProofBatch0018 ProofBatch0026 ProofBatch0043 ProofBatch0046 ProofBatch0037 ProofBatch0036 ProofBatch0024 ProofBatch0023 ProofBatch0035 ProofBatch0003 ProofBatch0029 ProofBatch0028 ProofBatch0007 ProofBatch0008 ProofBatch0010 ProofBatch0016 ProofBatch0031 ProofBatch0011 ProofBatch0025 ProofBatch0032 ProofBatch0021 ProofBatch0045 ProofBatch0012 ProofBatch0019 ProofBatch0048.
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
From Galette.HOL.src.list.src Require list.

Module Qzc80.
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
Import Qzbf6 Qzbf7 Qz6ba Qz606 Qz6bb Qz8fb Qz6a7 Qz1a0 Qz432 Qz6b7.
Import Qzc7f Qzba5 Qzba4.
Theorem validate_scanned_descriptors {F}(before after:state 64 F)arr h next n:
raw_descriptor_values before arr h n ->positive_tx_lengths after arr n ->
w2n h<=w2n next ->w2n arr+16*n<=w2n next ->
(forall j,j<n ->memory after(arr+n2w(16*j))%w=memory before(arr+n2w(16*j))%w /\memory after(tx_length_cell arr j)=memory before(tx_length_cell arr j)) ->
indexed_descriptor_values after arr next n.
Proof.
intros Raw Positive Grow Room Words j J;destruct(Raw j J)as(ptr & len & P & L & V);destruct(Positive j J)as(w & Cell & Nz);destruct(Words j J)as(Pj & Lj).
rewrite Lj,L in Cell;injection Cell as <-;exists ptr,len;rewrite Pj,Lj;exact(conj P(conj L(conj(indexed_values_raise h next ptr len Grow V)Nz))).
Qed.
End Qzc80.

Module Qzc81.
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
Import Qz9f7 Qz342 Qz9ab Qz9f8 Qz9ca.
Example block_pointer_after_init:
forallb(Qz257.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz9f9 Qz9d9 Qz8e Qz4b6 Qza2 Qz9b4 Qz1d4 Qz9bd Qz9d4 Qza0 Qza1 Qz9c8 Qz307 Qz76 Qz1dd.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qzc7f Qzb Qz2fc Qz2c0 Qz12c.
Definition checked_header_scan:=Seq panLang.Skip
(Dec(strlit "txs")One(panLang.Load One(increment(strlit "pl")(n2w 32)))
(Dec(strlit "ntx")One(panLang.Load One(increment(strlit "pl")(n2w 40)))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq nonempty_tx_scan(Seq panLang.Skip header_binding))))).
Example checked_header_scan_shape:initialized_attempt_tail=checked_header_scan.
Proof. reflexivity. Qed.
Lemma system_scan_sequence {F} p q (s sys:state 64 F):
system_body_marker(Seq p q)=false ->excludes_site system_body_marker(fun _=>false)p=true ->
code s=guest_table ->reached(Seq p q)s system_body sys ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t system_body sys.
Proof.
intros Off Ex C Visit;destruct(reach_first _ _ _ _ Visit)as[(Eq & _)|(r & st & Edge & Sub)].
{ assert(Bad:system_body_marker system_body=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach system_body_marker(fun _=>false) ltac:(vm_compute;reflexivity) _ _ _ _ C Ex Sub);discriminate|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma system_scan_binding {F} k e p (s sys:state 64 F):
system_body_marker(Dec k One e p)=false ->reached(Dec k One e p)s system_body sys ->
exists v,eval s e=Some v /\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)system_body sys.
Proof.
intros Off Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(r & st & Edge & Sub)].
{ assert(Bad:system_body_marker system_body=true)by reflexivity;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem system_scan_validates_header_layout {F}(s sys:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached initialized_attempt_tail s system_body sys ->
exists h,reached initialized_attempt_tail s header_binding h /\reached header_binding h system_body sys /\positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl C Path)as(s1 & Skip & R1 & P1)end;rewrite evaluate_eqn in Skip;injection Skip as <-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P1)as(v & Read & R2 & P2)end.
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P2)as(v & ReadN & R3 & P3)end.
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P3)as(v & [= <-] & R4 & P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in * end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl C P4)as(mid & Scan & R5 & Suffix)end.
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) Suffix)as(h & Final & R6 & End)end;rewrite evaluate_eqn in Final;injection Final as <-.
exists mid;split;[rewrite checked_header_scan_shape;unfold checked_header_scan;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzc81.

Module Qzc82.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qzc7e Qzc08 Qzc80 Qzc81 Qz9af Qzc7f.
Theorem initialized_header_descriptor_binding input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr si pl arr n,reached Qz15.entry_call start header_binding h /\
reached header_binding h (function_body guestFn_process_unchecked_system_transaction) sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(system_scan_validates_header_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
exists h,hdr,si,pl,arr,n;split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]]]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qzc82.

Module Qzc83.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Theorem returning_header_tries_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists u last,reached payload_header_body en after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\sponge_block_table u hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(returning_header_transaction_table input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)as(b & end_ & wd & To & Phase & W & Low & Fit & Floor & Tab).
pose proof(reached_return_time _ _ _ _ To)as Cut;rewrite Run,Phase in Cut;cbn[snd]in Cut.
destruct(returning_withdrawals_table input ctxt s0 k b end_ hdr wd ret lower D (reached_trans _ _ _ _ _ _ Site To)Floor W Low ltac:(pose proof(w2n_lt heap_limit);lia) Tab Prior Saved Phase ltac:(lia))as(u & last & Next & End & Credit & Final).
exists u,last;split;[exact(reached_trans _ _ _ _ _ _ To Next)|auto].
Qed.
End Qzc83.

Module Qzc84.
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
Import Qz3b0.
Import Qzb65 Qzb45 Qzb42.
Definition hash_suffix_mark(p:prog 64):=match p with
| Seq(panLang.Call(Some(None,None)) f _) _=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Example early_hash_suffix_exclusion:forallb(excluded_entry hash_suffix_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_hash_suffix {F} a b(s u:state 64 F):code s=guest_table ->hash_suffix_mark(Seq a b)=false ->excludes_site hash_suffix_mark early_calls a=true ->
reached(Seq a b)s after_request_encoding u ->exists t,evaluate(a,s)=(None,t) /\reached b t after_request_encoding u.
Proof.
intros C NotHere Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)].
{ rewrite Eq in NotHere;discriminate NotHere. }
inversion Edge;subst;[pose proof(excluded_reach _ _ early_hash_suffix_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem request_hash_sha_globals {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz15.entry_call s after_request_encoding u ->
sha_globals u sha_state_address sha_pad_address.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(before_hash_suffix first_initializer _ entry u (proj1 M) eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(before_hash_suffix sha_start _ a u (eq_trans Ca(proj1 M)) eq_refl eq_refl T1)as(b & Sha & T2).
exact(fixed_sha_runtime entry a b M Base Mem Sha _ u T2).
Qed.
End Qzc84.

Module Qzc85.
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
Import Qz5ef Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz5d7 Qz5d6.
Import Qz3b0.
Import Qzb65 Qzb45 Qzb42.
Import Qzc84 Qz428 Qz45e.
Theorem request_hash_keccak_layout {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz15.entry_call s after_request_encoding u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(before_hash_suffix first_initializer _ entry u (proj1 M) eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(before_hash_suffix sha_start _ a u (eq_trans Ca(proj1 M)) eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(before_hash_suffix sponge_start _ b u (eq_trans Cb(proj1 M)) eq_refl eq_refl T2)as(c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qzc85.

Module Qzc86.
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
Import Qzb4d Qzb53 Qzb65 Qzb2f Qza29 Qz3b0 Qz1d1 Qzb2e Qz248 Qz1d0.
Definition header_hash_marker(p:prog 64):=match p with
|Seq(Call(Some(None,None))f(RField 0 _::_))_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Definition digest_keys:=map strlit ["rh";"bh";"h"].
Example header_hash_spine:
forallb(excluded_entry header_hash_marker header_trie_leaf)(functions guestAst)=true /\
checked_spine header_hash_marker header_trie_leaf payload_header_body=true /\
checked_spine header_hash_marker header_trie_leaf indexed_transactions=true /\
forallb(fun key=>spine_slot header_hash_marker key indexed_transactions)digest_keys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem header_hash_caller_slots {F}(pre u:state 64 F):
mapped pre ->reached indexed_transactions pre after_request_encoding u ->same_slots digest_keys pre u.
Proof.
intros M P;destruct header_hash_spine as(Closed & _ & Spine & Keys).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed indexed_transactions Spine pre u after_request_encoding (proj1 M) P eq_refl)as Path.
intros key In;apply(spine_slot_sound _ _ _ _ _ _ Path);rewrite forallb_forall in Keys;exact(Keys key In).
Qed.
End Qzc86.

Module Qzc87.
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
Import Qza02 Qz428 Qz648 Qz1d1 ProtectedGlobal Qz258 Qz2bf Qzc7.
Definition header_keccak_args:list(exp 64):=[header_load(strlit "pl")64;header_load(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).
Theorem header_final_keccak_table {F}(s t:state 64 F) hdr dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\sponge_block_table t hdr.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Low Fit Table E.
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
split;[exact H|change(sponge_block_table u hdr);apply(sponge_block_table_frame s u hdr hdr Table(N.le_refl _))].
- exact(full_globals_sound (strlit "bs") _ (@preserves_key_sound F _ 6) (discard "keccak256" header_keccak_args) eq_refl s u None (proj1 M) Hash).
- exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a Above Before;eapply(keccak_preserves_low_cell s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n a (proj1 M) St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
End Qzc87.

Module Qzc88.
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
Import Qzb53 Qzc87 Qzb65 Qz428 Qza02 Qz1a0.
Theorem header_hash_suffix {F}(s t:state 64 F) base hp n rh bh hdr ret:
mapped s ->sha_globals s sha_state_address sha_pad_address ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->sponge_block_table s hdr ->
evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\sponge_block_table t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Table E.
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak _ _ _ eq_refl E)as(u & Hash & End).
destruct(header_request_hash_call s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Table Hash)as(G & Tu).
pose proof(discard_call_locals _ _ _ _ Hash)as L.
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite L;exact B).
assert(LayoutU:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
destruct(header_final_keccak_table u t hdr bh ret (mapped_preserved _ _ _ _ Hash M) LayoutU Bu Blow Bfit Tu End)as(K & T);rewrite L in K;auto.
Qed.
End Qzc88.

Module Qzc89.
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
Definition digest_key(which:bool):=if which then strlit "rh" else strlit "bh".
Definition digest_binding which (p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=digest_key which /\ f=strlit "alloc")|_=>false end.
Definition digest_body which:=match prefix_target (digest_binding which) [] byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition digest_allocation which:=DecCall(digest_key which)One(strlit "alloc")[panLang.Const(n2w 32)](digest_body which).
Example digest_steps which:prefix_target (digest_binding which) [] byte_tail=Some (digest_allocation which) /\
prefix_target at_tx_trie [digest_key which] (digest_body which)=Some indexed_transactions /\
forallb(excluded_entry (digest_binding which) writer_family)(functions guestAst)=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem header_late_digest_buffer {F} which(s t:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached payload_header_body s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\has_word pre(digest_key which)dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M H Cap Run;destruct(digest_steps which) as(A & B & Closed).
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
destruct(reached_literal_allocation s entry z payload_header_body (digest_key which) (digest_body which) 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity.
Qed.
Theorem late_digest_at_transaction_trie {F} which(s t pre:state 64 F)hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->reached payload_header_body s indexed_transactions pre ->
exists dst,has_word pre(digest_key which)dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M Hp Cap E Site.
destruct(header_late_digest_buffer which s t hdr ret M Hp Cap E)as(p & last & dst & At & Tail & Facts).
assert(U:p=pre)by(eapply(spine_site_unique at_tx_trie header_trie_leaf (proj1 header_trie_single_site) payload_header_body s p pre indexed_transactions (proj2 header_trie_single_site)(proj1 M) eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qzc89.

Module Qzc8a.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qz45e Qza17.
Import Qzb2d.
Import Qzb4a Qzb2f.
Import Qza2a Qz7ca Qz2bf Qzb49 Qzb62 Qzb5e Qzb65 Qzc84 Qzc85 Qzc86 Qzc88 Qzc89 Qzb2e Qz311 Qza14 Qz936 Qz1d1.
Theorem returning_header_with_request_table input ctxt s0 k en fin hdr ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre post,reached payload_header_body en indexed_transactions pre /\reached indexed_transactions pre after_header_trie post /\
((exists u,reached payload_header_body en after_request_encoding u /\sponge_block_table u hdr) \/ ((eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w 0)) /\eval post(header_load(strlit "pl")56)=Some(ValWord(n2w 0))) \/
(unpaired_releases_from Qz15.entry_call start lower /\saved_pair_words Qz15.entry_call start lower /\
(forall h,w2n hdr<=w2n h ->indexed_finish_inputs start h hdr lower))) ->sponge_block_table fin hdr).
Proof.
intros D start Site Ptr Upper Table Run Clock;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(payload_header_scratch_layout start en M (declaration_base _ _ _ D) Site)as Layout.
destruct(payload_copy_block_table en fin ret hdr _ _ Me Ptr Upper Table Layout Run)as(p & z & At & Tail & Key & Row).
pose proof(header_copy_heap_floor en p (w2n hdr) (proj1 Me) ltac:(exists hdr;split;[exact Ptr|lia]) At)as Floor.
destruct(block_table_at_indexed_transactions p z hdr ret (path_mapped _ _ _ _ Me At) Key Upper Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To.
destruct(transaction_digest_at_reached_call en fin pre hdr ret Me Ptr Upper Run To)as(dst & Dest & Low & End32).
destruct(withdrawal_digest_at_reached_transaction_trie en fin pre hdr ret Me Ptr Upper Run To)as(wd & W & WL & WF).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Pre.
pose proof(reached_return_time _ _ _ _ To)as Ct;rewrite Run,End in Ct;cbn[snd]in Ct.
destruct(header_transaction_phase input ctxt s0 k pre last hdr dst wd ret lower D Pre End Credit T Dest Low End32 W ltac:(lia))
as(post & A & B & Wpost & Fpost & Empty & Filled).
pose proof(reached_trans _ _ _ _ _ _ Pre A)as Post.
destruct(returning_withdrawals_trie input ctxt s0 k post last hdr wd ret D Post Fpost Wpost WL ltac:(pose proof(w2n_lt heap_limit);lia) B)
as(b & lastb & Hit & Phase & Fb & Transfer).
pose proof(reached_trans _ _ _ _ _ _ Post Hit)as Bs.
destruct(reached_request_hash b lastb hdr ret (path_mapped _ _ _ _ M Bs) Fb Phase)
as(base & hp & n & u & lastu & HitU & U & SmallN & Reqs & Hp & LowBase & Space & Prefix & _ & Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ A Hit)HitU)as PU.
pose proof(header_hash_caller_slots pre u (path_mapped _ _ _ _ M Pre) PU)as Slots.
destruct(late_digest_at_transaction_trie true en fin pre hdr ret Me Ptr Upper Run To)as(rh & R & RL & RF).
destruct(late_digest_at_transaction_trie false en fin pre hdr ret Me Ptr Upper Run To)as(bh & BH & BL & BF).
assert(Ru:has_word u(strlit "rh")rh)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact R).
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact BH).
exists pre,post;split;[exact To|split;[exact A|]];intro Cases.
assert(Tu:sponge_block_table u hdr).
{ destruct Cases as[(v & AtV & Tv)|Cases].
- destruct header_hash_spine as(Closed & Spine & _).
assert(Eq:v=u) by(eapply(spine_site_unique header_hash_marker header_trie_leaf Closed payload_header_body en v u after_request_encoding Spine (proj1 Me) eq_refl);[exact AtV|exact(reached_trans _ _ _ _ _ _ To PU)]).
subst v;exact Tv.
- apply Keep;destruct Cases as[(X & Y)|(Prior & Saved & Inputs)].
+ exact(proj1(Transfer(Empty X))Y).
+ pose proof(Filled Prior Saved(fun h L=>timed_fill_from_finish_inputs start h hdr lower M(declaration_base _ _ _ D) L Prior Saved(Inputs h L)))as Tp.
exact(proj2(Transfer Tp) lower ltac:(lia) Prior Saved Inputs). }
destruct(header_hash_suffix u lastu base hp n rh bh hdr ret (path_mapped _ _ _ _ M Us)
(request_hash_sha_globals start u M (declaration_base _ _ _ D) Us)(request_hash_keccak_layout start u M (declaration_base _ _ _ D) Us)
Hp (proj2 Space) Reqs Ru Bu SmallN LowBase (proj1 Space) RL ltac:(pose proof(w2n_lt heap_limit);lia) BL ltac:(pose proof(w2n_lt heap_limit);lia) Prefix Tu U)as(_ & Out).
destruct header_hash_spine as(Closed & Spine & _).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed payload_header_body Spine en u after_request_encoding (proj1 Me) (reached_trans _ _ _ _ _ _ To PU) eq_refl)as Path.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold memory_globals in Data;injection Data as Mem G.
apply(sponge_block_table_frame lastu fin hdr hdr Out(N.le_refl _));[rewrite G;reflexivity|rewrite(proj2(mapped_preserved _ _ _ _ Run Me)),(proj2(mapped_preserved _ _ _ _ U(path_mapped _ _ _ _ M Us)));reflexivity|intros;rewrite Mem;reflexivity].
Qed.
End Qzc8a.

Module Qzc8b.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qzc83 Qzc8a Qzb65.
Theorem returning_validated_header_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
sponge_block_table fin hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(returning_header_tries_table input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)
as(b & last & To & Phase & Floor & Tb).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Bs.
destruct(reached_request_hash b last hdr ret (path_mapped _ _ _ _ M Bs) Floor Phase)
as(base & hp & count & u & lastu & Hit & U & Small & Requests & H & Low & Space & Prefix & _ & Keep).
destruct(returning_header_with_request_table input ctxt s0 k en fin hdr ret lower D Site Hp Cap Table Run Time)as(pre & post & _ & _ & Out).
apply Out;left;exists u;split;[exact(reached_trans _ _ _ _ _ _ To Hit)|exact(Keep Tb)].
Qed.
End Qzc8b.

Module Qzc8c.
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

Import Qza17 Qz3b0 Qz1df.
Import Qz5d5 Qz5d4 Qz463 Qza1f.
Theorem returning_marked_heap_floor {F} p(s t:state 64 F) low ret:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->allocated_through low(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Logic.I (N.le_0_l _) Init).
Qed.
Corollary returning_payload_header_floor {F}(s t:state 64 F)low ret:code s=guest_table ->allocated_through low(globals s) ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof. intros C Floor Run;destruct payload_floor_checks as(_ & Marks & Pure & No);exact(returning_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run). Qed.
End Qzc8c.

Module Qzc8d.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Theorem initialized_validated_header_return input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr ret fin,reached Qz15.entry_call start header_binding h /\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin) in
reached Qz15.entry_call start constructor_tail out /\reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals out) /\
(forall lower,lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
sponge_block_table out hdr).
Proof.
intros D start Root;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_header_descriptor_binding input ctxt s0 k sys D Root)
as(h & hp & si & pl & arr & n & Site & Path & H & Hi & Table & Si & Obj & PlLo & PlHi & Arr & Count & Bound & Ord & Room & V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h (function_body guestFn_process_unchecked_system_transaction) sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body (set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction) sys (proj1 Mh) (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en) in *;exists h,hp,rv,last;
assert(At:reached Qz15.entry_call start payload_header_body entry) by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]);
assert(S:has_word entry(strlit "si")si)by reflexivity;
split;[exact Site|];split;[eapply reached_child;[exact Site|exact Edge]|];split;[exact Tail|split;[exact(returning_payload_header_floor entry last (w2n hp) rv (proj1 Mh) ltac:(exists hp;split;[exact H|lia]) E)|]];
intros lower Cut Prior Saved;pose proof(path_clock_bound _ _ _ _ Tail) as Cl;change(clock sys<=clock last) in Cl;
exact(returning_validated_header_table input ctxt s0 k entry last hp si pl arr n rv lower D At H Hi Table S Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved E ltac:(lia)) end.
Qed.
End Qzc8d.

Module Qzc8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz310 Qz248 Qz342 Qz33f Qz34e Qz30c Qz1dd Qz207 Qzbf Qz70.
Definition decode_binding(p:prog 64):=match p with DecCall k _ f _ (Seq panLang.Skip(Seq(panLang.Call _ g _) _))=>bool_decide(k=strlit "tx")&&bool_decide(f=strlit "decode_transaction")&&bool_decide(g=strlit "process_transaction")|_=>false end.
Definition installed_tx_loop(p:prog 64):=match p with While _ b=>decode_binding b|_=>false end.
Example transaction_loop_origins:
sole_parent decode_binding tx_loop /\
origins_checked installed_tx_loop (immediate_mark installed_tx_loop) no_origin /\
guest_sites(immediate_mark installed_tx_loop) Qz15.entry_call=[Seq tx_loop tx_loop_tail;tx_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.

Inductive earlier_transactions {F}:state 64 F ->state 64 F ->nat ->Prop:=
| first_transaction s:earlier_transactions s s O
| next_transaction initial prior s j:earlier_transactions initial prior j ->
enters_loop tx_guard prior=true ->evaluate(tx_iteration,dec_clock prior)=(None,s) ->
earlier_transactions initial s (S j).

Theorem reached_loop_prefix {F}(start s:state 64 F):mapped start ->reached Qz15.entry_call start tx_loop s ->
exists initial j,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail) initial /\earlier_transactions initial s j.
Proof.
intros M Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct transaction_loop_origins as(_ & (Decl & Parents) & Listed).
destruct(reached_incoming installed_tx_loop (immediate_mark installed_tx_loop) no_origin Decl Parents Qz15.entry_call start s tx_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Listed in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity).
subst s;exists before,O;split;[exact At|constructor].
- inversion Edge;subst.
assert(Eval:evaluate(tx_iteration,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (tx_iteration_flow _ _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Eval) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Cap.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as(initial & j & First & Prior).
exists initial,(S j);split;[exact First|eapply next_transaction;[exact Prior| |exact Eval]].
unfold enters_loop;match goal with G:eval before tx_guard=Some _ |- _=>rewrite G end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption].
Qed.
End Qzc8e.

Module Qzc8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Definition tx_dispatch_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Example iteration_dispatch_route:unique_route[binding_tail;seq_second;seq_first]tx_dispatch_mark tx_iteration tx_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem decoder_before_dispatch_path {F}(start u:state 64 F):mapped start ->reached Qz15.entry_call start tx_call u ->
exists iter ls rv last,reached Qz15.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz1d0.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
globals u=globals last /\memory u=memory last /\memaddrs u=memaddrs last /\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(recover_route _ _ _ _ start u iteration_dispatch_route (proj1 M) Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid)) by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont) by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At) as Mi.
destruct(installed_binding_edge [seq_second;seq_first] tx_dispatch_mark _ _ _ _ _ tx_call iter cont iteration_dispatch_route (proj1 Mi) Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzc8f.

Module Qzc90.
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
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz87a Qz87e Qz1e2 Qz3d5.
Definition transaction_init_observer(p:prog 64):=match p with Seq(panLang.Call _ f []) _=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example tx_init_external:forallb(excluded_entry transaction_init_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tx_init_after_entry:forallb(excluded_entry transaction_init_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz15.entry_call start tx_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena transaction_init_observer start u tx_body 0 tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qzc90.

Module Qzc91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz30f Qz310 Qz248 Qz208 Qzc90 Qz33f Qz1d5.
Definition process_body_mark(p:prog 64):=match p with Seq(panLang.Call _ f [])(Seq(Assign Global k _) _)=>bool_decide(f=strlit "state_fresh_tx") && bool_decide(k=strlit "bal_index")|_=>false end.
Definition process_name(f:mlstring):=bool_decide(f=strlit "process_transaction").
Definition bad_process_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>process_name f &&negb(bool_decide(p=tx_call))|_=>false end.
Example process_entry_origins:
forallb(declaration_origin process_body_mark process_name)(functions guestAst)=true /\
forallb(excluded_entry (disallowed_parent process_body_mark no_origin)(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry bad_process_call(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with |-context[?d (?left = ?right)] => let P := constr:(left = right) in destruct (d P);[reflexivity|congruence] end. Qed.
Lemma only_process_call p args:calls_here p (strlit "process_transaction") args ->
bad_process_call p=false ->p=tx_call /\args=[loc "tx";loc "i"].
Proof.
destruct p;cbn [calls_here];try contradiction;intros [-> <-] Check;
unfold bad_process_call,process_name in Check;change(bool_decide(strlit "process_transaction"=strlit "process_transaction")) with true in Check;rewrite Bool.andb_true_l in Check;
apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first [discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
Theorem reached_transaction_caller_edge {F}(start en:state 64 F):mapped start ->
reached Qz15.entry_call start tx_body en ->
exists u,reached Qz15.entry_call start tx_call u /\child_run tx_call u tx_body en /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "index")=FLOOKUP(locals u)(strlit "i").
Proof.
intros M Site;destruct process_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming process_body_mark no_origin process_name Decl Parents Qz15.entry_call start en tx_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach bad_process_call (fun _=>true) Calls Qz15.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_process_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[exact Edge|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "tx")) as[tx|] in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "i")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Ix;reflexivity.
Qed.
End Qzc91.

Module Qzc92.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz208 Qz209 Qz76 Qzc Qzb Qz70 Qzf Qzd Qz9b Qz1d5.
Open Scope N_scope.

Lemma tx_guard_value {F} (s:state 64 F) i n :
has_word s (strlit "i") i -> has_word s (strlit "ntx") n ->
eval s tx_guard=Some(ValWord(if Z.ltb (Zs i) (Zs n) then n2w 1 else n2w 0)).
Proof.
intros I Ntx;unfold tx_guard,loc;cbn [eval];rewrite I,Ntx;cbn [word_cmp ValWord];rewrite word_lt_Zs;
destruct (Z.ltb _ _);reflexivity.
Qed.
Theorem trace_count_exact {F} (s t:state 64 F) ds js i n :
block_transactions s t ds js -> has_word s (strlit "i") i -> has_word s (strlit "ntx") n ->
N.of_nat(List.length ds)=signed_index n-signed_index i.
Proof.
intro Trace;revert i;induction Trace;intros i I Ntx;
pose proof(tx_guard_value _ _ _ I Ntx) as G;
pose proof(signed_index_Z i);pose proof(signed_index_Z n).
- rewrite G in H;destruct (Z.ltb_spec (Zs i) (Zs n));[discriminate H|cbn;lia].
- unfold enters_loop in H;rewrite G in H;destruct (Z.ltb_spec (Zs i) (Zs n));[|discriminate H].
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock s) i I) as A.
pose proof(nested_stride_sound (strlit "ntx") tx_iteration 0 eq_refl (dec_clock s) n Ntx) as B.
rewrite H0 in A,B;rewrite (proj1 WORD_ADD_0) in B.
specialize(IHTrace _ A B).
assert (Cap:signed_index n<dimword 64) by (apply N.mod_lt;discriminate).
rewrite (signed_index_step i 1 (signed_index n)) in IHTrace by lia.
cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.

Definition array_bytes (n:word 64) := (n*n2w 16+n2w 16)%w.





(** A returning loop that started at zero rules out wraparound of a positive
    transaction count in the allocation expression. A negative signed count
    produces an empty trace. *)
End Qzc92.

Module Qzc93.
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
Import SourceSemantics.
Import Qzc92 Qz208 Qz209 Qz1d4 Qz1d1 Qz1d0 Qz1db Qzc4 Qz9d Qz9b Qz1a0 Qz19b Qzb0 Qzd Qzb Qzf Qz1d5 Qz1e3 Qz6f Qzeb Qz1e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
(** Both array allocations use the declared transaction count. *)
Definition count_bytes:exp 64:=Op Add [Panop Mul [loc "ntx";Const(n2w 16)];Const(n2w 16)].
Definition receipt_tail:=match find_binding (strlit "rcs") block_body with
| Some(DecCall _ _ _ _ q)=>q | _=>Skip end.
Definition receipt_alloc:=DecCall(strlit "rcs") One (strlit "alloc") [count_bytes] receipt_tail.
Definition tx_store:=Store (Op Add [Var Global(strlit "bo");Const(n2w 24)]) (loc "txs").


Definition bind_key key (p:prog 64):=match p with DecCall k _ _ _ _ =>bool_decide(k=key)|_=>false end.


Definition index_site:=Dec(strlit "i") One (Const(n2w 0)) (Seq tx_loop tx_loop_tail).




Lemma count_bytes_read {F} (s:state 64 F) vs :
extra.OPT_MMAP (eval s) [count_bytes]=Some vs ->
exists n,has_word s (strlit "ntx") n /\ vs=[ValWord(array_bytes n)].
Proof.
cbn [extra.OPT_MMAP count_bytes eval loc];destruct(FLOOKUP (locals s) (strlit "ntx")) as [[[w]|fs|nm fs]|] eqn:L;try discriminate.
intros [= <-];exists w;split;[exact L|].
change ([ValWord((w*n2w 16)+(n2w 16+n2w 0))%w]=[ValWord(array_bytes w)]).
unfold array_bytes;rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.



Import Qz99.
End Qzc93.

Module Qzc94.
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
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce Qz1e3.
Open Scope N_scope.
Definition block_tx_spine(p:prog 64):=match p with Seq loop _=>installed_tx_loop loop|_=>false end.
Example txn_zero_origin:sole_parent block_tx_spine index_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_first_ordinal {F}(start s:state 64 F):mapped start ->
reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)s ->has_word s(strlit "i")(n2w 0).
Proof.
intros M At;destruct(recover_sole_parent _ _ _ _ _ txn_zero_origin (proj1 M) At eq_refl) as(x & _ & Edge).
unfold index_site in Edge;inversion Edge;subst.
match goal with C:eval _ (Const _) = Some _ |- _=>injection C as <- end.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma prefix_ordinal {F}(s t:state 64 F) j:earlier_transactions s t j ->
has_word s(strlit "i")(n2w 0) ->has_word t(strlit "i")(n2w(N.of_nat j)).
Proof.
intro P;induction P;intro I;[exact I|].
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock prior)(n2w(N.of_nat j)) (IHP I)) as A.
rewrite H0,word_add_n2w in A;rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat j)) with (N.of_nat j+1) by lia;exact A.
Qed.
Lemma prefix_rank {F}(s t:state 64 F) j:earlier_transactions s t j ->memaddrs s=ordinaryDomain ->
memaddrs t=ordinaryDomain /\N.of_nat j+transaction_rank t<=transaction_rank s.
Proof.
intro P;induction P;intro D;[split;[exact D|lia]|].
destruct(IHP D) as(Dp & Bound);pose proof(transaction_rank_step prior s Dp H0) as Step.
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ H0)) Dp)|rewrite Nat2N.inj_succ;lia].
Qed.
Lemma prefix_loop_path {F}(s t:state 64 F) j:earlier_transactions s t j ->reached tx_loop s tx_loop t.
Proof.
intro P;induction P as[st|initial prior finish j Past IH H H0];[apply reached_root|].
unfold enters_loop in H;destruct(eval prior tx_guard)as[[[w]| | ]|]eqn:E;try discriminate H.
apply andb_true_iff in H as(Nz & Tick);apply negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
eapply reached_child;[exact IH|eapply while_next_run;[exact E|exact W|exact Tick|exact H0|now left]].
Qed.
Theorem reached_transaction_history_path {F}(start en:state 64 F):mapped start ->reached Qz15.entry_call start tx_body en ->
exists initial head j ls rv last,
reached Qz15.entry_call start (Seq tx_loop tx_loop_tail) initial /\reached (Seq tx_loop tx_loop_tail)initial tx_body en /\earlier_transactions initial head j /\
enters_loop tx_guard head=true /\
has_word en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=transaction_capacity /\
Qz1d0.entry_call (dec_clock head)(strlit "decode_transaction")decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M Site;destruct(reached_transaction_caller_edge start en M Site) as(u & Dispatch & CallEdge & G & Mem & Dom & Index).
destruct(decoder_before_dispatch_path start u M Dispatch) as(iter & ls & rv & last & At & DispatchPath & Call & Run & G2 & Mem2 & Dom2 & I).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl) as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop) as(initial & j & Init & Earlier).
pose proof(prefix_ordinal _ _ _ Earlier (reached_first_ordinal _ _ M Init)) as Ordinal.
destruct(prefix_rank _ _ _ Earlier (proj2(path_mapped _ _ _ _ M Init))) as(_ & Rank).
exists initial,head,j,ls,rv,last;split;[exact Init|split;[|split;[exact Earlier|]]].
{ eapply reached_child;[|exact CallEdge]. eapply reached_trans;[|exact DispatchPath].
eapply reached_child;[|exact Edge]. eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Earlier)]. }
assert(Guard:enters_loop tx_guard head=true).
{ unfold enters_loop;match goal with E:eval head tx_guard=Some _ |- _=>rewrite E end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption]. }
split;[exact Guard|split;[unfold has_word;rewrite Index,I;exact Ordinal|split;[pose proof(transaction_rank_cap initial);lia|]]].
repeat split;try assumption;congruence.
Qed.

Theorem reached_transaction_history {F}(start en:state 64 F):mapped start ->reached Qz15.entry_call start tx_body en ->
exists initial head j ls rv last,
reached Qz15.entry_call start (Seq tx_loop tx_loop_tail) initial /\earlier_transactions initial head j /\
enters_loop tx_guard head=true /\
has_word en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=transaction_capacity /\
Qz1d0.entry_call (dec_clock head)(strlit "decode_transaction")decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M R;destruct(reached_transaction_history_path start en M R)as(initial & head & j & ls & rv & last & At & _ & Fields).
exists initial,head,j,ls,rv,last;exact(conj At Fields).
Qed.
End Qzc94.

Module Qzc95.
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
Definition publication_to_loop:=spine_route block_tx_spine receipt_alloc.
Example array_loop_path:unique_route publication_to_loop block_tx_spine receipt_alloc (Seq tx_loop tx_loop_tail) /\slot_route(strlit "ntx")publication_to_loop receipt_alloc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma iterations_keep_count {F}(s t:state 64 F) j n:earlier_transactions s t j ->has_word s(strlit "ntx")n ->has_word t(strlit "ntx")n.
Proof.
intro P;induction P;intro Ntx;[exact Ntx|].
pose proof(nested_stride_sound (strlit "ntx") tx_iteration 0 eq_refl (dec_clock prior)n (IHP Ntx)) as Next.
rewrite H0,(proj1 WORD_ADD_0) in Next;exact Next.
Qed.
Lemma active_prefix_ordinal {F}(start init head:state 64 F) j n:mapped start ->
reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->earlier_transactions init head j ->
has_word init(strlit "ntx")n ->enters_loop tx_guard head=true ->N.of_nat j<w2n n.
Proof.
intros M At Prefix Ntx Guard.
destruct(prefix_rank _ _ _ Prefix (proj2(path_mapped _ _ _ _ M At))) as(_ & Rank);pose proof(transaction_rank_cap init) as Cap;rewrite transaction_capacity_value in Cap.
pose proof(tx_guard_value head _ _ (prefix_ordinal _ _ _ Prefix (reached_first_ordinal _ _ M At)) (iterations_keep_count _ _ _ _ Prefix Ntx)) as G.
unfold enters_loop in Guard;rewrite G in Guard;destruct(Z.ltb_spec(Zs(n2w(N.of_nat j):word 64))(Zs n)) as[L|L];[|discriminate Guard].
unfold Zs in L;rewrite w2n_n2w,N.mod_small in L by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808 in L;change(dimword 64) with 18446744073709551616 in L.
assert(Small:(9223372036854775808<=?N.of_nat j)=false) by(apply N.leb_gt;lia).
rewrite Small in L;destruct(9223372036854775808<=?w2n n) in L;lia.
Qed.
Theorem count_publication_origin {F}(start init:state 64 F):mapped start ->
reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->
exists pub,reached Qz15.entry_call start receipt_alloc pub /\
follows_route publication_to_loop receipt_alloc pub (Seq tx_loop tx_loop_tail)init /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals pub)(strlit "ntx").
Proof.
intros M At;destruct array_loop_path as(Route & Slot).
destruct(recover_route _ _ _ _ start init Route (proj1 M) At) as(pub & Site & Steps).
exists pub;split;[exact Site|split;[exact Steps|exact(lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Site)) Steps)]].
Qed.
End Qzc95.

Module Qzc96.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2bd Qz2bc Qzd7 Qzaf Qzd Qzf Qz1e Qzc7 Qzd9 Qz2bb Qzb Qz12c Qz1d0 Qz1d1 Qz1e2 Qz208 Qz171 Qz1db.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz2be Qzc93 Qz9b Qz3d0 Qzc92 Qz9c Qzc4 Qz1d5 Qz96 Qz9d Qz171 Qz2c1 Qz258.
Import lemmas.
Lemma allocated_block_frontier {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(allocate_output,s)=(None,t) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\
arena_pointers t (heap_next hp(n2w 88)) fp sp /\ordered_arenas (heap_next hp(n2w 88)) fp sp /\
w2n hp+88<=w2n(heap_next hp(n2w 88)).
Proof.
intros M P O E;unfold allocate_output in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) P O L B) as (-> & Room & Ptr & Ok & _).
split;[cbn [set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(independent_global_arenas (set_locals(locals s) z) (strlit "bo") (ValWord hp) _ _ _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ptr).
- split;[exact Ok|exact Room].
Qed.
Lemma clearing_block_globals {F} (s t:state 64 F) bo:
code s=guest_table ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(clear_output,s)=(None,t) ->globals t=globals s.
Proof.
intros C Ptr A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
exact(proj1(clear_word_call s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look A Room Body)).
Qed.







Import Qz6f Qzeb Qz70 Qz76 Qzc Qz209 Qzb5 Qzbf Qz99.
Import Parameters SourceSemantics.
End Qzc96.

Module Qzc97.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz87a Qz87e Qz1e2 Qz3d5.
Import Qz1a0 Qz2be Qzc93 Qz208 Qzc96 Qz2ef Qz351 Qz509 Qzc92 Qz9c Qz9d Qzb Qzc4 Qz258 Qz12c Qz1d5 Qzd7.
Definition at_receipt_array(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "rcs")&&bool_decide(f=strlit "alloc")|_=>false end.
Definition allocation_route:=[seq_second;seq_second;binding_tail;seq_second].
Example block_array_path:unique_route allocation_route at_receipt_array output_init receipt_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_observer_external:forallb(excluded_entry alloc_output_mark arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_observer_init:forallb(excluded_entry alloc_output_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reached_array_publication_locals {F}(start u:state 64 F):mapped start -> base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz15.entry_call start receipt_alloc u ->
exists bo array n top,(exists init,reached Qz15.entry_call start output_init init /\heap_ptr_at init bo) /\has_word u(strlit "txs")array /\has_word u(strlit "ntx")n /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 24)%w /\gas_cell u bo 24=panSem.Word array /\
w2n bo+88<=w2n array /\w2n array+w2n(array_bytes n)<=w2n top /\heap_ptr_at u top /\w2n top<=w2n heap_limit.
Proof.
intros M B Saved Site.
destruct(recover_route _ _ _ _ start u block_array_path (proj1 M) Site) as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Stand & Pair).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O);pose proof(path_mapped _ _ _ _ M Begin) as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a)) by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b)) by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc) as(Bo & Pa & Oa & Gap).
assert(G:globals b=globals a) by(apply(clearing_block_globals a b bo (proj1(mapped_preserved _ _ _ _ Alloc Ms)) Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(heap_next bo(n2w 88)));lia|exact Clear]).
set(array:=heap_next bo(n2w 88)) in *.
assert(Pb:arena_pointers b array fp sp) by(unfold arena_pointers;rewrite G;exact Pa).
assert(Mb:mapped b) by(exact(mapped_preserved _ _ _ _ Clear (mapped_preserved _ _ _ _ Alloc Ms))).
destruct(installed_binding_edge [seq_second] at_receipt_array _ _ _ _ _ receipt_alloc b c (proj2(proj2 block_array_path)) (proj1 Mb) Ec) as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(count_bytes_read b vs Args) as(n & Ntx & ->);set(top:=heap_next array(array_bytes n)).
rewrite(proj1 Mb) in L;destruct(alloc_array_call _ _ _ _ (dec_clock b) mid array fp sp val (proj1 Mb) Pb Oa L Run) as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qz258.preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);change(globals(set_locals ls(dec_clock b))) with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid)) in *.
assert(Wrote:evaluate(tx_store,bound)=(None,d)) by(inversion Ed;subst;assumption).
assert(V:has_word bound(strlit "txs")array) by(unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(stored_word bound d _ (loc "txs") _ array (gas_address_eval bound _ _ 24 Gb) V Wrote) as(D & Value & _).
destruct(store_keeps_bindings _ _ _ _ Wrote) as(Ld & Gd).
exists bo,array,n,top;split;[exists s;exact(conj Begin(proj1 P))|];split;[unfold has_word;rewrite Ld;exact V|];split;[unfold has_word;rewrite Ld;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold heap_ptr_at;rewrite Gd;exact(proj1 Pm)|exact(proj1(proj2 Om))]]]]]].
Qed.
End Qzc97.

Module Qzc98.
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
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b Qz351.
Import Qz2be Qz3b0 Qz2c0.
Import extra.
Import option.
Import asm.
Import Qz2c1 Qzc96 Qzd7 Qz2bb Qz171 Qzc0 Qz5f8 Qz2e3 Qz24e Qz50a Qz9d Qz22.
Lemma environment_block_frontier {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(env_alloc,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\
arena_pointers t (heap_next hp(n2w 120)) fp sp /\ordered_arenas (heap_next hp(n2w 120)) fp sp /\
w2n hp+120<=w2n(heap_next hp(n2w 120)) /\memory t=memory s.
Proof.
intros M P O E;unfold env_alloc in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) P O L B) as (-> & Room & Ptr & Ok & Mem).
split;[cbn [set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(independent_global_arenas (set_locals(locals s) z) (strlit "be") (ValWord hp) _ _ _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ptr).
- split;[exact Ok|split;[exact Room|exact Mem]].
Qed.

Definition environment_stores:=match setup_after_alloc with Seq _ q=>q|_=>panLang.Skip end.
Definition clear_environment:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Var Global(strlit "be");panLang.Const(n2w 120)].
Definition earlier_environment_words(p:prog 64):=forall F(s t:state 64 F) be,mapped s ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Lemma environment_store_words off e:off<120 ->earlier_environment_words(panLang.Store(be_address off)e).
Proof. intros K F s t be M B Fit Run;split;[exact(proj2(store_keeps_bindings _ _ _ _ Run))|].
intros a Low;apply(store_above s t (be_address off) e (be+n2w off)%w (w2n be) M (eval_be_address s be off B));[rewrite frame_slot_offset by lia;lia|exact Run|lia]. Qed.
Lemma environment_seq_words p q:earlier_environment_words p ->earlier_environment_words q ->earlier_environment_words(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(seq_done _ _ _ _ Run) as(u & X & Y).
destruct(P F s u be M B Fit X) as(G & W);destruct(Q F u t be (mapped_preserved _ _ _ _ X M) ltac:(rewrite G;exact B) Fit Y) as(G' & W').
split;[congruence|intros a Low;rewrite W',W by exact Low;reflexivity]. Qed.
Definition environment_prefix:=before_mark(before_call "execute_block")environment_stores.
Lemma environment_prefix_words:earlier_environment_words environment_prefix.
Proof. repeat first[apply environment_seq_words|apply environment_store_words;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto]]. Qed.
Theorem before_execute_words {F}(s t:state 64 F) be fp sp:mapped s ->arena_pointers s be fp sp ->ordered_arenas be fp sp ->
evaluate(before_mark(before_call "execute_block")environment_setup,s)=(None,t) ->
forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Proof.
intros M P O Run a Low.
change(evaluate(Seq panLang.Skip(Seq env_alloc(Seq clear_environment environment_prefix)),s)=(None,t)) in Run.
destruct(seq_done _ _ _ _ Run) as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(seq_done _ _ _ _ R) as(b & Alloc & Rest).
destruct(seq_done _ _ _ _ Rest) as(c & Clear & Writes).
destruct(environment_block_frontier s b be fp sp M P O Alloc) as(B & _ & _ & Fit & Mem).
assert(Mb:=mapped_preserved _ _ _ _ Alloc M).
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call b mid 120 be pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 Mb) Look (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next be(n2w 120)));lia) Body) as(G & W).
destruct(environment_prefix_words F (set_locals(locals b)mid)t be (mapped_preserved _ _ _ _ Clear Mb) ltac:(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord be));rewrite G;exact B) ltac:(pose proof(w2n_lt(heap_next be(n2w 120)));lia) Writes) as(_ & Win).
rewrite Win by exact Low;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia].
Qed.
End Qzc98.

Module Qzc99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz30f Qz310 Qz248 Qz208 Qzc90 Qz33f Qz1d5.
Import Qz2c1 Qzc97 Qz351 Qzc93.
Definition execute_body_mark:=path_mark [declaration_tail;declaration_tail](path_mark allocation_route at_receipt_array).
Definition execute_name(f:mlstring):=bool_decide(f=strlit "execute_block").
Definition other_execute_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>execute_name f &&negb(bool_decide(p=exec_call))|_=>false end.
Example execute_entry_origins:
forallb(declaration_origin execute_body_mark execute_name)(functions guestAst)=true /\
forallb(excluded_entry (disallowed_parent execute_body_mark no_origin)(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry other_execute_call(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with |-context[?d (?left = ?right)] => let P := constr:(left = right) in destruct (d P);[reflexivity|congruence] end. Qed.
Lemma only_execute_call p args:calls_here p (strlit "execute_block") args ->
other_execute_call p=false ->p=exec_call /\args=[loc "si";loc "hdr"].
Proof.
destruct p;cbn [calls_here];try contradiction;intros [-> <-] Check;
unfold other_execute_call,execute_name in Check;change(bool_decide(strlit "execute_block"=strlit "execute_block")) with true in Check;rewrite Bool.andb_true_l in Check;
apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first [discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
End Qzc99.

Module Qzc9a.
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
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b Qz351.
Import Qz2be Qz3b0 Qz2c0.
Example count_read_path:unique_route [declaration_tail;declaration_tail] (path_mark allocation_route at_receipt_array) block_body output_init /\
slot_route(strlit "ntx")[seq_second;binding_tail;seq_second](Seq clear_output output_tail)=true.
Proof. split.
- vm_compute;repeat split;reflexivity.
- reflexivity.
Qed.
End Qzc9a.

Module Qzc9b.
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
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b Qz351.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Definition execute_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Definition execute_suffix:=Seq exec_call exec_tail.
Definition to_execute:=spine_route(before_call "execute_block")environment_setup.
Definition after_alloc_to_execute:=spine_route(before_call "execute_block")setup_after_alloc.
Example execute_from_setup:
unique_route [seq_first] execute_mark execute_suffix exec_call /\
unique_route to_execute (before_call "execute_block") environment_setup execute_suffix /\
spine_check to_execute (before_call "execute_block")(before_call "execute_block")environment_setup=true /\
slot_route(strlit "si")after_alloc_to_execute setup_after_alloc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzc9b.

Module Qzc9c.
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
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b Qz351.












Lemma active_loop_edges {F}(start head:state 64 F):reached Qz15.entry_call start tx_loop head ->
enters_loop tx_guard head=true ->reached Qz15.entry_call start tx_iteration (dec_clock head) /\
forall u,evaluate(tx_iteration,dec_clock head)=(None,u) ->reached Qz15.entry_call start tx_loop u.
Proof.
intros Site G;unfold enters_loop in G;destruct(eval head tx_guard) as [[[w]| | ]|] eqn:E;try discriminate G.
apply Bool.andb_true_iff in G as(Nz & Tick);apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0) by(intro Eq;subst;discriminate Nz).
split;[eapply reached_child;[exact Site|eapply while_body_run;eassumption]|intros u Run;eapply reached_child;[exact Site|eapply while_next_run;[exact E|exact W|exact Tick|exact Run|now left]]].
Qed.
End Qzc9c.

Module Qzc9d.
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
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz87a Qz87e Qz1e2 Qz3d5.
Import Qz3ce.
Definition decoder_entry_observer(p:prog 64):=match p with Dec k _ _ (Dec r _ _ _) =>bool_decide(k=strlit "tx") && bool_decide(r=strlit "rc")|_=>false end.
Example decoder_entry_external:forallb(excluded_entry decoder_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_entry_after_entry:forallb(excluded_entry decoder_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz15.entry_call start tx_decoder_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena decoder_entry_observer start u tx_decoder_body 0 decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qzc9d.

Module Qzc9e.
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
Import Qz3c6 Qz3cc.
Lemma before_tx_offset (tx a:word 64) d:
w2n tx+400<=dimword 64 ->w2n a+8<=w2n tx ->d<400 ->a<>(tx+n2w d)%w.
Proof. intros Fit Low Small Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.

Lemma installed_access_frame {F} (s t:state 64 F) tx hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(access_binding,s)=(None,t) ->
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(decoded_access_frame (set_locals ls(dec_clock s)) mid _ hp fp sp M P O Call) as (Frame & p & n & ws & -> & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result _ _ _ _ _ Tb Pair Body) as (_ & _ & _ & Clean).
change(memory last a=memory s a);rewrite(Clean a);try (apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|lia]).
apply(Frame (word_points_to a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
End Qzc9e.

Module Qzc9f.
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

Import Qz343 Qz1cc Qz1cb Qz9b Qzb0 Qz1d4 Qz3bb Qz258 Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca.
Import Qz1ce Qz1b8 Qz19d Qz13b Qzd5 Qz8b ProtectedGlobal Qz8e Qzb Qz76.
Definition blob_row:=list_decoder_body guestFn_decode_blob_hashes.
Definition blob_count:exp 64:=RField 1(loc "lst").
Definition blob_loop:=While(Cmp asm.Lower(loc "i")blob_count)blob_row.
Lemma blob_row_frame {F} (s t:state 64 F) buf i a:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "i")i ->
w2n buf+32*w2n i+32<=dimword 64 ->w2n a+8<=w2n buf ->
evaluate(blob_row,s)=(None,t) -> globals t=globals s /\memory t a=memory s a.
Proof.
intros C Buf Idx Room Below E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->.
pose proof(fixed_bytes_frame (set_locals ls(dec_clock s)) _ _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Copy & Advance);destruct(assignment_state _ _ _ _ Advance) as (x & _ & ->).
assert(B:has_word start(strlit "buf")buf) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(I:has_word start(strlit "i")i) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Idx).
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
assert(Addr:w2n(indexed_word buf i 32)=w2n buf+32*w2n i).
{ unfold indexed_word,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64)) with 32;rewrite (N.mod_small(w2n i*32)) by lia;rewrite N.mod_small by lia;lia. }
pose proof(Qz19d.copy_call_range start u (indexed_address(strlit "buf")(strlit "i")32) (loc "h") (Const(n2w 32))
(indexed_word buf i 32) 32 Cs (indexed_eval _ _ _ _ _ _ B I) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Addr;lia) Copy) as [_ Clean].
lazymatch type of Copy with evaluate(?pr,_)=_=>pose proof(Qzfe.globals_check_sound _ copy_globals_env pr eq_refl start u _ Cs Copy) as G end.
split;[exact(eq_trans G (f_equal snd Data))|exact(eq_trans(Clean a ltac:(left;rewrite Addr;lia)) (f_equal(fun mg=>fst mg a)Data))].
Qed.

Lemma blob_loop_frame {F} (s t:state 64 F) buf i count a:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "i")i ->
eval s blob_count=Some(ValWord count) ->w2n buf+32*w2n count<=dimword 64 ->
w2n a+8<=w2n buf ->evaluate(blob_loop,s)=(None,t) ->globals t=globals s /\ memory t a=memory s a.
Proof.
remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> C Buf I Count Room Below E;unfold blob_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body loc eval] in E;rewrite I in E;fold(eval s blob_count) in E;rewrite Count in E.
cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n count)) as [Lt|Ge];[|injection E as <-;auto].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(blob_row,dec_clock s)) as [[res|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound blob_row eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
destruct(blob_row_frame (dec_clock s) u buf i a C Buf I ltac:(lia) Below Step) as [G Mem].
pose proof(nested_stride_sound (strlit "i") blob_row 1 eq_refl (dec_clock s) i I) as Next;rewrite Step in Next.
assert(Bu:has_word u(strlit "buf")buf) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "buf") blob_row eq_refl _ _ _ Step Logic.I);exact Buf).
assert(Cu:eval u blob_count=Some(ValWord count)).
{ change(eval (dec_clock s) blob_count=Some(ValWord count)) in Count;cbn [blob_count loc eval] in Count|-*.
rewrite(Qz8e.framed_sound (strlit "lst") blob_row eq_refl _ _ _ Step Logic.I);exact Count. }
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock set_clock dec_clock] in Used.
destruct(IH(clock u) ltac:(lia) u t _ eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Bu Next Cu Room Below E) as [G' Mem'].
exact(conj(eq_trans G' G)(eq_trans Mem' Mem)).
Qed.

Definition blob_return:prog 64:=panLang.Return(panLang.RStruct[loc "buf";blob_count]).
Theorem blob_decoder_frame {F} (s t:state 64 F) ret hp fp sp a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n a+8<=w2n hp ->
evaluate(function_body guestFn_decode_blob_hashes,s)=(Some(panSem.Return ret),t) ->
exists p count next,ret=panSem.RStruct[ValWord p;ValWord count] /\w2n hp<=w2n p /\
w2n p+32*w2n count<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\memory t a=memory s a.
Proof.
intros M P0 O0 Low E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(bounded_slices_frame (set_locals ls(dec_clock s)) mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[blob_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval bound blob_count) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound blob_count=Some(ValWord n)) by (unfold bound,blob_count,loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq blob_loop blob_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) blob_loop) by (intros st fin val Q;exact(ordinary_or_raise_sound blob_loop eq_refl _ _ _ Q)).
destruct(seq_return_after blob_loop blob_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "buf")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(MapB:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry blob_count=Some(ValWord count)) by (unfold blob_count,loc in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Pf:has_word finish(strlit "buf")p) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "buf") blob_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish blob_count=Some(ValWord count)).
{ unfold blob_count,loc in *;cbn [eval] in Cnt |- *;rewrite(Qz8e.framed_sound (strlit "lst") blob_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(returned_expression _ _ _ _ Done) as V;cbn [blob_return eval OPT_MMAP loc] in V;fold(eval finish blob_count) in V;rewrite Pf,Nf in V;injection V as <-.
assert(Size:w2n(count*n2w 32)%w=w2n count*32).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*32<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room.
pose proof(w2n_lt (heap_next p(count*n2w 32)%w)) as Max.
destruct(blob_loop_frame entry finish p (n2w 0) count a (proj1 Map) P I Ne ltac:(lia) ltac:(lia) Loop) as (G & Stable).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [blob_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
exists p,count,(heap_next p(count*n2w 32)%w);split;[reflexivity|split;[lia|split;[lia|split;[|split;[exact Ok|]]]]].
- change(arena_pointers end_ (heap_next p(count*n2w 32)%w) fp sp);unfold arena_pointers;rewrite(f_equal snd Mem : globals end_=globals finish),G;exact Ptr.
- change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish),Stable.
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia.
Qed.
End Qzc9f.

Module Qzca0.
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
Import Qz3ca.
Theorem nonzero_access_arm {F} (s t:state 64 F) hp fp sp tx tag:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
has_word s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(optional_access,s)=(None,t) ->
installed_table t tx hp fp sp.
Proof.
intros M P O Tx Tag Nonzero Before E;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Tag in E.
cbn [ValWord asm.word_cmp] in E;rewrite (bool_decide_eq_false_2 _ Nonzero) in E.
change(evaluate(access_list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L.
assert(Pre:Qzc8.framed (set_locals ls(dec_clock s)) (set_locals ls(dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call) as (_ & _ & Pm & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
exact(access_binding_table bound last _ _ _ _ (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Pm O Tb Before Body).
Qed.





Import Qz3cc Qz8e.
Lemma other_tag_skips {F} (s:state 64 F) tag value arm:
has_word s(strlit "t")tag ->tag<>value ->
evaluate(If (Cmp asm.Equal(Var Local(strlit "t"))(Const value)) arm Skip,s)=(None,s).
Proof.
intros T Other;rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite T;cbn [ValWord asm.word_cmp].
rewrite (bool_decide_eq_false_2 _ Other);change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
End Qzca0.

Module Qzca1.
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

Import Qz343 Qz1cc Qz1cb Qz9b Qzb0 Qz1d4 Qz3bb Qz258 Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7.
Import Qz3ca.
Import Qz1ce Qz1b8 Qz19d Qz13b Qzd5 Qz8b ProtectedGlobal Qz8e Qzb Qz76.
Import Qzc9f Qz3cc Qz3c9 Qz255.
Definition blob_fields:prog 64:=Seq(Store(tx_slot 256)(RField 0(loc "bh")))
(Seq(Store(tx_slot 264)(RField 1(loc "bh")))(Assign Local(strlit "k")(increment(strlit "k")(n2w 2)))).
Lemma blob_fields_frame {F} (s t:state 64 F) tx p n a:
has_word s(strlit "tx")tx ->FLOOKUP(locals s)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]) ->
a<>(tx+n2w 256)%w ->a<>(tx+n2w 264)%w ->evaluate(blob_fields,s)=(None,t) ->
globals t=globals s /\memory t a=memory s a.
Proof.
intros Tx Pair N1 N2 E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & End).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
destruct(store_keeps_bindings _ _ _ _ A) as (Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B) as (_ & Gv).
assert(V:eval s (RField 0(loc "bh"))=Some(ValWord p)) by (cbn [eval loc];rewrite Pair;reflexivity).
assert(Tu:has_word u(strlit "tx")tx) by (unfold has_word;rewrite Lu;exact Tx).
assert(W:eval u (RField 1(loc "bh"))=Some(ValWord n)) by (cbn [eval loc];rewrite Lu,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tx) V A) as (_ & _ & Af).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tu) W B) as (_ & _ & Bf).
exact(conj(eq_trans Gv Gu)(eq_trans(Bf a N2)(Af a N1))).
Qed.
Theorem blob_arm_preserves {F} (s t:state 64 F) cell tx:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 3) ->
(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) -> evaluate(blob_arm,s)=(None,t) ->
protected_transition s t cell.
Proof.
intros M Tx Tag Outside E hp fp sp Ptr O Low.
change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match blob_arm with If _ a _=>a|_=>Skip end) Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval loc] in E;rewrite Tag in E.
change(evaluate(match blob_arm with If _ a _=>a|_=>Skip end,s)=(None,t)) in E.
destruct(seq_done _ _ _ _ E) as (a & Scalar & Tail).
destruct(seq_done _ _ _ _ Tail) as (b & Put & Rest).
destruct(signature_value _ _ _ _ (proj1 M) Tx Scalar) as (Ta & MG & val & V & Len).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact Ta).
assert(Gb:globals b=globals s) by exact(eq_trans(proj2(store_keeps_bindings _ _ _ _ Put))(f_equal snd MG)).
assert(Mb:mapped b) by exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Scalar M)).
assert(CleanB:memory b cell=memory s cell).
{ change(evaluate(signature_write 224,a)=(None,b)) in Put;unfold signature_write,tx_slot in Put;rewrite evaluate_eqn in Put;cbn [evaluate_body] in Put;rewrite(increment_eval _ _ _ _ Ta),V in Put.
cbn [ValWord] in Put;destruct(mem_stores (tx+n2w 224)%w (flatten val) (memaddrs a) (memory a)) as [m|] eqn:Write;[injection Put as <-|discriminate Put].
cbn [set_memory memory];rewrite(misses_words_sound _ _ _ _ _ _ (outside_words_miss tx 224 (flatten val) cell ltac:(rewrite Len;intros;apply Outside;lia)) Write);exact(f_equal(fun mg=>fst mg cell) MG). }
destruct(normal_bind _ _ _ _ _ _ _ Rest) as (vs & pc & ls & rt & val' & mid & last & _ & L & Call & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(bl:=st) in * end.
assert(Mbl:mapped bl) by exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Call Mb).
assert(Pb:arena_pointers b hp fp sp) by (unfold arena_pointers;rewrite Gb;exact Ptr).
rewrite(proj1 Mb) in L;destruct(protected_callee (strlit "tx_list_item") _ _ _ _ (set_locals ls(dec_clock b)) mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto) L Mb Call hp fp sp Pb O Low)
as (q & Pq & Oq & Grow & CleanL).
destruct(normal_bind _ _ _ _ _ _ _ Body) as (args & fn & ls' & sh & pair & z & u & _ & Look & Decode & Writes & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_blob_hashes")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_blob_hashes,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mbl) Fn Look) as ->.
destruct(blob_decoder_frame (set_locals ls'(dec_clock bl)) z pair q fp sp cell Mbl Pq Oq ltac:(lia) Decode)
as (p & n & next & -> & Mid & End & Pz & Oz & CleanD).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bh:=st) in * end.
assert(TxH:has_word bh(strlit "tx")tx) by (unfold bh,bl,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Pair:FLOOKUP(locals bh)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bh;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(blob_fields_frame bh u tx p n cell TxH Pair (Outside 256 ltac:(lia))(Outside 264 ltac:(lia)) Writes) as [Gu Cu].
exists next;split;[change(arena_pointers u next fp sp);unfold arena_pointers;rewrite Gu;exact Pz|split;[exact Oz|split;[lia|]]].
exact(eq_trans Cu(eq_trans CleanD(eq_trans CleanL CleanB))).
Qed.

Import Qzca0.
Lemma installed_after_blob {F} (s t:state 64 F) tx hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 3) ->w2n tx+400<=w2n hp ->
installed_table s tx hp fp sp ->evaluate(blob_arm,s)=(None,t) ->installed_table t tx hp fp sp.
Proof.
intros M Tx Tag Before (p & n & ws & B & Nn & Len & Size & Stored & next & Ptr & Ord & Start & Region) E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) ->
exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory t cell=memory s cell).
{ intros cell Low Outside;exact(blob_arm_preserves s t cell tx M Tx Tag Outside E next fp sp Ptr Ord Low). }
assert(Field:forall k,k<224 ->exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\gas_cell t tx k=gas_cell s tx k).
{ intros k K;apply Preserve.
- rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia.
- intros d Hd Eq;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia))) in Eq;lia. }
destruct(Field 208 ltac:(lia)) as (q & Q & Ok & Grow & F1);destruct(Field 216 ltac:(lia)) as (_ & _ & _ & _ & F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(transport_widths(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;lia)) as (Lo & Hi).
assert(Ne:forall d,224<=d<=264 ->row_field p(n2w j)<>(tx+n2w d)%w) by (intros d D Eq;rewrite Eq in Lo;rewrite frame_slot_offset in Lo by (pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi Ne) as (_ & _ & _ & _ & Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.
End Qzca1.

Module Qzca2.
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

Import Qz343 Qz1cc Qz1cb Qz9b Qzb0 Qz1d4 Qz3bb Qz258 Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7.
Import Qz3ca.
Import Qz1ce Qz1b8 Qz19d Qz13b Qzd5 Qz8b ProtectedGlobal Qz8e Qzb Qz76.
Import Qzc9f Qz3cc Qz3c9 Qz255.
Import Qzca1 Qzca0.
Definition located_widths {F} (s:state 64 F) tx:=exists p n ws,
gas_cell s tx 208=panSem.Word p /\gas_cell s tx 216=panSem.Word n /\
list.LENGTH ws=w2n n /\slots ws<=92274688 /\stored_widths(memory s)p 0 ws /\table_heap_location s tx p n /\
(forall j,w2n j<w2n n ->w2n tx+400<=w2n(row_field p j)).


Lemma same_located_widths {F} (s t:state 64 F) tx:memory_globals t=memory_globals s ->
located_widths s tx ->located_widths t tx.
Proof. intro MG;unfold located_widths,table_heap_location,arena_pointers,gas_cell;
rewrite(f_equal fst MG:memory t=memory s),(f_equal snd MG:globals t=globals s);auto. Qed.

Lemma typed_exit_located {F} (pre post last:state 64 F) ret hp fp sp tx tag:
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->
ret=ValWord tx /\located_widths last tx.
Proof.
intros M P O Tx Tag Typed Size Arm Run.
pose proof(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm) as Table.
pose proof(mapped_preserved _ _ _ _ Arm M) as Mp.
assert(Tp:has_word post(strlit "tx")tx) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in Run;destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run) as (b & Blob & Tail).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:has_word b(strlit "t")tag) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tagp).
assert(B:installed_table b tx hp fp sp).
{ destruct(classical_dec(tag=n2w 3)) as [->|Other];[exact(installed_after_blob _ _ _ _ _ _ Mp Tp Tagp Size Table Blob)|].
assert(SkipB:evaluate(blob_arm,post)=(None,post)) by (apply(other_tag_skips post tag (n2w 3));assumption);rewrite SkipB in Blob;injection Blob as <-;exact Table. }
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail) as (z & Auth & Done).
assert(Tz:has_word z(strlit "tx")tx) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
pose proof(mapped_preserved _ _ _ _ Blob Mp) as Mb.
assert(Z:installed_table z tx hp fp sp).
{ destruct(classical_dec(tag=n2w 4)) as [->|Other];[exact(authorized_table _ _ _ _ _ _ Mb Tb Tagb Size B Auth)|].
assert(SkipA:evaluate(tagged_arm,b)=(None,b)) by (apply(other_tag_skips b tag (n2w 4));assumption);rewrite SkipA in Auth;injection Auth as <-;exact B. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb)) as Cz.
destruct(signed_access_table z last tx hp fp sp ret Cz Tz Size Z Done) as (Val & _ & p & n & ws & Base & Count & Len & Bound & Stored).
destruct Z as (p0 & n0 & ws0 & P0 & N0 & _ & _ & _ & next & Ptr & Ord & Start & Region).
assert(Field:forall k,k<288 ->gas_cell last tx k=gas_cell z tx k).
{ intros k K;eapply(proj2(signature_record_outside z last tx ret (tx+n2w k)%w _ Cz Tz Done)).
Unshelve. intros d D Eq;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia))) in Eq;lia. }
rewrite(Field 208 ltac:(lia)),P0 in Base;injection Base as <-.
rewrite(Field 216 ltac:(lia)),N0 in Count;injection Count as <-.
split;[exact Val|exists p0,n0,ws;split;[rewrite Field by lia;exact P0|split;[rewrite Field by lia;exact N0|split;[exact Len|split;[exact Bound|split;[exact Stored|]]]]]].
split;[|intros j J;specialize(Region j J);lia].
exists next,fp,sp;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ Cz Tz Done);exact Ptr|split;[exact Ord|split;[lia|intros;apply Region;assumption]]].
Qed.
End Qzca2.

Module Qzca3.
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

Import Qz343 Qz1cc Qz1cb Qz9b Qzb0 Qz1d4 Qz3bb Qz258 Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7.
Import Qz3ca.
Import Qz1ce Qz1b8 Qz19d Qz13b Qzd5 Qz8b ProtectedGlobal Qz8e Qzb Qz76.
Import Qzc9f Qz3cc Qz3c9 Qz255.
Import Qzca1 Qzca0 Qzca2 Qz3ce.
Lemma access_dispatch_word {F} (s t:state 64 F):
evaluate(optional_access,s)=(None,t) ->exists tag,has_word s(strlit "t")tag.
Proof.
unfold optional_access;rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(FLOOKUP(locals s)(strlit "t")) as [[[w]| |]|] eqn:T;try discriminate.
intros _;exists w;exact T.
Qed.
End Qzca3.

Module Qzca4.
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
Import Qz3ce Qz34b.
Import Qze3 Qzc1 Qz2e3 Qz2bb Qz2bd Qzc0 Qz112 Qz8e.
Import alignment.
Definition tx_region_step {F} (pr:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
evaluate(pr,s)=(None,t) ->arena_pointers t hp fp sp /\
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Lemma region_read {F} p:read_only no_reads p=true ->@tx_region_step F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma region_store {F} off e:off<400 ->
@tx_region_step F (Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros a Low;eapply(store_above s t _ _ (tx+n2w off)%w (w2n tx) M (increment_eval _ _ _ _ T));[rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Lemma region_clear {F}:@tx_region_step F (Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]).
Proof.
intros s t tx hp fp sp M P O T A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & mid & Args & L & Run & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
destruct(clear_word_call s mid 400 tx pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 M) L A ltac:(pose proof(w2n_lt hp);lia) Run) as (G & Cells).
split;[change(arena_pointers mid hp fp sp);unfold arena_pointers;rewrite G;exact P|].
intros a Low;apply Cells;left;lia.
Qed.
Lemma region_seq {F} p q:Qz8e.framed tx_key p=true ->
@tx_region_step F p ->@tx_region_step F q ->@tx_region_step F (Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(framed_sound _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Pu O Tu A Room End) as (Pt & Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Lemma region_decl {F} key sh e p:key<>tx_key ->@tx_region_step F p ->@tx_region_step F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
apply(IH (set_var key v s) u tx hp fp sp M P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact A|exact Room|exact Run].
Qed.
Lemma region_if {F} e p q:@tx_region_step F p ->@tx_region_step F q ->@tx_region_step F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Lemma region_framed_call {F} key f args:@frame_call F f ->
@tx_region_step F(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qzc8.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Theorem checked_transaction_header {F}:@tx_region_step F (before_mark(binding_name "lst") after_tx_alloc).
Proof.
cbv [after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|apply region_clear|
apply region_seq;[reflexivity| |]|apply region_if|apply region_decl;[discriminate|]|apply region_framed_call;exact(@full_framed F)].
Qed.

Lemma field_read_frame {F} f args body rt:
FLOOKUP guest_table f=Some(args,(body,rt)) ->
(forall(s t:state 64 F) v,code s=guest_table ->evaluate(body,s)=(Some(panSem.Return v),t) ->memory_globals t=memory_globals s) ->
@frame_call F f.
Proof.
intros Fn Pure vs pc ls sh L orig s t hp fp sp v (M & O & P & Low & High) E.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(evaluate_invariants _ _ _ _ E) as (Dom & _ & Be & _).
pose proof(Pure _ _ _ (proj1 M) E) as Same;unfold memory_globals in Same;injection Same as Mem G.
split;[exact(mapped_preserved _ _ _ _ E M)|split;[exact O|split;[unfold arena_pointers;rewrite G;exact P|split]]].
- apply(region_chain _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a H;rewrite Mem;exact(High a H).
Qed.
Import Qz3c8.
Lemma scalar_value_frame {F}:@frame_call F(strlit "tx_scalar_u256").
Proof. eapply(field_read_frame _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_tx_scalar_u256)(Comb[One;One;One;One]));[vm_compute;reflexivity|exact signature_scalar_preserves]. Qed.
Lemma scalar_word_frame {F}:@frame_call F(strlit "tx_scalar_word").
Proof.
assert(S:@frame_call F(strlit "tx_scalar_item")).
{ eapply(field_read_frame _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_tx_scalar_item)(Comb[One;One]));[vm_compute;reflexivity|exact scalar_decoder_preserves]. }
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (function_body guestFn_tx_scalar_word) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_scalar_word body];rlp_frame_effect S.
Qed.
Lemma to_item_frame {F}:@frame_call F(strlit "tx_to_item").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_tx_to_item) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_to_item body];rlp_frame_effect (@item_framed F).
Qed.
Lemma bytes_item_frame {F}:@frame_call F(strlit "tx_bytes_item").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_tx_bytes_item) (Comb[One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_bytes_item body];rlp_frame_effect (@item_framed F).
Qed.
Lemma region_bind {F} key shape f args q:key<>tx_key ->@frame_call F f ->@tx_region_step F q ->
@tx_region_step F(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qzc8.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call) as (Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid)) in *.
assert(Tb:has_word bound tx_key tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body) as (Pt & Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as (_ & H & H' & _);lia].
Qed.
Theorem checked_transaction_fields {F}:@tx_region_step F (before_mark mark_access after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name mark_access rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|
apply region_seq;[reflexivity| |]|apply region_if|apply region_decl;[discriminate|]|
apply region_framed_call;first [exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]|
apply region_bind;[discriminate|exact(@bytes_item_frame F)|]].
Qed.
End Qzca4.

Module Qzca5.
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
Import Qz3ce Qz34b.
Import Qze3 Qzc1 Qz2e3 Qz2bb Qz2bd Qzc0 Qz112 Qz8e.
Import alignment.
Import Qzca4 Qz3c6.
Lemma region_at_mark {F} mark q (u:state 64 F) p s tx hp fp sp:
caller_path mark q u p s ->@tx_region_step F(before_mark mark p) ->
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
arena_pointers u hp fp sp /\forall a,w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx A Room;destruct(before_mark_state _ _ _ _ _ Path) as (t & E & Mg).
destruct(Check _ _ _ _ _ _ M P O Tx A Room E) as (Pt & Cells).
unfold arena_pointers in *;rewrite <-(f_equal snd Mg:globals t=globals u),<-(f_equal fst Mg:memory t=memory u);auto.
Qed.
Theorem rlp_fields_frame {F} (s t:state 64 F) tx fp sp ret:
mapped s ->arena_pointers s tx fp sp ->ordered_arenas tx fp sp ->
evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists pre last hp,reached rlp_decoder s (Seq optional_access after_access) pre /\
evaluate(Seq optional_access after_access,pre)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\has_word pre tx_key tx /\arena_pointers pre hp fp sp /\
ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
forall frame,owned_below frame tx ->holds frame(memory s) ->holds frame(memory pre).
Proof.
intros M P O E.
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & _ & Bind1).
destruct(before_mark_state _ _ _ _ _ Path1) as (at_alloc & Cut & MG).
assert(Pure:read_only no_reads(before_mark(binding_name "tx")rlp_decoder)=true) by reflexivity.
pose proof(eq_trans(eq_sym MG)(read_only_sound _ (@no_reads_sound F) _ Pure _ _ _ (proj1 M) Cut)) as Ma0.
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
assert(Pa:arena_pointers a tx fp sp) by (unfold arena_pointers;rewrite(f_equal snd Ma0:globals a=globals s);exact P).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated tx fp sp v (proj1 Ma) Pa O L Alloc) as (-> & Room & P1 & O1 & AllocMem).
change(w2n tx+400<=w2n(heap_next tx(n2w 400))) in Room.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 O)))))) as Align.
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first tx_key tx) by (unfold first,has_word,tx_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
destruct(region_at_mark _ _ _ _ _ _ _ _ _ Path2 checked_transaction_header M1 P1 O1 T1 Align Room) as (Pb & Low1).
assert(Tb:has_word b tx_key tx) by (unfold has_word,tx_key;rewrite(Slots _ (or_introl eq_refl));exact T1).
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(bounded_slices_frame (set_locals params(dec_clock b)) mid _ _ _ out Mb Pb O1 Slices) as (n & -> & _ & SliceRoom & P2 & O2 & (_ & _ & Low2) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ (set_locals params(dec_clock b)) _ _ Slices Mb).
assert(T2:has_word second tx_key tx) by (unfold second,has_word,tx_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(checked_prefix_path _ _ _ _ after_slices_path _ _ _ _ _ R3 Body) as (pre & last & Path3 & R & Slots3 & End).
destruct(region_at_mark _ _ _ _ _ _ _ _ _ Path3 checked_transaction_fields M2 P2 O2 T2 Align ltac:(lia)) as (P3 & Low3).
assert(Tp:has_word pre tx_key tx) by (unfold has_word,tx_key;rewrite(Slots3 _ (or_introl eq_refl));exact T2).
exists pre,last,(heap_next (heap_next tx(n2w 400))(n2w(w2n n*16)));split;[exact R|split;[exact End|split]].
- destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (end2 & End2 & Mem2);rewrite Tail in End2;injection End2 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (end3 & End3 & Mem3);rewrite Body in End3;injection End3 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
rewrite SliceArgs in A';injection A' as <-.
assert(fn'=function_body guestFn_rlp_list_to_slices) by congruence;assert(params'=params) by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in Tail';rewrite Body in Tail';injection Tail' as <-.
exact(eq_trans Mem1(eq_trans Mem2 Mem3)).
- split;[exact Tp|split;[exact P3|split;[exact O2|split;[lia|]]]].
intros frame Fitted;apply(frame_below frame tx);[|exact Fitted];intros addr Low.
rewrite(Low3 addr Low);change(memory mid addr=memory s addr);rewrite(Low2 addr ltac:(lia)).
change(memory b addr=memory s addr);rewrite(Low1 addr Low);change(memory allocated addr=memory s addr).
rewrite AllocMem;exact(f_equal(fun mg=>fst mg addr)Ma0).
Qed.
End Qzca5.

Module Qzca6.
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
Import Qz3c6 Qz3cc.
Import Qzc9e Qzca1 Qzca0 Qzca3 Qzca5.
Lemma nonzero_access_frame {F} (s t:state 64 F) hp fp sp tx tag:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
has_word s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(optional_access,s)=(None,t) ->
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Tag Nz Fit E a Low;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Tag in E.
cbn [ValWord asm.word_cmp] in E;rewrite (bool_decide_eq_false_2 _ Nz) in E.
change(evaluate(access_list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L.
assert(Pre:Qzc8.framed (set_locals ls(dec_clock s)) (set_locals ls(dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call) as (_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
change(memory last a=memory s a);rewrite(installed_access_frame bound last _ _ _ _ (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Pm O Tb Fit Body a Low).
apply Below;destruct O as (_ & H & H' & _);lia.
Qed.

Theorem decoder_suffix_cell {F} (s t:state 64 F) tx hp fp sp ret a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate(Seq optional_access after_access,s)=(Some(panSem.Return ret),t) ->
exists final,arena_pointers t final fp sp /\ordered_arenas final fp sp /\w2n hp<=w2n final /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;destruct(returning_sequence optional_access after_access s t ret eq_refl E) as(post & Arm & End).
destruct(access_dispatch_word _ _ Arm) as(tag & Tag).
assert(Pass:exists next,arena_pointers post next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory post a=memory s a).
{ destruct(classical_dec(tag=n2w 0)) as[->|Nz].
- unfold optional_access in Arm;rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Tag in Arm.
change(evaluate(Skip,s)=(None,post)) in Arm;rewrite evaluate_eqn in Arm;injection Arm as <-;exists hp;split;[assumption|split;[assumption|split;reflexivity]].
- destruct(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm) as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Start & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|exact(nonzero_access_frame _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm a Low)]]]. }
destruct Pass as(next & Ptr & Ord & Grow & A).
assert(Away:forall d,d<400 ->a<>(tx+n2w d)%w) by(intros;apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
assert(Mp:=mapped_preserved _ _ _ _ Arm M).
assert(Tp:has_word post(strlit "tx")tx) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in End;destruct(returning_sequence blob_arm _ post t ret eq_refl End) as(b & Blob & Tail).
assert(B:exists q,arena_pointers b q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory b a=memory post a).
{ destruct(classical_dec(tag=n2w 3)) as[->|Other].
- exact(blob_arm_preserves _ _ _ _ Mp Tp Tagp ltac:(intros;apply Away;lia) Blob next fp sp Ptr Ord ltac:(lia)).
- change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match blob_arm with If _ arm _=>arm|_=>Skip end) Skip,post)=(None,b)) in Blob;rewrite(other_tag_skips post tag (n2w 3) _ Tagp Other) in Blob;injection Blob as <-;exists next;split;[assumption|split;[assumption|split;reflexivity]]. }
destruct B as(q & Q & Ok & Gq & MemB).
assert(Tb:has_word b(strlit "tx")tx) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:has_word b(strlit "t")tag) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tagp).
destruct(returning_sequence tagged_arm signature_fields b t ret eq_refl Tail) as(u & Auth & Sig).
assert(U:exists final,arena_pointers u final fp sp /\ordered_arenas final fp sp /\w2n q<=w2n final /\memory u a=memory b a).
{ destruct(classical_dec(tag=n2w 4)) as[->|Other].
- exact(authorizations_preserve_cell _ _ _ _ (mapped_preserved _ _ _ _ Blob Mp) Tb Tagb (Away 272 ltac:(lia)) (Away 280 ltac:(lia)) Auth q fp sp Q Ok ltac:(lia)).
- unfold tagged_arm,tag_test in Auth;rewrite(other_tag_skips b tag (n2w 4) _ Tagb Other) in Auth;injection Auth as <-;exists q;split;[assumption|split;[assumption|split;reflexivity]]. }
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mu:=mapped_preserved _ _ _ _ Auth (mapped_preserved _ _ _ _ Blob Mp)).
destruct U as(final & Pf & Ofn & Growth & U);exists final;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ (proj1 Mu) Tu Sig);exact Pf|split;[exact Ofn|split;[lia|]]].
rewrite(proj2(signature_record_outside _ _ _ _ a ltac:(intros;apply Away;lia) (proj1 Mu) Tu Sig)),U,MemB,A;reflexivity.
Qed.
End Qzca6.

Module Qzca7.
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
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b Qz351.
Import Qzc9c Qzc9d Qzca6 Qzca5 Qz3ca Qz3c4 Qzc8 ProtectedGlobal Qz258 Qz8e Qz1e.
Import Qz8a Qz208 Qz6f Qzeb Qz1e3.


Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Qz1d0.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End Qzca7.

Module Qzca8.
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
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b Qz351.
Import Qzc9c Qzc9d Qzca6 Qzca5 Qz3ca Qz3c4 Qzc8 ProtectedGlobal Qz258 Qz8e Qz1e.
Theorem decoder_prior_word {F}(s t:state 64 F) tx fp sp ret a:
mapped s ->arena_pointers s tx fp sp ->ordered_arenas tx fp sp ->w2n a+8<=w2n tx ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists final,arena_pointers t final fp sp /\ordered_arenas final fp sp /\w2n tx+400<=w2n final /\memory t a=memory s a.
Proof.
intros Ms P O Low Run.
destruct(transaction_decoder_call_frame _ _ _ Ms Run) as(entry & finish & Call & Me & Mi & Mo).
assert(Pe:arena_pointers entry tx fp sp) by(unfold arena_pointers;rewrite(f_equal snd Mi:globals entry=globals s);exact P).
destruct(rlp_fields_frame _ _ _ _ _ _ Me Pe O Call) as(pre & last & hp & At & Tail & Mg & Tx & Pp & Op & Fit & Frame).
pose proof(path_mapped _ _ _ _ Me At) as Mp.
destruct(decoder_suffix_cell _ _ _ _ _ _ _ a Mp Pp Op Tx Fit Low Tail) as(final & Pf & Ofn & Grow & Clean).
assert(Head:holds(word_points_to a(memory s a))(memory pre)).
{ apply Frame;[intros addr ->;exact Low|exact(f_equal(fun x=>fst x a) Mi)]. }
exists final;split;[unfold arena_pointers;rewrite(f_equal snd Mo:globals t=globals finish),(f_equal snd Mg:globals finish=globals last);exact Pf|].
split;[exact Ofn|split;[lia|rewrite(f_equal fst Mo:memory t=memory finish),(f_equal fst Mg:memory finish=memory last),Clean;exact Head]].
Qed.
End Qzca8.

Module Qzca9.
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
Import Qz3c6 Qz3cc.
Import Qzc9e Qzca1 Qzca0 Qzca3 Qzca5.
Import Qzca8 Qz3ce Qzc1 Qza2.
Definition prior_heap {F}(orig s:state 64 F)(floor fp sp:word 64):=mapped s /\
exists hp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n floor<=w2n hp /\
forall a,w2n a+8<=w2n floor ->memory s a=memory orig a.
Definition prefix_program {F}(p:prog 64):=forall (orig s t:state 64 F) floor fp sp r,
prior_heap orig s floor fp sp ->evaluate(p,s)=(r,t) ->successful r ->prior_heap orig t floor fp sp.
Definition prefix_call {F} f:=forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table f vs=Some(p,(ls,rt)) ->
forall (orig s t:state 64 F) floor fp sp ret,prior_heap orig s floor fp sp ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->prior_heap orig t floor fp sp.
Lemma prefix_read {F} p:@preserves_data F p ->@prefix_program F p.
Proof.
intros Read orig s t floor fp sp r (M & hp & P & O & G & Cells) E _.
pose proof(Read _ _ _ (proj1 M) E) as Mg;split;[exact(mapped_preserved _ _ _ _ E M)|exists hp].
split;[unfold arena_pointers;rewrite(f_equal snd Mg:globals t=globals s);exact P|].
split;[exact O|split;[exact G|intros a Low;rewrite(f_equal fst Mg:memory t=memory s);apply Cells,Low]].
Qed.
Lemma prefix_seq {F} p q : @prefix_program F p -> @prefix_program F q -> @prefix_program F (Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [o u] eqn:A;destruct o;[injection E as <- <-;exact (P _ _ _ _ _ _ _ Pre A ok)|exact (Q _ _ _ _ _ _ _ (P _ _ _ _ _ _ _ Pre A Logic.I) E ok)].
Qed.
Lemma prefix_dec {F} key shape e p : @prefix_program F p -> @prefix_program F (Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Pre A ok) end.
Qed.
Lemma prefix_bind_read {F} key shape fn args p :
@prefix_call F fn -> @prefix_program F p -> @prefix_program F (DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite (proj1 (proj1 Pre)) in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
pose proof (Read _ _ _ _ L orig (set_locals ls (dec_clock s)) z hp fp cap _ Pre B) as Post.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Post A ok) end.
Qed.
Lemma prefix_while {F} g p : @prefix_program F p -> @prefix_program F (While g p).
Proof.
intros P orig s;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[|injection E as <- <-;exact Pre].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [o u] eqn:A;pose proof (evaluate_clock _ _ _ _ A) as spent;cbn [clock dec_clock set_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I)|apply (IH (clock u) ltac:(lia) u eq_refl t hp fp cap r (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I) E ok)].
Qed.
Lemma decoder_prefix_call {F}:@prefix_call F (strlit "decode_transaction").
Proof.
intros vs p ls rt L orig s t floor fp sp ret (M & hp & P & O & G & Cells) D.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn ltac:(rewrite(proj1 M);exact L)) as ->.
assert(Z:w2n(n2w 0:word 64)+8<=w2n hp) by(destruct O as(Low & _);change sourceBase with 2701131776 in Low;change(8<=w2n hp);lia).
destruct(decoder_prior_word s t hp fp sp ret (n2w 0) M P O Z D) as(final & Pf & Ofn & Grow & _).
split;[exact(mapped_preserved _ _ _ _ D M)|exists final;split;[exact Pf|split;[exact Ofn|split;[lia|]]]].
intros a Low;destruct(decoder_prior_word s t hp fp sp ret a M P O ltac:(lia) D) as(_ & _ & _ & _ & W);rewrite W;apply Cells,Low.
Qed.
Definition version_read_env:=grant(strlit "tx_is_blob")(grant(strlit "memeq")no_reads).
Lemma version_read_sound {F}:@read_env F version_read_env.
Proof.
assert(M:@preserves_call F (strlit "memeq")) by(eapply(read_only_entry no_reads (strlit "memeq") [(strlit "a",One);(strlit "b",One);(strlit "n",One)] (function_body guestFn_memeq) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity]).
assert(B:@preserves_call F (strlit "tx_is_blob")) by(eapply(read_only_entry no_reads (strlit "tx_is_blob") [(strlit "tx",One)] (function_body guestFn_tx_is_blob) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity]).
exact(grant_sound _ _ (grant_sound _ _ no_reads_sound M) B).
Qed.
Theorem versioned_prefix {F}:@prefix_program F (function_body guestFn_is_valid_versioned_hashes).
Proof.
do 7 apply prefix_dec;apply prefix_seq.
- apply prefix_while,prefix_bind_read;[apply decoder_prefix_call|apply prefix_read,(read_only_sound version_read_env version_read_sound);vm_compute;reflexivity].
- apply prefix_read,(read_only_sound no_reads no_reads_sound);reflexivity.
Qed.
End Qzca9.

Module Qzcaa.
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
Import Qzca9 Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Definition input_count_layout {F}(s:state 64 F)(si:word 64):=exists hp fp sp pl,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.




Definition vvh_site:=match find_binding(strlit "vvh")attempt_body with Some b=>b|_=>panLang.Skip end.
Definition env_after_header_mark(p:prog 64):=match p with Seq panLang.Skip (Seq(panLang.Call(Some(Some(Global,k),None)) f _) _)=>bool_decide(k=strlit "be") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition vvh_to_header:=[binding_tail;seq_second;seq_second;seq_second].
Definition vvh_cont:=match vvh_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example count_validation_path:
unique_route [seq_second] env_after_header_mark validation_site environment_setup /\
unique_route vvh_to_header (before_call "validate_header") vvh_site validation_site /\
slot_route(strlit "si")vvh_to_header vvh_site=true /\
spine_check [seq_second;seq_second;seq_second](before_call "validate_header")(before_call "validate_header")vvh_cont=true /\
read_only no_reads (before_mark(before_call "validate_header")vvh_cont)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzcaa.

Module Qzcab.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Import Qz7c1 Qz7ba Qz7b9 Qz2a8 Qz3d6 Qz8a Qzb1 Qz1f Qz182 Qzb0.
Import Qz7c2.
Import Qz7c3 Qz3de Qz3d1 Qzd6 Qzc7 Qz99 Qz3c1 Qz2c1 Qz13b Qz20 Qza1.
Import Qz208 Qz1d4 Qz7c4.
Import Qz3d8 Qz402 Qz2c0 Qz7c5.
Import Qza22 Qza24 Qz3be Qz1a0 Qzd7 Qz2e9.
Import alignment.
Import Qz1e2 Qza25 Qz422 Qz648 Qz428 Qz424 Qz5e7 Qz3c6 Qz1ee Qz506 Qz507 Qz11.
Import Qza28 ProtectedGlobal Qz258 Qzaf Qzc4 Qzd Qz8e Qzc7.
Example header_frame_keys key:List.In key [strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key (preserves_key key 12)(function_body guestFn_header_hash)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem hash_header_call_frame {F}(s t:state 64 F) hdr dst hp fp sp st pad frontier out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "header_hash"[hdr;dst],s)=(None,t) ->
arena_pointers t hp fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n out ->memory t a=memory s a.
Proof.
intros M Ptr O Scratch Dest Ro Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Call & _ & ->).
cbn [OPT_MMAP] in Args;destruct(eval s hdr) as[v|] in Args;[|discriminate Args];rewrite Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "header_hash")=Some([(strlit "h",One);(strlit "out",One)],(function_body guestFn_header_hash,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Out:has_word entry(strlit "out")out) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_header_hash entry mid hp st pad frontier out ret M (proj1 Ptr) (proj1(proj2 O)) Scratch Out Ro Call) as(Hp & Frame).
assert(Keys:forall key,List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key)
by(intros key K;exact(full_globals_sound key _ (@preserves_key_sound F key 12) _ (header_frame_keys key K) entry mid _ (proj1 M) Call)).
destruct Ptr as(_ & Fp & Sp);destruct Scratch as(St & Pad & As & Ap & Gap & Room).
split;[split;[exact Hp|change(globals(set_locals(locals s)mid)) with(globals mid);rewrite !Keys by(simpl;auto);auto]|split].
- unfold keccak_scratch_layout;change(globals(set_locals(locals s)mid)) with(globals mid);rewrite !Keys by(simpl;auto);auto 8.
- intros a Above Low OutLow;apply(Frame(word_points_to a(memory s a)));[intros b ->;exact Low| |reflexivity].
unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [cells word_points_to];repeat split;intros b ->;lia.
Qed.
End Qzcab.

Module Qzcac.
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
Import Qz9f7 Qz342 Qz9ab Qz9f8 Qz9ca.
Example block_pointer_after_init:
forallb(Qz257.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzcac.

Module Qzcad.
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
Definition block_hash_allocation:=match find_binding(strlit "bh")attempt_body with Some p=>p|_=>panLang.Skip end.
Definition to_versioned:=[binding_tail;seq_second;binding_tail;seq_second;seq_second].
Definition compare_header_hash:=match block_hash_allocation with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition versioned_binding_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vvh")&&bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Example allocated_hash_route:
unique_route to_versioned versioned_binding_mark block_hash_allocation vvh_site /\
slot_route(strlit "si")to_versioned block_hash_allocation=true /\
spine_check [binding_tail;seq_second;seq_second] versioned_binding_mark versioned_binding_mark compare_header_hash=true /\
read_only version_read_env(before_mark versioned_binding_mark compare_header_hash)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_hash_count {F}(s:state 64 F) si:=exists hp fp sp pl st pad frontier,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\keccak_scratch_layout s st pad frontier /\
w2n frontier<=w2n si /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n frontier<=w2n(pl+n2w 40)%w /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.



Lemma layout_implies_input_count {F}(s:state 64 F) si:pre_hash_count s si ->input_count_layout s si.
Proof. intros(hp & fp & sp & pl & st & pad & fr & P & O & _ & _ & Hi & Obj & _ & Pi & Cell).
exists hp,fp,sp,pl;auto 7. Qed.
End Qzcad.

Module Qzcae.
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
Import Qz3b0.
Import Qzcad Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e.
Definition header_buffer_mark(p:prog 64):=match p with
|DecCall k One f _ (Seq (panLang.Call _ h _) _) =>bool_decide(k=strlit "bh" /\f=strlit "alloc" /\h=strlit "header_hash")|_=>false end.
Example early_buffer_exclusion:forallb(excluded_entry header_buffer_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_header_buffer {F} a b(s u:state 64 F):code s=guest_table ->excludes_site header_buffer_mark early_calls a=true ->
reached(Seq a b)s block_hash_allocation u ->exists t,evaluate(a,s)=(None,t) /\reached b t block_hash_allocation u.
Proof.
intros C Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_buffer_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem header_buffer_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached Qz15.entry_call s block_hash_allocation u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x block_hash_allocation u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_header_buffer first_initializer _ entry u C eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_header_buffer sha_start _ a u Ca eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_header_buffer sponge_start _ b u Cb eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
Theorem header_buffer_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start block_hash_allocation s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B Prior Saved At Cut.
eapply(paired_source_arena header_buffer_mark start s block_hash_allocation lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity].
Qed.
End Qzcae.

Module Qzcaf.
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
Definition system_route_through(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=guest_table ->reached from s sysbody sys ->
exists t,follows_route ds from s target t /\reached target t sysbody sys.
Lemma system_route_seq ds a b target:system_body_marker(Seq a b)=false ->excludes_site system_body_marker outside_system a=true ->
system_route_through ds b target ->system_route_through(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:system_body_marker sysbody=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists; eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma system_route_bound ds key sh f args q target:outside_system f=true ->
system_route_through ds q target ->system_route_through(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ C E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ C Edge) No Tail);discriminate.
- destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma system_route_stop p:system_route_through [] p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem system_crosses_versioned:system_route_through to_versioned block_hash_allocation vvh_site.
Proof. unfold to_versioned;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]|apply system_route_bound;[reflexivity|]]. Qed.
Theorem system_crosses_validation:system_route_through vvh_to_header vvh_site validation_site.
Proof. unfold vvh_to_header;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]|apply system_route_bound;[reflexivity|]]. Qed.
End Qzcaf.

Module Qzcb0.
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
Import Qza28 Qz507 Qz422.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Definition validation_buffer:=match find_binding(strlit "tmp")header_body with Some p=>p|_=>panLang.Skip end.
Definition parent_digest_suffix:=match validation_buffer with
|DecCall _ _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>panLang.Skip end.
Definition digest_compare:=match parent_digest_suffix with Seq _ (Seq q _)=>q|_=>panLang.Skip end.
Example validation_digest_checks:
framed(strlit "mark")digest_compare=true.
Proof. vm_compute;auto. Qed.
Theorem parent_digest_exit {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->
evaluate(parent_digest_suffix,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(returning_sequence (discard "header_hash"[loc "parent";loc "tmp"]) _ s t ret eq_refl Run) as(u & Hash & Rest).
destruct(hash_header_call_frame s u (loc "parent")(loc "tmp") hp fp sp st pad frontier tmp M P O Sc Tmp Fit Hash) as(Pu & Su & Words).
destruct(returning_sequence digest_compare _ u t ret eq_refl Rest) as(v & Cmp & After).
destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ v t ret eq_refl After) as(r & Release & Exit).
destruct(after_raise_guard _ _ _ _ _ _ _ Exit) as(_ & End).
apply returned_empty_locals in End;subst t.
assert(C:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(proj1 M))).
destruct(returning_local_call u v (Some(strlit "eq")) (strlit "memeq") _ Cmp) as(pc & ls & sh & val & mid & (vs & _ & L & _) & Eval & Frame & _).
rewrite C in L.
pose proof(version_read_sound (strlit "memeq") eq_refl vs pc ls sh L (set_locals ls(dec_clock u)) mid _ C Eval) as Data.
assert(Same:memory_globals v=memory_globals u) by(exact(eq_trans(f_equal (@memory_globals F) Frame) Data)).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite(framed_sound _ _ validation_digest_checks _ _ _ Cmp Logic.I),(proj1(discard_done _ _ _ _ Hash));exact Mark).
destruct(release_mark_effect _ _ mark (eq_trans(evaluate_code_invariant _ _ _ _ Cmp)C) Mv Release) as(_ & Mem & Gr).
pose proof(f_equal fst Same) as Vm;pose proof(f_equal snd Same) as Vg;change(memory v=memory u) in Vm;change(globals v=globals u) in Vg.
destruct Pu as(_ & Fp & Sp);destruct Su as(St & Pad & Geom).
split;[unfold arena_pointers;change(globals(empty_locals r)) with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto|split].
- unfold keccak_scratch_layout;change(globals(empty_locals r)) with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto.
- intros a A B D;change(memory r a=memory s a);rewrite Mem,Vm;auto.
Qed.
End Qzcb0.

Module Qzcb1.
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
Import Qza28 Qz507 Qz422.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Import Qzcb0.
Definition empty_digest_suffix:=match validation_buffer with DecCall _ _ _ _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition empty_compare:=match empty_digest_suffix with Seq c _=>c|_=>panLang.Skip end.
Lemma release_raise_guard_skipped {F} g p eid arg (s t:state 64 F):
evaluate(If g (Seq p (Raise eid arg)) panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];destruct(eval s g) as[[[w]| |]|];try discriminate.
destruct(negb _);[intro Run;destruct(seq_done _ _ _ _ Run) as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn [evaluate_body] in Bad;destruct(FLOOKUP _ _),(eval u arg);try discriminate Bad;destruct(_ && _)%bool;discriminate Bad|rewrite (evaluate_eqn panLang.Skip);intro E;injection E as <-;reflexivity].
Qed.
Lemma returning_release_guard {F} g eid arg tail (s t:state 64 F) ret:
evaluate(Seq(If g (Seq(discard "heap_release"[loc "mark"])(Raise eid arg)) panLang.Skip) tail,s)=(Some(panSem.Return ret),t) ->
evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite (evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s)) as[[res|] u] eqn:B.
- injection E as -> ->;rewrite (evaluate_eqn(If _ _ _)) in B;cbn [evaluate_body] in B.
destruct(eval s g) as[[[w]| |]|];try discriminate B.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in B;discriminate B].
destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl B) as(z & _ & Bad).
rewrite evaluate_eqn in Bad;cbn [evaluate_body] in Bad;destruct(FLOOKUP _ _),(eval z arg);try discriminate Bad;destruct(_ && _)%bool;discriminate Bad.
- apply release_raise_guard_skipped in B;subst;exact E.
Qed.
Theorem empty_comparison_exit {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->
evaluate(empty_digest_suffix,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(returning_sequence empty_compare _ s t ret eq_refl Run) as(u & Cmp & Rest).
pose proof(returning_release_guard _ _ _ parent_digest_suffix u t ret Rest) as Tail.
destruct(returning_local_call s u (Some(strlit "eq")) (strlit "memeq") _ Cmp) as(pc & ls & sh & val & mid & (vs & _ & L & _) & Eval & Frame & Loc).
rewrite(proj1 M) in L.
pose proof(version_read_sound (strlit "memeq") eq_refl vs pc ls sh L (set_locals ls(dec_clock s)) mid _ (proj1 M) Eval) as Data.
assert(Same:memory_globals u=memory_globals s) by(exact(eq_trans(f_equal (@memory_globals F) Frame) Data)).
pose proof(f_equal fst Same) as Mem;pose proof(f_equal snd Same) as Gr;change(memory u=memory s) in Mem;change(globals u=globals s) in Gr.
destruct(parent_digest_exit u t hp fp sp st pad frontier tmp mark ret (mapped_preserved _ _ _ _ Cmp M) ltac:(unfold arena_pointers;rewrite Gr;exact P) O ltac:(unfold keccak_scratch_layout;rewrite Gr;exact Sc) ltac:(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Tmp) ltac:(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Mark) Fit Tail) as(A & B & W).
split;[exact A|split;[exact B|intros;rewrite W by assumption;rewrite Mem;reflexivity]].
Qed.
End Qzcb1.

Module Qzcb2.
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
Import Qza28 Qz507.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Import Qzcb0 Qzcb1 Qzd5 Qzd4 Qz8a Qz5e7 Qz424 Qz647 Qz3c6 Qz648 Qz422 Qz9c.
Definition validation_writes:=match validation_buffer with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition empty_hash_op:prog 64:=discard "keccak256"[loc "tmp";Const(n2w 1);Op asm.Add [loc "tmp";Const(n2w 32)]].
Definition buffer_globals:=List.map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Example empty_hash_keys key:List.In key buffer_globals -> call_global_check key (preserves_key key 8) empty_hash_op=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Theorem validation_buffer_frame {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "tmp")tmp ->has_word s(strlit "mark")mark ->w2n tmp+64<=dimword 64 ->
evaluate(validation_writes,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(seq_return_after _ _ s t ret (fun a b v R=>byte_assign_exit (StoreByte(loc "tmp")(Const(n2w 192))) eq_refl a b _ R) Run) as(u & Store & Rest).
destruct(returning_sequence empty_hash_op empty_digest_suffix u t ret eq_refl Rest) as(v & Hash & Tail).
destruct(byte_write_range (loc "tmp") _ s u tmp (w2n tmp) 1 Tmp ltac:(lia) Store) as(Lu & Gu & Byte).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Store M).
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Hash Mu).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals s)key)
by(intros key K;rewrite(full_globals_sound key _ (@Qz258.preserves_key_sound F key 8) empty_hash_op (empty_hash_keys key K) u v _ (proj1 Mu) Hash),Gu;reflexivity).
assert(Pv:arena_pointers v hp fp sp) by(unfold arena_pointers;rewrite !Keys by(simpl;auto);exact P).
assert(Sv:keccak_scratch_layout v st pad frontier) by(unfold keccak_scratch_layout;rewrite !Keys by(simpl;auto 6);exact Sc).
assert(Lv:locals v=locals s) by(exact(eq_trans(discard_call_locals _ _ _ _ Hash) Lu)).
destruct(empty_comparison_exit v t hp fp sp st pad frontier tmp mark ret Mv Pv O Sv ltac:(unfold has_word;rewrite Lv;exact Tmp) ltac:(unfold has_word;rewrite Lv;exact Mark) ltac:(lia) Tail) as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low Old;rewrite W by assumption.
transitivity(memory u a);[|apply Byte;left;exact Old].
destruct Sc as(St & Pad & As & Ap & Gap & Room).
set(out:=(tmp+n2w 32)%w).
assert(Pos:w2n out=w2n tmp+32) by(unfold out;apply frame_slot_offset;lia).
assert(Tu:has_word u(strlit "tmp")tmp) by(unfold has_word;rewrite Lu;exact Tmp).
apply(hash_call_word_length u v (loc "tmp")(Const(n2w 1))(Op asm.Add [loc "tmp";Const(n2w 32)]) st pad out 1 (proj1 Mu) ltac:(rewrite Gu;exact St) ltac:(rewrite Gu;exact Pad) (increment_eval _ _ _ _ Tu) eq_refl ltac:(vm_compute;reflexivity) As Ap ltac:(pose proof(w2n_lt pad);lia) ltac:(pose proof(w2n_lt frontier);lia) ltac:(lia) Hash (word_points_to a(memory u a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [cells word_points_to];repeat split;intros b ->;lia.
- reflexivity.
Qed.
End Qzcb2.

Module Qzcb3.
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
Import Qza28 Qz507 Qz422.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Import Qzcb0 Qzcb2 Qz3d4 Qz1e2 Qzb0 Qz1a0 Qza25 Qz30c.
Definition validation_mark:=match find_binding(strlit "mark")header_body with Some p=>p|_=>panLang.Skip end.
Theorem marked_validation_frame {F}(s t:state 64 F) hp fp sp st pad frontier ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->keccak_scratch_layout s st pad frontier ->
evaluate(validation_mark,s)=(Some(panSem.Return ret),t) ->
arena_pointers t hp fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Sc Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark (proj1 P) Read) as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & alloc & ps & sh & val & mid & end_ & Args & Find & Allocate & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;change(code marked) with(code s) in Find;rewrite(proj1 M) in Find.
destruct(alloc_array_call _ _ _ _ (dec_clock marked) mid hp fp sp val (proj1 M) P O Find Allocate) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
assert(Mb:mapped b) by exact(mapped_preserved _ (set_locals ps(dec_clock marked)) _ _ Allocate M).
assert(Tmp:has_word b(strlit "tmp")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mark:has_word b(strlit "mark")hp) by(unfold b,marked,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Sb:keccak_scratch_layout b st pad frontier).
{ destruct Sc as(St & Pad & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz258.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ Find (set_locals ps(dec_clock marked)) mid _ (proj1 M) Allocate);exact St
|rewrite(Qz258.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ Find (set_locals ps(dec_clock marked)) mid _ (proj1 M) Allocate);exact Pad]. }
set(next:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n next) in Fit.
destruct(validation_buffer_frame b end_ next fp sp st pad frontier hp hp ret Mb Pm Om Sb Tmp Mark ltac:(pose proof(w2n_lt next);lia) Tail) as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low;change(memory end_ a=memory s a);rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qzcb3.

Module Qzcb4.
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
Import Qza28 Qz507 Qz422.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Import Qzcb0 Qzcb2 Qz3d4 Qz1e2 Qzb0 Qz1a0 Qza25 Qz30c.
Import Qz7f8 Qz7f7 Qz1dd Qza0 Qz95 Qzcb3.
Definition division_writer f:=bool_decide(f=strlit "u256_to_digits") || bool_decide(f=strlit "digits_divmod").
Definition fee_primitive(p:prog 64):=match p with panLang.Primitive _ _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma primitive_frame_control {F} root(start:state 64 F) P p:fee_primitive p=true ->normal_frame root start P p.
Proof. destruct p;try discriminate;intros _ s t r R E Good Init;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
try solve[injection E as <- <-;exact Init];destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;exact Init. Qed.
Fixpoint fees_checked (depth:nat)(f:mlstring):bool:=
if division_writer f || bool_decide(f=strlit "trap_with") then true else match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>checked_frame_control fee_primitive (fees_checked d)p|None=>false end end.
Definition digest_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "mark") && bool_decide(f=strlit "heap_mark")|_=>false end.


Lemma fees_checked_sound {F} root(start:state 64 F) P d:
code start=guest_table ->returning_frame_calls root start P division_writer ->returning_frame_calls root start P (fees_checked d).
Proof.
intros C Writes;induction d as[|d IH];intros f vs p ls rt Safe L;cbn [fees_checked] in Safe;
destruct(division_writer f || bool_decide(f=strlit "trap_with")) eqn:Leaf.
1,3:apply Bool.orb_true_iff in Leaf as[W|T];[exact(Writes _ _ _ _ _ W L)|apply bool_decide_spec in T;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _ (trap_excludes_return _ _ _ Run))].
- discriminate Safe.
- destruct(FLOOKUP guest_table f) as[[args [b sh]]|] eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(checked_normal_frame_control root start P C fee_primitive (fees_checked d) IH (primitive_frame_control root start P) b Safe s t _ R Run Logic.I).
Qed.
End Qzcb4.

Module Qzcb5.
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
Import Qza28 Qz507 Qz422.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Import Qzcb0 Qzcb2 Qz3d4 Qz1e2 Qzb0 Qz1a0 Qza25 Qz30c.
Import Qz7f8 Qz7f7 Qz1dd Qza0 Qz95 Qzcb3.
Import Qzcb4.
Lemma fee_prefix_frame {F} (root:prog 64)(start:state 64 F) P:
code start=guest_table ->returning_frame_calls root start P division_writer ->
forall target u p s,caller_path digest_mark target u p s ->
reached root start p s ->checked_frame_control fee_primitive (fees_checked 9)(before_mark digest_mark p)=true ->
P(state_frame s) ->P(state_frame u).
Proof.
intros C Writers target u p s Path;induction Path;intros Reach Safe Initial;[exact Initial| | |].
- apply IHPath;[eapply reached_child;[exact Reach|eapply dec_run;eassumption]| |exact Initial].
cbn [before_mark] in Safe;rewrite H in Safe;exact Safe.
- cbn [before_mark] in Safe;rewrite H in Safe;cbn [checked_frame_control fee_primitive] in Safe;apply andb_true_iff in Safe as(A & B).
apply IHPath;[eapply reached_child;[exact Reach|eapply seq_right_run;eassumption]|exact B|].
eapply(checked_normal_frame_control root start P C fee_primitive (fees_checked 9) (fees_checked_sound root start P 9 C Writers)(primitive_frame_control root start P) a A s mid None);[eapply reached_child;[exact Reach|apply seq_left_run]|exact H0|exact Logic.I|exact Initial].
- cbn [before_mark] in Safe;rewrite H in Safe;cbn [checked_frame_control fee_primitive] in Safe;apply andb_true_iff in Safe as(A & B).
apply IHPath;[eapply reached_child;[exact Reach|eapply continuation_run;eassumption]|exact B|].
destruct H0 as(vs & Args & L & Cl);pose proof(path_code _ _ C _ _ Reach) as Code;rewrite Code in L.
eapply(fees_checked_sound root start P 9 C Writers f vs pc ls rt A L (set_locals ls(dec_clock s)) mid v);[eapply reached_child;[exact Reach|eapply bound_run with (rt:=rt);exists vs;rewrite Code;repeat split;assumption]|exact H1|exact Initial].
Qed.
Example installed_header_fee_prefix:
prefix_target digest_mark [] header_body=Some validation_mark /\
checked_frame_control fee_primitive (fees_checked 9)(before_mark digest_mark header_body)=true.
Proof. vm_compute;auto. Qed.
End Qzcb5.

Module Qzcb6.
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
Import Qza28 Qz507 Qz422.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Import Qzcb0 Qzcb2 Qz3d4 Qz1e2 Qzb0 Qz1a0 Qza25 Qz30c.
Import Qz7f8 Qz7f7 Qz1dd Qza0 Qz95 Qzcb3.
Import Qzcb4.
Import Qzcb5 Qzcad.
Import ProtectedGlobal Qz258.
Lemma versioned_keccak_slots key:List.In key [strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key (preserves_key key 14)(function_body guestFn_is_valid_versioned_hashes)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
End Qzcb6.

Module Qzcb7.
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
Theorem system_versioned_table_frame_with_route {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz15.entry_call start vvh_site t /\reached block_hash_allocation s vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys (floor & Ptr & Low & Cap) Tab Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(system_crosses_versioned F s sys (proj1 Ms) Sys)as(t & Path & End).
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
+ split;[exact Si|split;[exact Keep|]].
apply(sponge_block_table_frame s t hdr hdr Tab (N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Ms To));exact(eq_sym(proj2 Ms))|exact Keep].
rewrite Gt;transitivity(FLOOKUP(globals b)(strlit "bs")).
* exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(discard "header_hash"[loc "hdr";loc "bh"],b)(proj1 Mb) eq_refl _ _ Hash).
* change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
exact(Qz258.preserves_key_sound (strlit "bs") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run).
Qed.

Theorem system_versioned_table_frame {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz15.entry_call start vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(system_versioned_table_frame_with_route start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)
as(t & Reach & _ & Path & Arenas & Credit & Si & Keep & Table).
exists t;exact(conj Reach(conj Path(conj Arenas(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem system_versioned_table {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz15.entry_call start vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(system_versioned_table_frame start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qzcb7.

Module Qzcb8.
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
Theorem system_validation_table_frame_with_route {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz15.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz15.entry_call start validation_site s /\reached vvh_site b validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\sponge_block_table s hdr.
Proof.
intros M V Sys (hp & fp & sp & Ptr & Order) (floor & Hp & Low & High) Table;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(system_crosses_validation F b sys (proj1 Mb) Sys)as(s & Steps & End).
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
split;[exact Si|split;[intros;rewrite Mem;apply Cells;lia|]].
apply(sponge_block_table_frame b s hdr hdr Table (N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Mb To));exact(eq_sym(proj2 Mb))|intros;rewrite Mem;apply Cells;lia].
rewrite Gl;exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(function_body guestFn_is_valid_versioned_hashes,entry)(proj1 Mb) eq_refl _ _ Run).
Qed.

Theorem system_validation_table_frame {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz15.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz15.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\sponge_block_table s hdr.
Proof.
intros M V Sys Arenas Floor Tab.
destruct(system_validation_table_frame_with_route start b sys hdr M V Sys Arenas Floor Tab)
as(s & Reach & _ & Path & A & Credit & Si & Keep & Table).
exists s;exact(conj Reach(conj Path(conj A(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem system_validation_table {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz15.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz15.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr.
Proof.
intros M V Sys A Floor Tab.
destruct(system_validation_table_frame start b sys hdr M V Sys A Floor Tab)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qzcb8.

Module Qzcb9.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81.
Theorem initialized_system_validation_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists s hdr,reached Qz15.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_validated_header_return input ctxt s0 k sys D Sys)as(h & hdr & ret & fin & Bind & At & End & Floor & Produce).
specialize(Produce lower Cut Prior Saved).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(reached(Seq panLang.Skip block_hash_allocation)out (function_body guestFn_process_unchecked_system_transaction)sys)in End.
destruct(system_scan_sequence panLang.Skip block_hash_allocation out sys eq_refl eq_refl (proj1(path_mapped _ _ _ _ M At)) End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(system_versioned_table start out sys hdr lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit) Next Floor Produce Prior Saved Cut)as(v & Visit & Rest & Av & Fv & Tv).
destruct(system_validation_table start v sys hdr M Visit Rest Av Fv Tv)as(last & Reach & Tail & A & F & T).
exists last,hdr;auto 8.
Qed.
End Qzcb9.

Module Qzcba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzf Qz1d0 Qz1dd Qz163 Qza1 Qza2 Qz1de Qz95 Qz1df Qzb Qz8b Qzed.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qz1e0.
Import Qz797 Qz1e3 Qz2ee Qz96 Qz798.






Section Workspace.
Context {F:Type} (root:prog 64) (start:state 64 F) (ws:N).






End Workspace.
End Qzcba.

Module Qzcbb.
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
Import Qza28 Qz507 Qz422.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Import Qzcb0 Qz3d4 Qz1e2 Qzb0 Qz1a0 Qza25 Qz30c.
Import Qz7f8 Qz7f7 Qza0 Qz95 Qzcb3.
Import Qzcb4.
Import Qzcb5 Qzcad.
Import Qzcba Qz1dd Qzcb2.


Example digit_writer_keys f key:division_writer f=true ->List.In key buffer_globals ->preserves_key key 9 f=true.
Proof. unfold division_writer;intros A K;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst;
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
End Qzcbb.

Module Qzcbc.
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

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz2c1 Qzc4 Qz849 Qz257 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820 Qz12c.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311 Qz1d1 Qz428 Qzaf Qzed.

Import Qz9e2 Qz9fa Qz9e1 Qz9af Qz45e Qz2ef Qz4b6 Qz432.
Import Qz9fb Qzc2c Qz7a5.
Theorem state_init_after_digits {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->reached Qz15.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs ws,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals t)workspace_key=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Proof.
intros M Base Zero Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_record_digit_workspace start u block_creation M Base Zero eq_refl Visit)as(ws & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(run_keeps_key _ _ workspace_table_checked (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) eq_refl _ _ Init);cbn [snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
End Qzcbc.

Module Qzcbd.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz45e Qz9fa.
Import Qza02 Qzcbc Qz7a6 Qz7a5 Qz9fb Qz9b0 Qz342 Qz9f7 Qz34e Qz2c1.
Definition block_after_digits {F}(s:state 64 F):=exists bs ws,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)workspace_key=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Theorem initialized_block_after_digits input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start initialized_attempt_tail st ->block_after_digits st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz15.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_digits start _ _ _ M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) E Run).
Qed.
Example validation_after_init_checked:
forallb(cut_entry tail_marker (before_call "validate_header") safe_before_init)(functions guestAst)=true /\
before_cut tail_marker (before_call "validate_header") safe_before_init Qz15.entry_call=true /\
before_cut tail_marker (before_call "validate_header") safe_before_init validation_site=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_validator_after_digits input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start validation_site s ->block_after_digits s.
Proof.
intros D start Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Reach)as(bs & ws & B & W & Room).
pose proof(path_code _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B|].
split;[rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qzcbd.

Module Qzcbe.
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
Import Qza02.
Lemma sponge_block_table_owner_frame {F}(s t:state 64 F)(bs hp next:word 64):
sponge_block_table s hp ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(owner & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Ptr Grow G Dom Mem;rewrite Ptr in B;injection B as <-.
exists bs,tab;split;[rewrite G;exact Ptr|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qzcbe.

Module Qzcbf.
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
Import Qza28 Qz507 Qz422.
Import Qz822 Qz506 Qz8e Qzc4 Qz1ee.
Import Qzcb0 Qz3d4 Qz1e2 Qzb0 Qz1a0 Qza25 Qz30c.
Import Qz7f8 Qz7f7 Qza0 Qz95 Qzcb3.
Import Qzcb4.
Import Qzcad.
Import Qz1dd Qzcb2.
Import Qzcbb Qzcbd Qzcbe Qza02 Qz45e Qzcac Qz257 Qzcb5 Qzcba.
Definition header_digit_words {F}(s:state 64 F)(ws:word 64):=forall f (vs:list(panSem.v 64)) pc ls sh,division_writer f=true ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->forall u v rv,reached header_body s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->
forall a,w2n ws+640<=w2n a ->memory v a=memory u a.


Theorem returning_validation_words {F}(s t:state 64 F)(hdr:word 64) ws hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
header_digit_words s ws ->evaluate(header_body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hdr)(globals t) /\forall a,w2n ws+640<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Proof.
intros M Ptr Order Floor S Writes Run.
set(I:=fun u:state 64 F=>arena_pointers u hp fp sp /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=w2n hdr ->memory u a=memory s a).
assert(Writers:returning_frame_calls header_body s I division_writer).
{ intros f vs pc ls sh H L u v val R E (P & Sc & Old).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(Qz258.preserves_key_sound key 9 f (digit_writer_keys f key H K) vs pc ls sh L u v _ (path_code _ _ (proj1 M) _ _ R) E)).
unfold I,arena_pointers,keccak_scratch_layout in *;change(globals(state_frame v)) with(globals v).
rewrite !Keys by(simpl;auto 6);split;[exact P|split;[exact Sc|]].
intros a Low High;change(memory v a=memory s a);rewrite(Writes _ _ _ _ _ H L _ _ _ R E a ltac:(lia));exact(Old _ Low High). }
destruct installed_header_fee_prefix as(Route & Check).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ (reached_root header_body s) Run)as(u & last & Path & Reach & _ & End).
destruct(fee_prefix_frame header_body s I (proj1 M) Writers _ _ _ _ Path (reached_root _ _) Check ltac:(unfold I;auto 6))as(Pu & Su & Old).
destruct(marked_validation_frame u last hp fp sp _ _ _ ret (path_mapped _ _ _ _ M Reach) Pu Order Su End)as(Pl & Sc & Keep).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End)as(z & Body & Data);rewrite Run in Body;injection Body as <-.
pose proof(f_equal snd Data)as G;change(globals t=globals last)in G.
pose proof(f_equal fst Data)as Mem;change(memory t=memory last)in Mem.
split;[exists hp;rewrite G;split;[exact(proj1 Pl)|split;[exact Floor|exact(proj1(proj2 Order))]]|].
intros a A Above U;rewrite Mem,Keep by lia;exact(Old a A U).
Qed.
Theorem returning_validation_table {F}(s t:state 64 F)hdr bs ws hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n ws+640<=w2n bs ->sponge_block_table s hdr ->
header_digit_words s ws ->evaluate(header_body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros M Ptr Order Floor S B Room Tab Writes Run.
destruct(returning_validation_words s t hdr ws hp fp sp ret M Ptr Order Floor S Writes Run)as(H & Keep).
split;[exact H|apply(sponge_block_table_owner_frame s t bs hdr hdr Tab B (N.le_refl _))].
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(header_body,s)(proj1 M) eq_refl _ _ Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct Tab as(bs' & tab & B' & Slot & Base & _);rewrite B in B';injection B' as <-.
intros a A U;apply Keep;lia.
Qed.
End Qzcbf.

Module Qzcc0.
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
Import Qz3b0.
Import Qz2c1 Qzcad Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e.
Definition header_validation_mark:=before_call "validate_header".
Example early_validation_exclusion:forallb(excluded_entry header_validation_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_header_validation {F} a b(s u:state 64 F):code s=guest_table ->header_validation_mark(Seq a b)=false ->excludes_site header_validation_mark early_calls a=true ->
reached(Seq a b)s validation_site u ->exists t,evaluate(a,s)=(None,t) /\reached b t validation_site u.
Proof.
intros C Off Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[rewrite Eq in Off;discriminate Off|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_validation_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem header_validation_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached Qz15.entry_call s validation_site u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x validation_site u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_header_validation first_initializer _ entry u C eq_refl eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_header_validation sha_start _ a u Ca eq_refl eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_header_validation sponge_start _ b u Cb eq_refl eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qzcc0.

Module Qzcc1.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Theorem initialized_block_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists en out hdr ws,reached Qz15.entry_call start header_body en /\FLOOKUP(globals en)workspace_key=Some(ValWord ws) /\
reached Qz15.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
(header_digit_words en ws ->allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr).
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_system_validation_table input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & Visit & Next & (hp & fp & sp & P & O) & (floor & Ptr & Low & High) & T).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(initialized_validator_after_digits input ctxt s0 k s D Visit)as(bs & ws & B & W & Room).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz15.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
eexists en,_,hdr,ws;split;[exact At|split;[exact W|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
intro Words;exact(returning_validation_table en mid hdr bs ws hp fp sp rv Ms P O Low Sc B Room T Words Body).
Qed.
End Qzcc1.

Module Qzcc2.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.



















Definition scan_digit_address:=match digits_step with Seq(If(Cmp _ (panLang.Load _ a) _) _ _) _=>a|_=>Const(n2w 0) end.
End Qzcc2.

Module Qzcc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzd Qzf Qzb Qz8e Qza1 Qz163 Qz640 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition lower_frame {F} key limit p:=forall(s t:state 64 F) base r,
mapped s ->has_word s key base ->w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.

Fixpoint lower_check key (leaf:prog 64->bool) (pure:mlstring->bool) (p:prog 64) :=
if leaf p then true else match p with
| Seq h t=>framed key h && lower_check key leaf pure h && lower_check key leaf pure t
| If _ a b=>lower_check key leaf pure a && lower_check key leaf pure b
| Dec k _ _ t=>negb(bool_decide(key=k)) && lower_check key leaf pure t
| DecCall k _ f _ t=>negb(bool_decide(key=k)) && pure f && lower_check key leaf pure t
| _=>false end.

Lemma lower_check_sound {F} key limit leaf pure :
(forall p,leaf p=true ->@lower_frame F key limit p) ->
@read_env F pure -> forall p,lower_check key leaf pure p=true ->@lower_frame F key limit p.
Proof.
intros Leaf Pure p;induction p;intro Q;cbn [lower_check] in Q;
match type of Q with context [if leaf ?x then _ else _] =>
destruct(leaf x) eqn:B;[exact(Leaf _ B)|] end;try discriminate Q.
all:intros st t base r M K Room E a Low;apply andb_true_iff in Q as (First & Last);
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;reflexivity];match type of E with context [if ?b then _ else _]=>destruct b end;[|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:Sub;injection E as <- <-.
apply Bool.negb_true_iff in First;assert(Ne:key<>m) by (intro Eq;assert(Bb:bool_decide(key=m)=true) by (apply bool_decide_spec;exact Eq);congruence).
match type of Sub with evaluate(_,?entry)=_=>eapply(IHp Last entry _ base _ M ltac:(unfold has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K) Room Sub _ Low) end.
- apply andb_true_iff in First as (Slot & Head).
destruct(evaluate(p1,st)) as [o u] eqn:H.
pose proof(IHp1 Head _ _ _ _ M K Room H a Low) as Mem.
destruct o;[injection E as <- <-;exact Mem|].
rewrite(IHp2 Last u t base _ (mapped_preserved _ _ _ _ H M) ltac:(unfold has_word;rewrite(framed_sound _ _ Slot _ _ _ H Logic.I);exact K) Room E a Low);exact Mem.
- destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- apply andb_true_iff in First as (Diff & Ok).
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [o u] eqn:H.
pose proof(Pure _ Ok _ _ _ _ L (set_locals ls(dec_clock st)) _ _ (proj1 M) H) as Data.
assert(Mem:memory u=memory st) by exact(f_equal fst Data).
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;apply equal_f;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;apply equal_f;exact Mem].
destruct(evaluate(p,_)) as [o vstate] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?entry)=_=>set(child:=entry) in * end.
apply Bool.negb_true_iff in Diff;assert(Ne:key<>m) by (intro Eq;assert(Bb:bool_decide(key=m)=true) by (apply bool_decide_spec;exact Eq);congruence).
change(memory vstate a=memory st a);rewrite(IHp Last child vstate base _ (mapped_preserved _ _ _ _ H M) ltac:(unfold child,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K) Room T a Low);apply equal_f;exact Mem.
Qed.
End Qzcc3.

Module Qzcc4.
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
Definition pt:=strlit "pt".
Definition infinity_call:prog 64:=Call (Some(None,None)) (strlit "ec_set_infinity") [Var Local pt].
Lemma infinity_call_frame {F}:@lower_frame F pt 95 infinity_call.
Proof.
intros s t base r M K Room E a Low.
unfold infinity_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval] in E.
unfold has_word in K;rewrite K in E;cbn [option.OPTION_BIND] in E.
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
assert(D:FLOOKUP guest_table(strlit "ec_set_infinity")=Some([(pt,One)],(function_body guestFn_ec_set_infinity,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite D in L.
match type of L with (if ?test then _ else _)=_=>destruct test eqn:Shapes end.
2:discriminate L.
injection L as <- <- <-.
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(_, _)) as [o u] eqn:H.
match type of H with evaluate(_,?entry)=_=>set(child:=entry) in * end.
assert(P:has_word child pt base) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(point_initialiser_frame _ child u base o (or_introl eq_refl) M P ltac:(lia) H a Low) as Keep.
destruct o as [res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Definition is_infinity_call (p:prog 64):=match p with
|Call(Some(None,None)) f [Var Local k]=>bool_decide(f=strlit "ec_set_infinity") && bool_decide(k=pt)
|_=>false end.
Lemma is_infinity_call_spec p:is_infinity_call p=true ->p=infinity_call.
Proof.
destruct p;cbn [is_infinity_call];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x [|y ys]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Definition point_leaf (p:prog 64):bool :=
stores_at_offsets pt 95 p || (is_infinity_call p || arithmetic_body(arithmetic_function 5)p).
Lemma point_leaf_sound {F} p:point_leaf p=true ->@lower_frame F pt 95 p.
Proof.
unfold point_leaf;intros H;apply Bool.orb_true_iff in H as [Stores|Other].
- exact(stores_at_offsets_preserve_below pt 95 p Stores).
- apply Bool.orb_true_iff in Other as [I|Pure].
+ apply is_infinity_call_spec in I;subst p;apply infinity_call_frame.
+ intros s t base r M K Room E a Low.
exact(f_equal (fun x=>fst x a) (arithmetic_body_sound _ (@arithmetic_functions_sound F 5) _ Pure _ _ _ (proj1 M) E)).
Qed.
Theorem ec_double_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_double).
Proof.
apply(lower_check_sound pt 95 point_leaf (arithmetic_function 5) (@point_leaf_sound F) (@arithmetic_functions_sound F 5)).
vm_compute;reflexivity.
Qed.
End Qzcc4.

Module Qzcc5.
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
Definition point_call_contract {F} f :=
forall (base:word 64) vs body ls sh,lookup_code guest_table f (ValWord base::vs)=Some(body,(ls,sh)) ->
FLOOKUP ls pt=Some(ValWord base) /\ @lower_frame F pt 95 body.
Lemma forwarded_point {F} key f es : @point_call_contract F f ->
@lower_frame F key 95 (Call(Some(None,None))f (Var Local key::es)).
Proof.
intros Fn s t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval] in E;unfold has_word in K;rewrite K in E.
cbn [option.OPTION_BIND] in E;destruct(OPT_MMAP(eval s) es) as [vs|];[|injection E as <- <-;reflexivity].
cbn [option.OPTION_BIND] in E;rewrite(proj1 M) in E.
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:H;destruct(Fn _ _ _ _ _ L) as (Ptr & Frame).
pose proof(Frame (set_locals ls(dec_clock s)) u base o M Ptr Room H a Low) as Keep.
destruct o as [res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Lemma point_dispatch f params (b:prog 64) rt:
FLOOKUP guest_table f=Some(params,(b,rt)) ->forall (vs:list(v 64)) body ls sh,
lookup_code guest_table f vs=Some(body,(ls,sh)) ->
body=b /\ ls=(FEMPTY |++ list.ZIP (List.map fst params,vs)).
Proof.
intros D vs body ls sh L;unfold lookup_code in L;rewrite D in L.
match type of L with (if ?test then _ else _)=_=>destruct test end;[injection L as <- <- <-;auto|discriminate].
Qed.
Definition second_stage_point f:=bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_set_affine").
Lemma second_stage_contract {F} f:second_stage_point f=true ->@point_call_contract F f.
Proof.
intros Ok base vs body ls sh L;apply Bool.orb_true_iff in Ok as [Double|Affine].
- apply bool_decide_spec in Double;subst f.
assert(D:FLOOKUP guest_table(strlit "ec_double")=Some([(pt,One)],(function_body guestFn_ec_double,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->).
split;[destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|apply ec_double_frame].
- apply bool_decide_spec in Affine;subst f.
set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP guest_table(strlit "ec_set_affine")=Some([(pt,One);(strlit "x",wide);(strlit "y",wide)],(function_body guestFn_ec_set_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->).
split.
+ destruct vs as [|v [|w rest]];cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply (point_initialiser_frame _ _ _ _ _ (or_intror eq_refl));eassumption || lia.
Qed.

Definition forwarded_call (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::es)=>bool_decide(k=pt) && second_stage_point f
|_=>false end.
Lemma forwarded_call_sound {F} p:forwarded_call p=true ->@lower_frame F pt 95 p.
Proof.
destruct p;cbn [forwarded_call];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point,second_stage_contract,Ok.
Qed.
Definition affine_leaf p:=point_leaf p || forwarded_call p.
Lemma affine_leaf_sound {F} p:affine_leaf p=true ->@lower_frame F pt 95 p.
Proof. intro H;apply Bool.orb_true_iff in H as [A|B];[apply point_leaf_sound,A|apply forwarded_call_sound,B]. Qed.
Theorem ec_add_affine_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_add_affine).
Proof.
apply(lower_check_sound pt 95 affine_leaf (arithmetic_function 5) (@affine_leaf_sound F) (@arithmetic_functions_sound F 5)).
vm_compute;reflexivity.
Qed.
Theorem ec_to_affine_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_to_affine).
Proof.
apply(lower_check_sound pt 95 affine_leaf (arithmetic_function 7) (@affine_leaf_sound F) (@arithmetic_functions_sound F 7)).
vm_compute;reflexivity.
Qed.
End Qzcc5.

Module Qzcc6.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Definition order_header:=Seq pack_digits scan_pair.



Definition workspace_address (off:N):exp 64:=Op asm.Add[Var Global(strlit "u256_ws");Const(n2w off)].
Lemma workspace_address_eval {F} (s:state 64 F) ws off:
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->
eval s(workspace_address off)=Some(ValWord(ws+n2w off)%w).
Proof.
intros W;cbn [workspace_address eval OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w));rewrite(proj1 lemmas.WORD_ADD_0);reflexivity.
Qed.
End Qzcc6.

Module Qzcc7.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qzcc2 Qza1 Qza2 Qz8e Qz17.
Import lemmas.
Definition digit_slot(base:word 64)(i:N):=(base+n2w(8*i))%w.
Lemma scan_digit_at {F}(s:state 64 F) base i:
i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w(i+1)) ->
eval s scan_digit_address=Some(ValWord(digit_slot base i)).
Proof.
intros B P Num;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7) by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
cbn [scan_digit_address digits_step function_body guestFn_digits_len body eval OPT_MMAP];rewrite P,Num;reflexivity.
Qed.
Lemma positive_digit_step {F}(s:state 64 F) base i w:
i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w(i+1)) ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(digits_step,s)=(Some(panSem.Return(ValWord(n2w(i+1)))),empty_locals s).
Proof.
intros B P Num Dom Cell Nz;pose proof(scan_digit_at s base i B P Num) as A.
assert(Read:eval s(panLang.Load One scan_digit_address)=Some(ValWord w)).
{ cbn [eval];rewrite A;cbn [ValWord is_wf_shape];unfold mem_load;cbn [mem_load_f ValWord];destruct(classical_dec (pred_set.IN (digit_slot base i) (memaddrs s))) as[In|Out];[rewrite Cell;reflexivity|contradiction]. }
change digits_step with (Seq(If(Cmp asm.NotEqual (panLang.Load One scan_digit_address)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))Skip)(subtract_one(strlit "n"))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert(Test:eval s(Cmp asm.NotEqual (panLang.Load One scan_digit_address)(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ remember(panLang.Load One scan_digit_address) as expr in Read |- *;cbn [eval];rewrite Read;cbn [ValWord asm.word_cmp];rewrite bool_decide_eq_false_2 by exact Nz;reflexivity. }
rewrite Test,(evaluate_eqn(panLang.Return _));cbn [evaluate_body eval];rewrite Num;reflexivity.
Qed.
Definition digit_loop:=While(positive_guard(strlit "n"))digits_step.
Lemma scan_cannot_pass_digit {F}(s t:state 64 F) base i w n r:
code s=guest_table ->i<8 ->i<w2n n ->has_word s(strlit "p")base ->has_word s(strlit "n")n ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(digit_loop,s)=(r,t) -> (r=None \/exists v,r=Some(panSem.Return v)) ->
exists k,r=Some(panSem.Return(ValWord k)) /\i<w2n k.
Proof.
remember(clock s) as c;revert s n Heqc;induction c as[c IH] using(well_founded_induction N.lt_wf_0).
intros s n -> C B Above P Num Dom Cell Nz E OK.
assert(G:eval s(positive_guard(strlit "n"))=Some(ValWord(n2w 1))).
{ cbn [positive_guard eval];rewrite Num;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64)) with 0.
destruct(N.ltb_spec 0 (w2n n));[reflexivity|lia]. }
unfold digit_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G,fix_clock_evaluate in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E.
destruct(clock s=?0) eqn:Cl;[injection E as <- <-;destruct OK as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Cl].
destruct(evaluate(digits_step,dec_clock s)) as[[x|] u] eqn:Step.
- destruct(digits_step_exit (dec_clock s) u n x Num Step) as[->| ->];injection E as <- <-;[exists n;auto|destruct OK as[Bad|[v Bad]];discriminate].
- assert(Next:i+1<w2n n).
{ destruct(N.eq_dec (i+1)(w2n n)) as[Eq|Diff];[|lia].
assert(Slot:has_word (dec_clock s)(strlit "n")(n2w(i+1))) by(rewrite Eq,n2w_w2n;exact Num).
rewrite(positive_digit_step (dec_clock s) base i w B P Slot Dom Cell Nz) in Step;discriminate. }
pose proof(digits_effect (dec_clock s) n Num) as Delta;rewrite Step in Delta.
pose proof(evaluate_clock _ _ _ _ Step) as Time;change(clock u<=clock s-1) in Time.
apply(IH (clock u) ltac:(lia) u (n-n2w 1)%w eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) B).
+ rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n n);lia].
+ unfold has_word;rewrite(framed_sound (strlit "p") digits_step eq_refl _ _ _ Step Logic.I);exact P.
+ exact Delta.
+ rewrite(proj1(evaluate_invariants _ _ _ _ Step));exact Dom.
+ pose proof(read_only_sound no_reads no_reads_sound digits_step eq_refl (dec_clock s) u _ C Step) as Pure.
rewrite(f_equal fst Pure:memory u=memory (dec_clock s));exact Cell.
+ exact Nz.
+ exact E.
+ exact OK.
Qed.
Theorem nonzero_packed_length {F}(s t:state 64 F) base i w ret:
code s=guest_table ->i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w 8) ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(function_body guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists k,ret=ValWord k /\ i<w2n k<=8.
Proof.
intros C B P Num Dom Cell Nz Run.
destruct(digits_length_result s t (n2w 8) ret Num Run) as(k & -> & Hi).
exists k;split;[reflexivity|split;[|exact Hi]].
change(function_body guestFn_digits_len) with (Seq digit_loop (panLang.Return(Const(n2w 0)))) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(digit_loop,s)) as[[r|] u] eqn:L.
- injection Run as -> ->.
destruct(scan_cannot_pass_digit s t base i w (n2w 8) _ C B B P Num Dom Cell Nz L (or_intror(ex_intro _ _ eq_refl))) as(v & [= ->] & V);exact V.
- destruct(scan_cannot_pass_digit s u base i w (n2w 8) _ C B B P Num Dom Cell Nz L (or_introl eq_refl)) as(v & Bad & _);discriminate.
Qed.
End Qzcc7.

Module Qzcc8.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qzcc2 Qza1 Qza2 Qz8e Qz17.
Import lemmas.
Import Qzcc7 Qz96.
Definition packed_rhs i:exp 64:=let limb:=RField (i/2)(Var Local(strlit "a")) in
if N.odd i then panLang.Shift ast.Lsr limb (Const(n2w 32)) else Op asm.And [limb;Const(n2w 4294967295)].
Definition lane_mark i(p:prog 64):=match p with Seq(Store a _) _=>match fixed_offset(strlit "p")a with Some off=>off=?8*i|_=>false end|_=>false end.
Lemma pack_lane_schema i:i<8 ->exists a tail offsets,
prefix_target(lane_mark i)[strlit "p";strlit "a"](function_body guestFn_u256_to_digits)=Some(Seq(Store a(packed_rhs i))tail) /\
fixed_offset(strlit "p")a=Some(8*i) /\fixed_stores(strlit "p")tail=Some offsets /\
forallb(fun j=> (8*i<?j) && (j<=?56))offsets=true.
Proof.
intro B;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7) by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];eexists; eexists;eexists;repeat split;reflexivity.
Qed.
Theorem packed_digit_written {F}(s t:state 64 F) base i w ret:
i<8 ->w2n base+64<=dimword 64 ->has_word s(strlit "p")base ->eval s(packed_rhs i)=Some(ValWord w) ->
evaluate(function_body guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
memaddrs t(digit_slot base i) /\memory t(digit_slot base i)=panSem.Word w.
Proof.
intros B Room Base Value Run;destruct(pack_lane_schema i B) as(a & tail & offsets & Route & Addr & Stores & More).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ (reached_root _ s) Run) as(u & last & Path & R & Slots & End).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(orig & Total & Same);rewrite Run in Total;injection Total as <-.
destruct(return_after_store _ _ _ _ _ _ End) as(z & Write & Tail).
assert(P:has_word u(strlit "p")base) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Base).
assert(A:eval u(packed_rhs i)=Some(ValWord w)).
{ unfold packed_rhs in *;destruct(N.odd i);cbn [eval OPT_MMAP] in Value |- *;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact Value. }
destruct(stored_word _ _ _ _ _ _ (fixed_address _ _ _ _ _ Addr P) A Write) as(Dom & Written & _).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-(reached_domain _ _ _ _ R);exact Dom|].
rewrite(f_equal fst Same:memory t=memory last).
assert(Pz:has_word z(strlit "p")base) by(unfold has_word;rewrite(framed_sound (strlit "p")(Store a(packed_rhs i)) eq_refl _ _ _ Write Logic.I);exact P).
rewrite(fixed_stores_sound _ _ _ Stores z last base (digit_slot base i) (Some(panSem.Return ret)) Pz);[exact Written| |exact Tail].
intros j In Eq;apply forallb_forall with (x:=j) in More;[|exact In];apply andb_true_iff in More as(Lt & Le);apply N.ltb_lt in Lt;apply N.leb_le in Le.
apply(f_equal w2n) in Eq;unfold digit_slot in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qzcc8.

Module Qzcc9.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qzcc2 Qza1 Qza2 Qz8e Qz17.
Import lemmas.
Import Qzcc7 Qzcc8.
Definition limb_field j:=RField j (Var Local(strlit "a")):exp 64.
Lemma limb_halves {F}(s:state 64 F) j x:j<4 ->eval s(limb_field j)=Some(ValWord x) ->
eval s(packed_rhs(2*j))=Some(ValWord(n2w(w2n x mod 2^32))) /\
eval s(packed_rhs(2*j+1))=Some(ValWord(word_lsr x 32)).
Proof.
intros B V;assert(Shape:packed_rhs(2*j)=Op asm.And[limb_field j;Const(n2w 4294967295)] /\packed_rhs(2*j+1)=panLang.Shift ast.Lsr (limb_field j)(Const(n2w 32))).
{ assert(j=0 \/j=1 \/j=2 \/j=3) by lia;destruct H as[->|[->|[->| ->]]];split;reflexivity. }
destruct Shape as[-> ->];split;cbn [eval OPT_MMAP];rewrite V;[|reflexivity].
change(Some(ValWord(word_and x(n2w 4294967295)))=Some(ValWord(n2w(w2n x mod 2^32)))).
unfold word_and;change(w2n(n2w 4294967295:word 64)) with (N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma nonzero_limb_has_digit {F}(s:state 64 F) j x:j<4 ->eval s(limb_field j)=Some(ValWord x) ->x<>n2w 0 ->
exists i w,i<8 /\eval s(packed_rhs i)=Some(ValWord w) /\w<>n2w 0.
Proof.
intros J E Nz;destruct(limb_halves s j x J E) as(Low & High).
destruct(decide(n2w(w2n x mod 2^32)=n2w 0:>word 64)) as[Z|N].
- exists (2*j+1),(word_lsr x 32);split;[lia|split;[exact High|]];intro Hz.
apply(f_equal w2n) in Z,Hz;rewrite w2n_lsr in Hz;change(w2n(n2w 0:word 64)) with 0 in Z,Hz.
rewrite w2n_n2w,N.mod_small in Z by (pose proof(N.mod_lt (w2n x)(2^32) ltac:(discriminate));change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in *;lia).
pose proof(N.div_mod (w2n x)(2^32) ltac:(discriminate)) as Parts;apply Nz;rewrite <-(n2w_w2n x) at 1;f_equal;lia.
- exists(2*j),(n2w(w2n x mod 2^32));split;[lia|auto].
Qed.
Theorem nonzero_packed_divisor {F}(s t:state 64 F) base j x ret:
j<4 ->eval s(limb_field j)=Some(ValWord x) ->x<>n2w 0 ->
w2n base+64<=dimword 64 ->has_word s(strlit "p")base ->
evaluate(function_body guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
exists i w,i<8 /\memaddrs t(digit_slot base i) /\memory t(digit_slot base i)=panSem.Word w /\w<>n2w 0.
Proof.
intros J E Nz Room P Run;destruct(nonzero_limb_has_digit s j x J E Nz) as(i & w & B & Value & Nonzero).
destruct(packed_digit_written s t base i w ret B Room P Value Run);exists i,w;auto.
Qed.
End Qzcc9.

Module Qzcca.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Definition divisor_nonzero {F}(s:state 64 F) key:=exists j x,j<4 /\eval s(RField j(Var Local key))=Some(ValWord x) /\x<>n2w 0.
End Qzcca.

Module Qzccb.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Definition divisor_wrapper:=function_body guestFn_u256_divmod.
Definition divisor_zero_guard:=match divisor_wrapper with Seq g _=>g|_=>panLang.Skip end.
Definition input_limb i:exp 64:=RField i (Var Local(strlit "b")).
Lemma passed_divisor_guard {F}(s t:state 64 F):
evaluate(divisor_zero_guard,s)=(None,t) ->divisor_nonzero s(strlit "b").
Proof.
change divisor_zero_guard with (If(Cmp asm.Equal (Op asm.Or [input_limb 0;input_limb 1;input_limb 2;input_limb 3])(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
destruct(eval s(input_limb 0)) as[a|] eqn:A;[|discriminate E].
destruct(eval s(input_limb 1)) as[b|] eqn:B;[|discriminate E].
destruct(eval s(input_limb 2)) as[c|] eqn:C;[|discriminate E].
destruct(eval s(input_limb 3)) as[d|] eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0)) as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0)) as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0)) as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0)) as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex) end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
End Qzccb.

Module Qzccc.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Definition packed_call_site:=match find_binding(strlit "r")divisor_wrapper with Some q=>q|_=>panLang.Skip end.
Definition packed_call_marker(p:prog 64):=match p with DecCall k _ f [_;Const w;Var Local b] _=>
bool_decide(f=strlit "digits_divmod") &&bool_decide(k=strlit "r") &&bool_decide(b=strlit "b") &&bool_decide(w=n2w 8)|_=>false end.
Definition wrapper_route:=[seq_second;binding_tail;seq_second;seq_second;declaration_tail;seq_second].
Example reached_pack_route:unique_route wrapper_route packed_call_marker divisor_wrapper packed_call_site /\
slot_route(strlit "b")wrapper_route divisor_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_denominator_nonzero {F}(start s:state 64 F):code start=guest_table ->
reached Qz15.entry_call start packed_call_site s ->divisor_nonzero s(strlit "b").
Proof.
intros C At;destruct reached_pack_route as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At) as(v & V & Path).
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ C _ _ V) Path) as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(divisor_zero_guard,v)=(None,u)) by(inversion Edge;subst;assumption).
destruct(passed_divisor_guard _ _ Selected) as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn [eval] in D |- *;rewrite Same;exact D|exact X]].
Qed.
End Qzccc.

Module Qzccd.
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

Import Qz1e0 Qz1df Qzc4 Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzb1 Qz1f Qz163 Qza1 Qz8e Qz8b Qz9c Qz22 Qz90 Qz17 Qz3c6.
Local Lemma normal_binding_shape {F} key sh f es tail (s t:state 64 F) vs pc ls rt val mid:
evaluate(DecCall key sh f es tail,s)=(None,t) ->OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh.
Proof.
intros R Args L D;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite Args,L in R;destruct(clock s=?0);[discriminate R|].
rewrite fix_clock_evaluate,D in R;destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as(X & _);apply bool_decide_spec in X;exact X|discriminate R].
Qed.
Definition quotient_cell(q j:word 64):=indexed_word q j 8.
Theorem short_round_frame {F}(s t:state 64 F) q j:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "j")j ->0<w2n j ->
evaluate(Seq(subtract_one(strlit "j"))short_division_rest,s)=(None,t) ->
has_word t(strlit "j")(j-n2w 1)%w /\has_word t(strlit "q")q /\
(exists k,has_word t(strlit "k")k) /\
forall addr,addr<>quotient_cell q (j-n2w 1)%w ->memory t addr=memory s addr.
Proof.
intros C Q J Pos Run;destruct(seq_done _ _ _ _ Run) as(u & Sub & Rest).
pose proof(countdown_running (strlit "j") short_division_rest s t j None eq_refl J Run (or_introl eq_refl)) as Jt.
destruct(assignment_state _ _ _ _ Sub) as(value & Read & ->).
pose proof(subtract_state (strlit "j") s j J) as Ju;rewrite Sub in Ju.
set(u:=set_var(strlit "j")value s) in *.
assert(Qu:has_word u(strlit "q")q) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
destruct(normal_bind _ _ _ _ _ _ _ Rest) as(vs & pc & ls & rt & val & z & end_ & Args & L & D & Tail & ->).
assert(Shape:shape_of val=Comb[One;One]) by(eapply normal_binding_shape;[exact Rest|exact Args|exact L|exact D]).
destruct(shaped_pair val Shape) as[a [b ->]].
assert(Pure:memory_globals z=memory_globals u).
{ exact(arithmetic_functions_sound 5 (strlit "div64by32") ltac:(vm_compute;reflexivity) vs pc ls rt ltac:(rewrite <-C;exact L) (set_locals ls(dec_clock u)) z _ C D). }
lazymatch type of Tail with evaluate(_,?en)=_=>set(en_:=en) in * end.
destruct(seq_done _ _ _ _ Tail) as(v & Store & Assign).
assert(Qe:has_word en_(strlit "q")q /\has_word en_(strlit "j")(j-n2w 1)%w) by(unfold en_,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Pair:FLOOKUP(locals en_)(strlit "qr")=Some(panSem.RStruct[ValWord a;ValWord b])) by(unfold en_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:eval en_(RField 0(local_arg "qr"))=Some(ValWord a)) by(cbn [local_arg eval];rewrite Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (indexed_eval en_ (strlit "q")(strlit "j") q (j-n2w 1)%w 8 (proj1 Qe)(proj2 Qe)) A Store) as(_ & _ & Frame).
destruct(assignment_state _ _ _ _ Assign) as(k & K & ->).
assert(Pv:FLOOKUP(locals v)(strlit "qr")=FLOOKUP(locals en_)(strlit "qr")) by(lazymatch type of Store with evaluate(?cmd,_)=_=>exact(framed_sound (strlit "qr") cmd eq_refl _ _ _ Store Logic.I) end).
cbn [local_arg eval] in K;rewrite Pv,Pair in K;injection K as <-.
split;[exact Jt|split].
- unfold has_word;rewrite(framed_sound (strlit "q") (Seq(subtract_one(strlit "j"))short_division_rest) eq_refl _ _ _ Run Logic.I);exact Q.
- split;[exists b;unfold has_word,leave_local;cbn [set_var set_locals locals];rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;reflexivity|].
intros addr Sep;change(memory v addr=memory s addr);rewrite Frame by exact Sep;change(memory z addr=memory s addr);rewrite(f_equal fst Pure:memory z=memory u);reflexivity.
Qed.
End Qzccd.

Module Qzcce.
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

Import Qz1e0 Qz1df Qzc4 Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzb1 Qzca7 Qz163 Qza1 Qz8e Qz8b Qz9c Qz22 Qz90 Qz17 Qz3c6.
Import Qz5db Qzccd Qz5cd Qzbf.
Import lemmas.
Lemma quotient_address_below q j addr:w2n q+8*w2n j+8<=w2n addr -> quotient_cell q j<>addr.
Proof.
intros Hi Eq;pose proof(w2n_lt addr) as Fit;pose proof(array_slot_number q (w2n j) ltac:(lia)) as Pos.
rewrite n2w_w2n in Pos;unfold quotient_cell in Eq;rewrite Eq in Pos;lia.
Qed.
Theorem short_loop_above {F}(s t:state 64 F) q j k addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "j")j ->has_word s(strlit "k")k ->
w2n q+8*w2n j<=w2n addr ->evaluate(short_division_loop,s)=(None,t) ->
(exists kw,has_word t(strlit "k")kw) /\memory t addr=memory s addr.
Proof.
remember(clock s) as fuel;revert s j k Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s j k -> C Q J K Room Run.
change short_division_loop with (While(positive_guard(strlit "j"))(Seq(subtract_one(strlit "j"))short_division_rest)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s _) as[[[v]| |]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:Active;[|injection Run as <-;split;[eauto|reflexivity]].
apply Bool.negb_true_iff in Active;destruct(positive_guard_word _ _ _ G ltac:(intro Eq;subst v;discriminate Active)) as(w & Slot & Pos).
unfold has_word in Slot;rewrite J in Slot;injection Slot as <-.
destruct(clock s=?0) eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(Seq _ _,dec_clock s)) as[[r|]u] eqn:Body.
- pose proof(byte_flow_sound (Seq(subtract_one(strlit "j"))short_division_rest) eq_refl (dec_clock s) u _ Body) as Flow;destruct r;try contradiction;discriminate Run.
- destruct(short_round_frame (dec_clock s) u q j C Q J Pos Body) as(Ju & Qu & (kw & Ku) & W).
assert(Decr:w2n(j-n2w 1)%w=w2n j-1) by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n j);lia]).
pose proof(evaluate_clock _ _ _ _ Body) as Time;change(clock u<=clock s-1) in Time.
destruct(IH (clock u) ltac:(lia) u (j-n2w 1)%w kw eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Body)C) Qu Ju Ku ltac:(lia) Run) as(Out & Mem).
split;[exact Out|rewrite Mem;apply W;intro Eq;apply(quotient_address_below q (j-n2w 1)%w addr ltac:(lia));symmetry;exact Eq].
Qed.
End Qzcce.

Module Qzccf.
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

Import Qz1e0 Qz1df Qzc4 Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzb1 Qz1f Qz163 Qza1 Qz8e Qz8b Qz9c Qz22 Qz90 Qz17 Qz3c6.
Import Qz2ef Qzcce Qz5cd Qz99 Qz507.
Lemma short_case_frame {F}(s t:state 64 F) q r m addr ret:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(short_case,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Q Rem M Above Sep E;destruct(returned_decl _ _ _ _ _ _ _ E) as(d & z & _ & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as(k & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
destruct(returning_sequence short_assign _ h last ret eq_refl Body) as(b & Init & Tail).
destruct(assignment_state _ _ _ _ Init) as(val & V & ->).
assert(val=ValWord m) by(unfold short_assign in *;cbn [eval local_arg] in V;unfold h in V;cbn [locals set_var set_locals] in V;rewrite !FLOOKUP_UPDATE,M in V;injection V as <-;reflexivity).
subst val;set(b:=set_var(strlit "j")(ValWord m)h) in *.
destruct(seq_return_after short_division_loop short_finish b last ret (fun a z v E=>byte_flow_sound short_division_loop eq_refl a z _ E) Tail) as(u & Loop & End).
assert(Slots:has_word b(strlit "q")q /\has_word b(strlit "r")r /\has_word b(strlit "j")m /\has_word b(strlit "k")(n2w 0)) by(unfold b,h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Qb & Rb & Jb & Kb).
destruct(short_loop_above b u q m (n2w 0) addr C Qb Jb Kb Above Loop) as((kw & Ku) & Mem).
assert(Ru:has_word u(strlit "r")r) by(unfold has_word;rewrite(framed_sound (strlit "r") short_division_loop eq_refl _ _ _ Loop Logic.I);exact Rb).
destruct(return_after_store _ _ _ _ _ _ End) as(v & Write & Exit).
destruct(stored_word u v (local_arg "r")(local_arg "k")r kw Ru Ku Write) as(_ & _ & Frame).
apply returned_empty_locals in Exit;subst last;change(memory v addr=memory s addr);rewrite Frame by congruence;exact Mem.
Qed.
Theorem single_digit_workspace_frame {F}(s t:state 64 F) q r m addr ret:
code s=guest_table ->has_word s(strlit "n")(n2w 1) ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(function_body guestFn_divmnu,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Nn Q R M Above Sep E;rewrite div_dispatch_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as(j & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Slots:has_word h(strlit "n")(n2w 1) /\has_word h(strlit "q")q /\has_word h(strlit "r")r /\has_word h(strlit "m")m)
by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Nh & Qh & Rh & Mh).
assert(G:eval h short_test=Some(ValWord(n2w 1))) by(cbn [short_test eval local_arg];rewrite Nh;reflexivity).
rewrite(evaluate_eqn div_dispatch) in Body;cbn [div_dispatch evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body.
destruct(evaluate(short_case,h)) as[[exit|]u] eqn:Branch.
- injection Body as -> ->;exact(short_case_frame h last q r m addr ret C Qh Rh Mh Above Sep Branch).
- exfalso;exact(ends_with_return_sound short_case eq_refl h u Branch).
Qed.
End Qzccf.

Module Qzcd0.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Theorem divider_call_above {F}(s t:state 64 F) q r m n addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "mm")m ->has_word s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached divide_call s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(divide_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0) by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn divide_call) in Bad;cbn [divide_call evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn [division_args List.map local_arg OPT_MMAP eval] in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u")) as[inp|] eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v")) as[den|] eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
assert(E:Qz1d0.entry_call s(strlit "divmnu")division_args pc ls rt) by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn [division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(S:has_word en(strlit "q")q /\has_word en(strlit "r")r /\has_word en(strlit "m")m /\has_word en(strlit "n")n)
by(unfold en,has_word;cbn [div_params set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec (w2n n) 1) as[One|Many].
- assert(Eq:n=n2w 1) by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(single_digit_workspace_frame en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
End Qzcd0.

Module Qzcd1.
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

Import Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Import Qz8e Qzcd0 Qz1e0 Qz1df Qz5cd.
Lemma returning_clear {F} key n tail (s t:state 64 F) base addr ret:
key<>strlit "i" ->n<dimword 64 ->has_word s key base ->w2n base+8*n<=w2n addr ->
evaluate(Seq(digit_clear key n)tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(digit_clear key n,s)=(None,u) /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\memory u addr=memory s addr.
Proof.
intros Diff Small P Above Run.
destruct(seq_return_after _ _ _ _ _ (fun a z v E=>byte_flow_sound (digit_clear key n) eq_refl a z _ E) Run) as(u & Clear & Tail).
exists u;split;[exact Clear|split;[exact Tail|]];eapply(clear_digits_memory key n s u addr None Diff Small);[|exact Clear].
intros q i Q I;unfold has_word in Q;rewrite P in Q;injection Q as <-;intro Eq;apply(quotient_address_below base i addr ltac:(lia));symmetry;exact Eq.
Qed.
Definition division_tail_layout {F}(s:state 64 F) q r m n:=
has_word s(strlit "q")q /\has_word s(strlit "r")r /\has_word s(strlit "mm")m /\has_word s(strlit "n")n.
Lemma unaffected_division_slots {F} p(s t:state 64 F) q r m n:
(forall key,List.In key [strlit "q";strlit "r";strlit "mm";strlit "n"] ->framed key p=true) ->
evaluate(p,s)=(None,t) ->division_tail_layout s q r m n ->division_tail_layout t q r m n.
Proof. intros Safe E (Q & R & M & Nn);unfold division_tail_layout,has_word;
repeat split;lazymatch goal with |- FLOOKUP _ ?k = _=>rewrite(framed_sound k p (Safe k ltac:(simpl;auto)) s t None E Logic.I);assumption end. Qed.
Theorem workspace_division_tail {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n<=w2n m ->w2n m<=8 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(returning_sequence reset_i _ s t ret eq_refl Run) as(a & Reset & Rest).
assert(L1:division_tail_layout a q r m n) by(eapply(unaffected_division_slots reset_i s a q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) reset_i eq_refl s a _ (proj1 M) Reset) as Ga.
assert(Ma:mapped a) by exact(mapped_preserved _ _ _ _ Reset M).
destruct(returning_clear (strlit "r") 8 _ a t r addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1(proj2 L1)) Rroom Rest) as(b & Clear & Body & W).
assert(L2:division_tail_layout b q r m n) by(eapply(unaffected_division_slots clear_r a b q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2) as(Qb & Rb & Mb & Nb);pose proof(mapped_preserved _ _ _ _ Clear Ma) as MapB.
destruct(returning_sequence divide_call finish_digits b t ret eq_refl Body) as(v & Divide & Finish).
assert(Reach:reached division_tail s divide_call b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(divider_call_above b v q r m n addr (proj1 MapB) Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv (reached_trans _ _ _ _ _ _ Reach R)) Divide) as D.
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) finish_digits ltac:(vm_compute;reflexivity) v t _ (eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB)) Finish) as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
End Qzcd1.

Module Qzcd2.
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

Import Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Import Qz8e Qzcd0 Qz1e0 Qz1df Qz5cd.
Import Qzcd1 Qz99.
Theorem scanned_division_frame {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite scan_blocks in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Lh:division_tail_layout h q r m n) by(unfold h,division_tail_layout,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(returning_clear (strlit "q") 16 _ h last q addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1 Lh) Qroom Body) as(g & Clear & GE & ClearMem).
assert(Lg:division_tail_layout g q r m n) by(eapply(unaffected_division_slots clear_q h g q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(mapped_preserved _ h g _ Clear M) as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last)) in GE.
rewrite(evaluate_eqn(Seq _ _)) in GE;cbn [evaluate_body] in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g)) as[[exit|]u] eqn:Guard.
- injection GE as -> ->;pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) shorter ltac:(vm_compute;reflexivity) g last _ (proj1 Mg) Guard) as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(shorter_falls g u m n (conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg))))) Guard) as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite scan_blocks;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(workspace_division_tail g last q r m n addr ret Mg Lg (conj Pos Le) Cap ltac:(lia) Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv (reached_trans _ _ _ _ _ _ Reach R) Q Rem Mm Nn);lia || assumption.
Qed.
End Qzcd2.

Module Qzcd3.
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

Import Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6.
Import Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Import Qz8e Qzcd0 Qz1e0 Qz1df Qz5cd.
Import Qzcd1 Qz99.
Import Qza1 Qza2 Qzb0 Qzcd2 Qzcca Qzcc9 Qzcc7 Qzcc8.
Lemma packed_denominator_frame {F}(s t:state 64 F) ptr addr:
code s=guest_table ->has_word s(strlit "v")ptr ->divisor_nonzero s(strlit "d") ->w2n ptr+64<=w2n addr ->
evaluate(pack_digits,s)=(None,t) ->
memory t addr=memory s addr /\exists i w,i<8 /\memaddrs t(digit_slot ptr i) /\memory t(digit_slot ptr i)=panSem.Word w /\w<>n2w 0.
Proof.
intros C V (j & limb & J & Read & Nz) Room Pack.
destruct(ordinary_call_exit _ _ _ _ _ Pack Logic.I) as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
cbn [OPT_MMAP eval local_arg] in Args;rewrite V in Args;destruct(FLOOKUP(locals s)(strlit "d")) as[den|] eqn:Ord;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(P:has_word child(strlit "p")ptr) by(unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- apply(fixed_stores_sound (strlit "p") _ _ digit_offsets child z ptr addr (Some(panSem.Return ret)) P);[|exact Run].
intros off In Eq;assert(off<=56) by(cbn in In;intuition lia);pose proof(w2n_lt addr);apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- apply(nonzero_packed_divisor child z ptr j limb ret J);[|exact Nz|pose proof(w2n_lt addr);lia|exact P|exact Run].
cbn [eval] in Read;rewrite Ord in Read;unfold child,limb_field;cbn [eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
Lemma scanned_length_binding {F}(s t:state 64 F) key ptr len tail p n ret:
code s=guest_table ->has_word s(strlit ptr)p ->eval s len=Some(ValWord n) ->
evaluate(length_bind key ptr len tail,s)=(Some(panSem.Return ret),t) ->
exists w mid last, w2n w<=w2n n /\memory_globals mid=memory_globals s /\
(forall i digit,n=n2w 8 ->i<8 ->memaddrs s(digit_slot p i) ->memory s(digit_slot p i)=panSem.Word digit ->digit<>n2w 0 ->i<w2n w) /\
reached(length_bind key ptr len tail)s tail(set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) /\
evaluate(tail,set_var(strlit key)(ValWord w)(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C P Nn Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & body & ls & rt & val & mid & last & Args & L & Scan & Next & ->).
assert(Entry:Qz1d0.entry_call s(strlit "digits_len")[local_arg ptr;len] body ls rt).
{ exists vs;split;[exact Args|split;[exact L|]];intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn(length_bind key ptr len tail)) in Bad;
cbn [length_bind evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad. }
cbn [OPT_MMAP] in Args;change(eval s(local_arg ptr)=Some(ValWord p)) in P;rewrite P,Nn in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Slots:has_word en(strlit "p")p /\has_word en(strlit "n")n) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Slots as(Pe & Ne);destruct(digits_length_result en mid n val Ne Scan) as(w & -> & Bound).
exists w,mid,last;split;[exact Bound|split;[exact(read_only_sound no_reads no_reads_sound (function_body guestFn_digits_len) eq_refl en mid _ C Scan)|split]].
- intros i digit Eq I Dom Cell Nz;rewrite Eq in Ne;destruct(nonzero_packed_length en mid p i digit _ C I Pe Ne Dom Cell Nz Scan) as(x & [= <-] & X);lia.
- split;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Scan|reflexivity|change(One=rt);unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence]]|auto].
Qed.
End Qzcd3.

Module Qzcd4.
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

Import Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6.
Import Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Import Qz8e Qzcd0 Qz1e0 Qz1df Qz5cd.
Import Qzcd1 Qz99.
Import Qzcd2 Qzcca Qzcc9 Qzcc7 Qzcc8.
Import Qzcd3 Qz2ef.
Definition long_divisor_frame {F} root(s:state 64 F) q r addr:=forall en out ret m n,
reached root s (function_body guestFn_divmnu) en ->has_word en(strlit "q")q ->has_word en(strlit "r")r ->
has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n<=w2n m ->w2n m<=8 ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem division_header_frame {F}(s t:state 64 F) q r v u m addr ret:
mapped s ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "v")v ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->
long_divisor_frame order_header s q r addr ->evaluate(order_header,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(returning_sequence pack_digits scan_pair s t ret eq_refl Run) as(a & Pack & Pair).
destruct(packed_denominator_frame s a v addr (proj1 M) V Nz Vroom Pack) as(Mem & i & digit & I & Dom & Cell & Nonzero).
pose proof(discard_call_locals _ _ _ _ Pack) as La;pose proof(mapped_preserved _ _ _ _ Pack M) as Ma.
assert(Va:has_word a(strlit "v")v) by(unfold has_word;rewrite La;exact V).
destruct(scanned_length_binding a t "n" "v" (panLang.Const(n2w 8)) _ v (n2w 8) ret (proj1 Ma) Va eq_refl Pair) as(n & mid & z & Nbound & Mg & Positive & Nsite & Tail & End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
assert(Mb:mapped b) by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:has_word b(strlit "m")m /\has_word b(strlit "u")u) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm & Bu).
destruct(scanned_length_binding b z "mm" "u" (local_arg "m") scan_suffix u m ret (proj1 Mb) Bu Bm Tail) as(mm & mid2 & last & Mbound & Mg2 & _ & Msite & End2 & Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en) in * end.
assert(MapC:mapped c) by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:division_tail_layout c q r mm n) by(unfold division_tail_layout,c,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached order_header s scan_suffix c) by(eapply reached_trans;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(scanned_division_frame c last q r mm n addr ret MapC Lc ltac:(lia) ltac:(lia) Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R) Qe Re Me Ne B ltac:(lia)).
- exact End2.
Qed.
End Qzcd4.

Module Qzcd5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz77 Qzc Qzb Qzf Qz90 Qz8f Qz108 Qzfc Qz16 Qzf6 Qz6f Qzd Qz1e Qz25 Qzf7 Qzeb.
Open Scope N_scope.

Import asm.
Import Qz17 Qz109 Qz10a Qz8e Qz8c Qzb1.
Import Qz10b Qz32d Qz2ef Qz119 Qz145 Qzad Qz104.
Import Qz4c2 Qz2ee Qz2c9.
Local Opaque evaluate.
Import Qzc23 Qzc24 Qz4c3 Qz8a Qz22 Qz459 Qz1e3.
Definition divider_counter_state {F}(key:mlstring)(m n:word 64)(lo hi:N)(s:state 64 F):=
code s=guest_table /\has_word s(strlit "m")m /\has_word s(strlit "n")n /\
forall w,has_word s key w ->lo<=w2n w<=hi.
Definition count_guard_window key(g:exp 64):(N*N):=match g with
|Cmp asm.Lower (panLang.Const z)(Var Local k)=>if decide(z=n2w 0 /\k=key)then(1,16)else(0,16)
|Cmp asm.Lower (Var Local k)(Var Local bound)=>if decide(k=key /\(bound=strlit "m" \/bound=strlit "n"))then(0,8)else(0,16)
|_ =>(0,16) end.
Lemma divider_guard_limits {F}(s:state 64 F)key m n lo hi g w:
w2n m<=8 ->w2n n<=8 ->hi<=16 ->divider_counter_state key m n lo hi s ->
eval s g=Some(ValWord w) ->w<>n2w 0 ->
let '(l,h):=count_guard_window key g in divider_counter_state key m n (N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H (C & Mm & Nn & R) G Nz.
assert(Default:divider_counter_state key m n (N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold count_guard_window;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as <-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U);
cbn[eval]in G;rewrite A in G;rewrite Mm in G || rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;
lazymatch type of G with context[(w2n a <? ?v)%N]=>destruct(N.ltb_spec (w2n a) v)end;[lia|injection G as <-;contradiction].
Qed.
End Qzcd5.

Module Qzcd6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz77 Qzc Qzb Qzf Qz90 Qz8f Qz108 Qzfc Qz16 Qzf6 Qz6f Qzd Qz1e Qz25 Qzf7 Qzeb.
Open Scope N_scope.

Import asm.
Import Qz17 Qz109 Qz10a Qz8e Qz8c Qzb1.
Import Qz10b Qz32d Qz2ef Qz119 Qz145 Qzad Qz104.
Import Qz4c2 Qz2ee Qz2c9.
Local Opaque evaluate.
Import Qzcd5 Qzc23 Qzc24 Qz8a Qz22 Qz459 Qz248.
Section Flow.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Definition counter_post p l h:=if framed key p then St l h else St 0 16.
Definition counter_audit p l h:=store_audit p (St l h) (counter_post p l h) (St 0 16).
Lemma widen_counter l h s:h<=16 ->St l h s ->St 0 16 s.
Proof. intros Cap(C & M & Nn & V);split;[exact C|split;[exact M|split;[exact Nn|]]];intros w H;destruct(V _ H);lia. Qed.
Lemma counter_post_wide p l h s:h<=16 ->counter_post p l h s ->St 0 16 s.
Proof. unfold counter_post;destruct(framed key p);intros H S;[apply(widen_counter l h s H S)|exact S]. Qed.
Lemma finish_counter_audit p l h:store_audit p (St l h)(St 0 16)(St 0 16) ->counter_audit p l h.
Proof.
intros(Post & Obs);split;[|exact Obs];intros s t H E;pose proof(Post _ _ H E)as W.
unfold counter_post;destruct(framed key p)eqn:Frame;[|exact W].
destruct W as(C & M & Nn & _);destruct H as(_ & _ & _ & R);split;[exact C|split;[exact M|split;[exact Nn|]]].
intros a A;apply R;unfold has_word in *;rewrite <-(framed_sound _ _ Frame _ _ _ E Logic.I);exact A.
Qed.
Lemma counter_same_on_return p l h:
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->
forall s t,St l h s ->evaluate(p,s)=(None,t) ->St l h t.
Proof.
intros K M Nn s t(C & Mm & N & R)E;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C)|].
split;[unfold has_word;rewrite(framed_sound _ _ M _ _ _ E Logic.I);exact Mm|].
split;[unfold has_word;rewrite(framed_sound _ _ Nn _ _ _ E Logic.I);exact N|].
intros a A;apply R;unfold has_word in *;rewrite <-(framed_sound _ _ K _ _ _ E Logic.I);exact A.
Qed.
Lemma counter_unchanged p l h:excludes_site word_store_site divider_read_callee p=true ->
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->counter_audit p l h.
Proof.
intros Ex K M Nn;unfold counter_audit,counter_post;rewrite K;apply audit_no_store;[exact Ex|intros s H;exact(proj1 H)|exact(counter_same_on_return p l h K M Nn)].
Qed.
Lemma counter_store a e l h:h<=16 ->counter_audit(panLang.Store a e)l h.
Proof. intro Cap;apply audit_store;[intros s;apply(widen_counter l h s Cap)|apply counter_same_on_return;reflexivity]. Qed.
Lemma counter_sequence a b l h:h<=16 ->counter_audit a l h ->
counter_audit b (if framed key a then l else 0)(if framed key a then h else 16) ->counter_audit(Seq a b) l h.
Proof.
intros Cap A B;apply finish_counter_audit;eapply audit_seq;[exact A|].
destruct(framed key a)eqn:K;unfold counter_post at 1;rewrite K.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(counter_post_wide b l h s Cap Q)].
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(counter_post_wide b 0 16 s (N.le_refl _) Q)].
Qed.
End Flow.
End Qzcd6.

Module Qzcd7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz77 Qzc Qzb Qzf Qz90 Qz8f Qz108 Qzfc Qz16 Qzf6 Qz6f Qzd Qz1e Qz25 Qzf7 Qzeb.
Open Scope N_scope.

Import asm.
Import Qz17 Qz109 Qz10a Qz8e Qz8c Qzb1.
Import Qz10b Qz32d Qz2ef Qz119 Qz145 Qzad Qz104.
Import Qz4c2 Qz2ee Qz2c9.
Local Opaque evaluate.
Import Qzcd5 Qz4c3 Qzc23 Qzc24 Qz8a Qz22 Qz459.
Definition counter_rhs_ok {F} (key:mlstring)(m n:word 64)l h(e:exp 64):=
forall (s:state 64 F) w,divider_counter_state key m n l h s ->eval s e=Some(ValWord w) ->w2n w<=16.
Lemma counter_constant_zero {F} key m n l h:@counter_rhs_ok F key m n l h (panLang.Const(n2w 0)).
Proof. intros s w _ [= <-];change(0<=16);lia. Qed.
Lemma counter_from_length {F} key m n l h k:
(k=strlit "m" \/k=strlit "n") ->w2n m<=8 ->w2n n<=8 ->@counter_rhs_ok F key m n l h (Var Local k).
Proof. intros[-> | ->] M N s w (_ & Mm & Nn & _) E;cbn[eval]in E;rewrite Mm in E || rewrite Nn in E;injection E as <-;lia. Qed.
Lemma counter_subtract_digit {F} key m n l h k:
((k=key /\0<l /\h<=16) \/(k=strlit "m" /\1<=w2n m<=8) \/(k=strlit "n" /\1<=w2n n<=8)) ->
@counter_rhs_ok F key m n l h (Op asm.Sub [Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w (_ & M & Nn & K) E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> & L & H)|[(-> & L)|(-> & L)]].
- destruct(K a A);lia.
- change(has_word s(strlit "m")a)in A;unfold has_word in M,A;rewrite M in A;injection A as <-;lia.
- change(has_word s(strlit "n")a)in A;unfold has_word in Nn,A;rewrite Nn in A;injection A as <-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma counter_next_digit {F} key m n l h:
h<16 ->@counter_rhs_ok F key m n l h (increment key(n2w 1)).
Proof.
intros H s w (_ & _ & _ & Range) E;cbn[increment eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)key)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-;destruct(Range a A)as(_ & Cap).
rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.le_trans with(w2n a+1);[apply N.Div0.mod_le|lia].
Qed.
Lemma counter_division_passes {F} key m n l h:
w2n n<=w2n m<=8 ->@counter_rhs_ok F key m n l h Qz4c3.count_expr.
Proof.
intros MN s w (_ & M & Nn & _) E;change(eval s(Op asm.Add [Op asm.Sub [Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
End Qzcd7.

Module Qzcd8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz77 Qzc Qzb Qzf Qz90 Qz8f Qz108 Qzfc Qz16 Qzf6 Qz6f Qzd Qz1e Qz25 Qzf7 Qzeb.
Open Scope N_scope.

Import asm.
Import Qz17 Qz109 Qz10a Qz8e Qz8c Qzb1.
Import Qz10b Qz32d Qz2ef Qz119 Qz145 Qzad Qz104.
Import Qz4c2 Qz2ee Qz2c9.
Local Opaque evaluate.
Import Qzcd5 Qzcd7 Qzcd6 Qzc23 Qzc24 Qz8a Qz22 Qz459 Qz248.
Section Scopes.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma counter_bind_other (s t:state 64 F)name v l h: name<>strlit "m" ->name<>strlit "n" ->name<>key ->
code t=code s ->St l h s ->St l h(set_var name v(set_locals(locals s)t)).
Proof.
intros Nm Nn Nk C (Cs & M & Nw & R).
split;[exact(eq_trans C Cs)|];unfold has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);congruence || auto.
Qed.
Lemma counter_leave (s t:state 64 F)name l h:name<>strlit "m" ->name<>strlit "n" ->
h<=16 ->St l h s ->St 0 16 t ->St 0 16(leave_local s t name).
Proof.
intros Nm Nn Cap(Cs & M & Nw & R)(Ct & Mt & Nt & Rt);split;[exact Ct|].
split;[exact(leave_word s t name _ _ Nm Mt)|split;[exact(leave_word s t name _ _ Nn Nt)|]].
intros w W;unfold has_word,leave_local in W;cbn[set_locals locals]in W;unfold res_var in W.
destruct(FLOOKUP(locals s)name)eqn:Old;rewrite FLOOKUP_UPDATE in W || rewrite DOMSUB_FLOOKUP_THM in W;
destruct(decide _)as[Eq|Ne];try solve[apply Rt;exact W|discriminate W].
subst name;injection W as W;rewrite W in Old;destruct(R _ Old);lia.
Qed.
Lemma counter_decl_other name sh e b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->
Aud b l h ->Aud(Dec name sh e b)l h.
Proof.
intros Nm Nn Nk Cap Body;apply finish_counter_audit.
eapply audit_declaration;[intros;eapply(counter_bind_other _ _ name);eauto|exact Body|].
intros s t H T;apply(counter_leave s t name l h Nm Nn Cap H);exact(counter_post_wide key m n b l h t Cap T).
Qed.
Lemma counter_bind_read name sh f args b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->divider_read_callee f=true ->
Aud b l h ->Aud(DecCall name sh f args b)l h.
Proof.
intros Nm Nn Nk Cap Read Body;apply finish_counter_audit.
eapply audit_binding;[exact Read|intros s H;exact(proj1 H)| |exact Body|].
- intros s vs pc ls rt v z H _ E;apply(counter_bind_other s z name v l h Nm Nn Nk);[exact(evaluate_code_invariant _ _ _ _ E)|exact H].
- intros s t H T;apply(counter_leave s t name l h Nm Nn Cap H);exact(counter_post_wide key m n b l h t Cap T).
Qed.
Lemma counter_set_checked s keyval l h:key<>strlit "m" ->key<>strlit "n" ->St l h s ->
(forall w,keyval=ValWord w ->w2n w<=16) ->St 0 16(set_var key keyval s).
Proof.
intros Nm Nn (C & M & Nw & _) Range;split;[exact C|];unfold has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);try congruence;split;[exact M|split;[exact Nw|]];intros w Eq;injection Eq as Ev;split;[lia|apply Range;exact Ev].
Qed.
Lemma counter_assign e l h:key<>strlit "m" ->key<>strlit "n" ->counter_rhs_ok (F:=F) key m n l h e ->
Aud(Assign Local key e)l h.
Proof.
intros Nm Nn R;apply finish_counter_audit;apply audit_no_store;[reflexivity|intros s H;exact(proj1 H)|].
intros s t H E;destruct(assignment_state _ _ _ _ E)as(v & A & ->).
apply(counter_set_checked s v l h Nm Nn H);intros w ->;exact(R s w H A).
Qed.
Lemma counter_decl_self sh e b l h:key<>strlit "m" ->key<>strlit "n" ->h<=16 ->counter_rhs_ok (F:=F) key m n l h e ->
Aud b 0 16 ->Aud(Dec key sh e b)l h.
Proof.
intros Nm Nn Cap R Body;apply finish_counter_audit;eapply audit_declaration;[|exact Body|].
- intros s v H A;apply(counter_set_checked s v l h Nm Nn H);intros w ->;exact(R s w H A).
- intros s t H T;apply(counter_leave s t key l h Nm Nn Cap H);exact(counter_post_wide key m n b 0 16 t (N.le_refl _) T).
Qed.
End Scopes.
End Qzcd8.

Module Qzcd9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz77 Qzc Qzb Qzf Qz90 Qz8f Qz108 Qzfc Qz16 Qzf6 Qz6f Qzd Qz1e Qz25 Qzf7 Qzeb.
Open Scope N_scope.

Import asm.
Import Qz17 Qz109 Qz10a Qz8e Qz8c Qzb1.
Import Qz10b Qz32d Qz2ef Qz119 Qz145 Qzad Qz104.
Import Qz4c2 Qz2ee Qz2c9.
Local Opaque evaluate.
Import Qzcd5 Qzcd6 Qzc23 Qzc24 Qz5cd.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma counter_if g a b l h:h<=16 ->Aud a l h ->Aud b l h ->Aud(If g a b)l h.
Proof.
intros Cap A B;apply finish_counter_audit;apply audit_if.
- refine(audit_strengthen a _ _ _ _ _ _ _ A);[intros s H;exact(proj1 H)|intros s P;exact(counter_post_wide key m n a l h s Cap P)].
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros s H;exact(proj1 H)|intros s P;exact(counter_post_wide key m n b l h s Cap P)].
Qed.
Lemma counter_while g b l h:w2n m<=8 ->w2n n<=8 ->h<=16 ->ordinary_with_bytes b=true ->
Aud b (fst(count_guard_window key g))(snd(count_guard_window key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply finish_counter_audit;refine(audit_strengthen (While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16) _ _ _);[intros s P;exact(widen_counter key m n l h s Cap P)|intros;assumption|].
eapply audit_while with(T:=St(fst(count_guard_window key g))(snd(count_guard_window key g)));[|exact O|].
- intros s w H G Nz;pose proof(divider_guard_limits s key m n 0 16 g w M N (N.le_refl _) H G Nz)as On.
destruct(count_guard_window key g)as[lo hi];cbn[fst snd]in *;destruct On as(C & Mm & Nn & Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(counter_post_wide key m n b (fst(count_guard_window key g))(snd(count_guard_window key g)) s);[|exact Q].
unfold count_guard_window;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;
destruct g2;try reflexivity;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.
End Qzcd9.

Module Qzcda.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz77 Qzc Qzb Qzf Qz90 Qz8f Qz108 Qzfc Qz16 Qzf6 Qz6f Qzd Qz1e Qz25 Qzf7 Qzeb.
Open Scope N_scope.

Import asm.
Import Qz17 Qz109 Qz10a Qz8e Qz8c Qzb1.
Import Qz10b Qz32d Qz2ef Qz119 Qz145 Qzad Qz104.
Import Qz4c2 Qz2ee Qz2c9.
Local Opaque evaluate.
Import Qzcd5 Qzcd7 Qzcd6 Qzcd8 Qzcd9 Qzc23.
Ltac closed_nat_range:=first[lia|solve[vm_compute;discriminate || reflexivity]].
Ltac divider_assignment:=
first[apply counter_constant_zero
|apply counter_from_length;[left;reflexivity|lia|lia]
|apply counter_from_length;[right;reflexivity|lia|lia]
|apply counter_subtract_digit;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]]
|apply counter_next_digit;closed_nat_range
|apply counter_division_passes;lia].
Ltac divider_audit_step:=
first[solve[apply counter_unchanged;vm_compute;reflexivity]
|apply counter_store;closed_nat_range
|apply counter_assign;[discriminate|discriminate|divider_assignment]
|apply counter_sequence;[closed_nat_range| |]
|apply counter_if;[closed_nat_range| |]
|apply counter_while;[lia|lia|closed_nat_range|vm_compute;reflexivity|]
|apply counter_decl_self;[discriminate|discriminate|closed_nat_range|divider_assignment|]
|apply counter_decl_other;[discriminate|discriminate|discriminate|closed_nat_range|]
|apply counter_bind_read;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem divider_index_audited {F} m n:2<=w2n n<=w2n m ->w2n m<=8 ->
counter_audit (F:=F)(strlit "i")m n (function_body guestFn_divmnu) 0 16 /\
counter_audit (F:=F)(strlit "j")m n (function_body guestFn_divmnu) 0 16.
Proof.
intros Low Cap;split;cbn[function_body guestFn_divmnu body];repeat divider_audit_step.
Qed.
End Qzcda.

Module Qzcdb.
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

Import Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6.
Import Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Import Qz8e Qzcd0 Qz1e0 Qz1df Qz5cd.
Import Qzcd1 Qz99.
Import Qzcd2 Qzcca Qzcc9 Qzcc7 Qzcc8.
Import Qzcd3.
Import Qzcd4.
Import lemmas.
Import Qzc24 Qz257 Qz7a5 Qz248 Qz509.
Definition workspace_offset_read(e:exp 64):option N:=match e with
|Op asm.Add [Var Global g;panLang.Const w]=>if decide(g=workspace_key)then Some(w2n w)else None|_=>None end.
Lemma workspace_offset_bound {F}(s:state 64 F)ws e off w:
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->workspace_offset_read e=Some off ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+off.
Proof.
intros G K E;unfold workspace_offset_read in K;destruct e;try discriminate K;destruct b;try discriminate K;
destruct l as[|a [|c [|other rest]]];try discriminate K;destruct a;try discriminate K;destruct v;try discriminate K;
destruct c;try discriminate K;destruct(decide _)as[->|];[injection K as <-|discriminate K].
cbn[eval extra.OPT_MMAP]in E;rewrite G in E;injection E as <-;rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;apply N.Div0.mod_le.
Qed.
Definition acceptable_pointer_binding (key:mlstring) cap (name:mlstring) e:=if decide(key=name)then
match workspace_offset_read e with Some off=>off<=?cap|None=>false end else true.
Lemma bound_pointer_decl {F}(s:state 64 F)ws key cap e w:
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->acceptable_pointer_binding key cap key e=true ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+cap.
Proof. intros G K E;unfold acceptable_pointer_binding in K;destruct(decide(key=key));[|contradiction].
destruct(workspace_offset_read e)as[off|]eqn:Off;[apply N.leb_le in K|discriminate K].
pose proof(workspace_offset_bound s ws e off w G Off E);lia. Qed.
Fixpoint pointer_stays_bounded key cap(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>pointer_stays_bounded key cap a &&pointer_stays_bounded key cap b
|While _ b=>pointer_stays_bounded key cap b
|Dec name _ e b=>acceptable_pointer_binding key cap name e &&pointer_stays_bounded key cap b
|DecCall name _ f _ b=>negb(bool_decide(key=name)) &&divider_read_callee f &&pointer_stays_bounded key cap b
|panLang.Call (Some(None,None)) f _=>divider_read_callee f
|panLang.Call _ _ _=>false
|_=>framed key p end.
Lemma pointer_stays_framed key cap p:pointer_stays_bounded key cap p=true ->framed key p=true.
Proof.
induction p;cbn[pointer_stays_bounded framed];intros H;try assumption;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try solve[auto|apply andb_true_iff;auto].
destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate;reflexivity.
Qed.
Definition slot_below {F}(s:state 64 F)key cap:=forall w,has_word s key w ->w2n w<=cap.
Lemma pointer_slot_run {F} p (s t:state 64 F)r key cap bound:
pointer_stays_bounded key cap p=true ->evaluate(p,s)=(r,t) ->resumes r ->slot_below s key bound ->slot_below t key bound.
Proof. intros P E Good B w H;apply B;unfold has_word in *;rewrite <-(framed_sound key p (pointer_stays_framed key cap p P) s t r E Good);exact H. Qed.
Lemma bounded_pointer_stores {F}(start:state 64 F)root ws key cap:
code start=guest_table ->FLOOKUP(globals start)workspace_key=Some(ValWord ws) ->keeps_key workspace_key post_workspace_function root=true ->
pointer_stays_bounded key cap root=true ->slot_below start key(w2n ws+cap) ->
forall a e u,reached root start (panLang.Store a e)u ->slot_below u key(w2n ws+cap).
Proof.
intros C W Stable OK Init.
assert(All:forall p s,reached root start p s ->(pointer_stays_bounded key cap p=true /\slot_below s key(w2n ws+cap)) \/excludes_site word_store_site divider_read_callee p=true).
{ intros p s R;induction R as[|p s q u At IH Edge];[left;auto|].
pose proof(path_code _ _ C _ _ At)as Cs.
destruct IH as[(P & B)|Ex];[|right;exact(exclusion_step _ _ divider_reads_closed _ _ _ _ Cs Edge Ex)].
assert(G:FLOOKUP(globals s)workspace_key=Some(ValWord ws))by(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ C Stable At));exact W).
destruct Edge;cbn[pointer_stays_bounded]in P;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end.
- left;split;[assumption|intros w L];unfold has_word in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L.
destruct(decide _)as[Eq|Ne];[subst x|apply B;exact L].
injection L as L;subst val;eapply(bound_pointer_decl s ws key cap e w);eassumption.
- left;auto.
- left;split;[assumption|eapply pointer_slot_run;[|eassumption|exact Logic.I|exact B];eassumption].
- left;destruct(negb _);auto.
- right;assert(Allow:divider_read_callee f=true)by(destruct kind as[[dst handler]|];[destruct dst,handler|];try discriminate P;exact P).
match goal with A:Qz1d0.entry_call _ _ _ _ _ _|-_=>exact(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ Cs A Allow)end.
- right;match goal with A:Qz1d0.entry_call _ _ _ _ _ _|-_=>exact(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ Cs A ltac:(assumption))end.
- left;auto.
- left;split;[exact P|eapply pointer_slot_run;[exact P|eassumption| |exact B]].
match goal with H:_=None \/_=Some panSem.Continue|-_=>destruct H as[->| ->];exact Logic.I end.
- destruct dst;discriminate P.
- left;split;[assumption|intros w L];unfold has_word in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[Eq|Ne];[subst;exfalso;match goal with X:negb(bool_decide _)=true|-_=>rewrite bool_decide_eq_true_2 in X by reflexivity;discriminate X end|apply B;exact L]. }
intros a e u R;destruct(All _ _ R)as[(_ & B)|Ex];[exact B|discriminate Ex].
Qed.
End Qzcdb.

Module Qzcdc.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qz310 Qz248.
Definition divider_entry_mark(p:prog 64):=match p with
|Dec i One _ (Dec j One _ (Seq (If(Cmp asm.Equal(Var Local n)(panLang.Const w)) (Dec d One (panLang.Load One (Var Local v)) (Dec k One _ _)) _) (Dec un One _ (Dec vn One _ _))))=>
bool_decide(i=strlit "i" /\j=strlit "j" /\n=strlit "n" /\d=strlit "d" /\v=strlit "v" /\k=strlit "k" /\un=strlit "un" /\vn=strlit "vn" /\w=n2w 1)|_=>false end.
Definition divider_entry_name f:=bool_decide(f=strlit "divmnu").
Example divider_entry_shape:divider_entry_mark(function_body guestFn_divmnu)=true /\
forallb(declaration_origin divider_entry_mark divider_entry_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent divider_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. split;[reflexivity|split].
- vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Theorem divider_empty_temporaries {F}(s en:state 64 F):code s=guest_table ->
reached scan_body s (function_body guestFn_divmnu)en ->
forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->FLOOKUP(locals en)key=None.
Proof.
intros C R key Member;destruct divider_entry_shape as(Mark & Decls & Parents).
destruct(reached_incoming divider_entry_mark(fun _=>false)divider_entry_name Decls Parents scan_body s en (function_body guestFn_divmnu) C eq_refl eq_refl R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Filt & _ & (vs & A & Look & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Filt;subst f.
assert(Fn:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as LS SH;subst|discriminate Look].
destruct vs as[|a [|b [|c [|d [|e [|f rest]]]]]];
destruct Member as[<-|[<-|[<-|[<-|[]]]]];reflexivity.
Qed.
End Qzcdc.

Module Qzcdd.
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

Import Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6.
Import Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Import Qz8e Qzcd0 Qz1e0 Qz1df Qz5cd.
Import Qzcd1 Qz99.
Import Qzcd2 Qzcca Qzcc9 Qzcc7 Qzcc8.
Import Qzcd3.
Import Qzcd4.
Import Qzcd5 Qzcd6 Qzcda Qzcdb Qzcdc Qz7a5 Qz257 Qz797 Qz798.
Import lemmas.
Theorem long_divider_workspace {F}(s:state 64 F)ws addr:
mapped s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
long_divisor_frame Qz2ee.scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length Cap Run.
set(div:=function_body guestFn_divmnu)in *.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Stable:keeps_key workspace_key post_workspace_function div=true)by reflexivity.
assert(We:FLOOKUP(globals en)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked Qz2ee.scan_body s div en (proj1 M) eq_refl At));exact W. }
pose proof(divider_empty_temporaries s en (proj1 M) At)as Fresh.
assert(Free:forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->forall cap,slot_below en key cap).
{ intros key In bound w H;unfold has_word in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->
forall a e u,reached div en (panLang.Store a e)u ->slot_below u key(w2n ws+off)).
{ intros key off Choices;apply(bounded_pointer_stores en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+ intros w H;unfold has_word in Q,H;rewrite Q in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ intros w H;unfold has_word in R,H;rewrite R in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ apply Free;simpl;auto.
+ apply Free;simpl;auto. }
destruct(divider_index_audited (F:=F) m n Length Cap)as(I & J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en (panLang.Store a e)u ->divider_counter_state k m n 0 16 u).
{ intros k K;assert(S:divider_counter_state k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto) 16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(typed_division_frame en out (w2n ws) addr (Some(panSem.Return ret)) C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _ (or_introl eq_refl) _ _ _ Site)as(_ & Mu & Nu & Ui).
unfold division_limits,division_variables in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as <-;exact(Ptrs _ _ (or_introl(conj eq_refl eq_refl)) _ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_introl(conj eq_refl eq_refl))) _ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as <-;unfold has_word in H,Nu;rewrite Nu in H;injection H as <-;cbn[relative_bound fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as <-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as <-;exact(proj2(proj2(proj2(proj2(Idx _ (or_intror eq_refl) _ _ _ Site))) _ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as <-;unfold has_word in H,Mu;rewrite Mu in H;injection H as <-;cbn[relative_bound fst snd];lia|discriminate Bound].
Qed.
End Qzcdd.

Module Qzcde.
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

Import Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6.
Import Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Import Qz8e Qzcd0 Qz1e0 Qz1df Qz5cd.
Import Qzcd1 Qz99.
Import Qzcd2 Qzcca Qzcc9 Qzcc7 Qzcc8.
Import Qzcd3.
Import Qzcd4.
Theorem digit_wrapper_region {F}(s t:state 64 F) ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=8 ->w2n ws+640<=w2n addr ->
long_divisor_frame scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm (j & limb & J & Read & Nz) Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(q & z & Q & T1 & ->).
change(eval s(workspace_address 216)=Some q) in Q;rewrite(workspace_address_eval s ws 216 W) in Q;injection Q as <-.
destruct(returned_decl _ _ _ _ _ _ _ T1) as(r & z2 & Rr & T2 & ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(workspace_address 352)=Some r) in Rr;rewrite(workspace_address_eval st ws 352 W) in Rr end;injection Rr as <-.
destruct(returned_decl _ _ _ _ _ _ _ T2) as(v & z3 & Pv & T3 & ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(workspace_address 560)=Some v) in Pv;rewrite(workspace_address_eval st ws 560 W) in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Reach:reached scan_body s order_header h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(workspace_address_eval s ws 216 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 352 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 560 W)|reflexivity]]. }
assert(Slots:has_word h(strlit "q")(ws+n2w 216)%w /\has_word h(strlit "r")(ws+n2w 352)%w /\has_word h(strlit "v")(ws+n2w 560)%w /\has_word h(strlit "u")u /\has_word h(strlit "m")m /\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d")) by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh & Rh & Vh & Uh & Mh & D).
assert(Nh:divisor_nonzero h(strlit "d")) by(exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr) as Fit.
eapply(division_header_frame h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite frame_slot_offset by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.
End Qzcde.

Module Qzcdf.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.

Import Qz7a5 Qzccc Qz4c4.
Definition digit_dest (numerator:bool):=strlit(if numerator then "u" else "v").
Definition digit_input (numerator:bool):=strlit(if numerator then "a" else "d").
Definition digit_buffer_offset (numerator:bool):N:=if numerator then 424 else 560.
Definition pack_call(numerator:bool):prog 64:=panLang.Call(Some(None,None))(strlit "u256_to_digits")[Var Local(digit_dest numerator);Var Local(digit_input numerator)].
Definition pack_call_mark num(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;Var Local x]=>bool_decide(f=strlit "u256_to_digits" /\k=digit_dest num /\x=digit_input num)
|_=>false end.
Definition pack_cont (num:bool):=if num then packed_call_site else scan_pair.
Definition pack_parent num:=Dec(digit_dest num)One(workspace_address(digit_buffer_offset num))(Seq(pack_call num)(pack_cont num)).
Example pack_buffer_route num:unique_route [declaration_tail;seq_first](pack_call_mark num)(pack_parent num)(pack_call num).
Proof. destruct num;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_pack_buffer {F}num(start s:state 64 F)ws:
code start=guest_table ->reached Qz15.entry_call start(pack_call num)s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
has_word s(digit_dest num)(ws+n2w(digit_buffer_offset num))%w.
Proof.
intros C Site W;destruct(recover_route _ _ _ _ _ _ (pack_buffer_route num) C Site)
as(p & At & b & t & [= <-] & Edge & q & u & [= <-] & Step & _ & ->).
inversion Edge;subst;inversion Step;subst.
match goal with A:eval ?st ?e=Some ?v|-_=>change(eval st(workspace_address(digit_buffer_offset num))=Some v)in A;assert(G:FLOOKUP(globals st)workspace_key=Some(ValWord ws))by exact W;rewrite(workspace_address_eval st ws _ G)in A;injection A as <- end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
all:destruct num;discriminate.
Qed.
End Qzcdf.

Module Qzce0.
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

Import Qz1e0 Qz1df Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qz310 Qz248.
Import Qzcdf Qz2c1 Qz342 Qz30f.
Definition validation_callees f:=existsb(fun x=>bool_decide(f=strlit x))
["alloc";"bit_length64";"calculate_base_fee_per_gas";"calculate_blob_gas_price";"calculate_excess_blob_gas";"check_gas_limit";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"encode_header";"header_hash";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"memcpy";"memeq";"memzero";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"taylor_exponential";"trap_with";"u256_add";"u256_bit_length";"u256_byte_length";"u256_div";"u256_divmod";"u256_eq";"u256_from_word";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_be_min";"u256_to_digits";"udiv";"udivmod";"validate_header"].
Definition digit_pack_mark p:=pack_call_mark true p ||pack_call_mark false p.
Definition forbidden_digit_parent(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>
if decide(f=strlit "digits_divmod")then negb(packed_call_marker p)else
if decide(f=strlit "u256_to_digits")then negb(digit_pack_mark p)else false
|_=>false end.
Example validation_digit_sites:
forallb(excluded_entry forbidden_digit_parent validation_callees)(functions guestAst)=true /\
excludes_site forbidden_digit_parent validation_callees header_body=true /\
guest_sites digit_pack_mark Qz15.entry_call=[pack_call false;pack_call true] /\
guest_sites packed_call_marker Qz15.entry_call=[packed_call_site].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pack_body_mark(p:prog 64):=match p with
|Seq(panLang.Store(Var Local k)(Op asm.And[RField 0 (Var Local a);panLang.Const w]))_=>
bool_decide(k=strlit "p" /\a=strlit "a" /\w=n2w 4294967295)|_=>false end.
Definition wrapper_body_mark(p:prog 64):=match p with
|Dec q One (Op asm.Add [Var Global g;panLang.Const w]) (Dec r One _ (Dec v One _ _))=>
bool_decide(q=strlit "q" /\g=strlit "u256_ws" /\w=n2w 216 /\r=strlit "r" /\v=strlit "v")|_=>false end.
Definition digits_callee(pack:bool):=strlit(if pack then "u256_to_digits" else "digits_divmod").
Definition digits_body(pack:bool):=if pack then function_body guestFn_u256_to_digits else Qz2ee.scan_body.
Definition digits_body_mark(pack:bool):=if pack then pack_body_mark else wrapper_body_mark.
Example digits_body_origin pack:let mark:=digits_body_mark pack in mark(digits_body pack)=true /\mark header_body=false /\
forallb(declaration_origin mark(fun f=>bool_decide(f=digits_callee pack)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent mark(fun _=>false))(fun _=>true)header_body=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem validator_digit_caller {F}pack(start en s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start header_body en ->reached header_body en (digits_body pack)s ->
exists p u args ls rt,reached Qz15.entry_call start p u /\reached header_body en p u /\
(if pack then p=pack_call false \/p=pack_call true else p=packed_call_site) /\
calls_here p (digits_callee pack)args /\Qz1d0.entry_call u(digits_callee pack)args(digits_body pack)ls rt /\
s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark & Off & Decls & Parents & No);pose proof(path_code _ _ C _ _ Root)as Ce.
destruct(reached_incoming (digits_body_mark pack)(fun _=>false)(fun f=>bool_decide(f=digits_callee pack)) Decls Parents _ en s _ Ce No Off R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed & Safe & Packs & Wrappers).
pose proof(excluded_reach _ _ Closed header_body en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:digit_pack_mark p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(digit_pack_mark site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected digit_pack_mark _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:packed_call_marker p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(packed_call_marker site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected packed_call_marker _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
End Qzce0.

Module Qzce1.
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

Import Qz1e0 Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qz2ef Qz1d6 Qz96 Qzcdd Qzcde Qz7a5 Qzcdf Qz1df Qz8e.
Lemma pack_frame_at_caller {F}num(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached Qz15.entry_call start(pack_call num)call ->
Qz1d0.entry_call call(strlit "u256_to_digits")[Var Local(digit_dest num);Var Local(digit_input num)](function_body guestFn_u256_to_digits)ls rt ->
FLOOKUP(globals call)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(function_body guestFn_u256_to_digits,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site (vs & Args & L & _) W Fit Run;pose proof(reached_pack_buffer num start call ws (proj1 M) Site W)as Ptr.
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;destruct(FLOOKUP(locals call)(digit_input num))as[v|]eqn:V;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite(path_code _ _ (proj1 M) _ _ Site)in L;destruct(point_dispatch _ _ _ _ Fn _ _ _ _ L)as(_ & ->).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(P:has_word entry(strlit "p")(ws+n2w(digit_buffer_offset num))%w)by reflexivity.
apply(fixed_stores_sound _ _ _ digit_offsets entry mid _ addr (Some(panSem.Return ret)) P);[|exact Run].
intros off Member Eq;assert(S:off<=56)by(simpl in Member;intuition lia).
assert(O:digit_buffer_offset num<=560)by(destruct num;cbn[digit_buffer_offset];lia).
pose proof(w2n_lt addr)as Hi;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(rewrite ?frame_slot_offset by lia;lia);lia.
Qed.
Lemma packed_wrapper_at_caller {F}(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached Qz15.entry_call start packed_call_site call ->
Qz1d0.entry_call call(strlit "digits_divmod")[local_arg "u";panLang.Const(n2w 8);local_arg "b"] Qz2ee.scan_body ls rt ->
FLOOKUP(globals call)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(Qz2ee.scan_body,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site (vs & Args & Lookup & _) Ws Room Run;pose proof(path_mapped _ _ _ _ M Site)as Mc.
pose proof(reached_denominator_nonzero start call (proj1 M) Site)as(j & limb & J & Read & Nz).
cbn[OPT_MMAP local_arg eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)(strlit "b"))as[b|]eqn:B;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qz2ee.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Fn in Lookup;destruct(_ && _)%bool eqn:Sh;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(shaped_one inp (eq_sym Shape))as[u ->].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:divisor_nonzero en(strlit "d")).
{ exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
unfold en;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read. }
exact(digit_wrapper_region en mid ws u (n2w 8) addr ret Mc Ws eq_refl eq_refl D (N.le_refl _) Room (long_divider_workspace en ws addr Mc Ws Room)Run).
Qed.
End Qzce1.

Module Qzce2.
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

Import Qz1e0 Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qz2ef Qz1d6 Qz96 Qzcdd Qzcde Qz7a5 Qzcdf Qz1df Qz8e.
Import Qzce0 Qzce1 Qzcb4 Qzcbf Qz30f.
Lemma validator_division_frame {F}(start en:state 64 F)ws:
mapped start ->reached Qz15.entry_call start header_body en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->header_digit_words en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached header_body en p call ->FLOOKUP(globals call)workspace_key=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked header_body en p call (path_code _ _ (proj1 M) _ _ Root) eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(validator_digit_caller true start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
assert(S:exists num,p=pack_call num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_ <-];exact(pack_frame_at_caller num start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
- assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qz2ee.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(validator_digit_caller false start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
subst p;destruct Here as[_ <-];exact(packed_wrapper_at_caller start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
Qed.
End Qzce2.

Module Qzce3.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzcc1 Qzce2.
Theorem initialized_validated_block_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists out hdr,reached Qz15.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_block_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & out & hdr & ws & Root & W & Visit & Next & Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(validator_division_frame start en ws M Root W))]].
Qed.
End Qzce3.

Module Qzce4.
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
Import Qzaf Qzcaf Qzc9b Qzc98 Qz50a Qz24e Qz2e3 Qzc81 Qzcae Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e.
Theorem environment_crosses_execute:system_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition environment_marker(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f [panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem environment_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start environment_setup s ->lower<=clock s ->guest_arenas s.
Proof. intros M B Prior Saved At Cut;eapply(paired_source_arena environment_marker start s environment_setup lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qzce4.

Module Qzce5.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qz382 Qzff Qz383.
Theorem initialized_execute_suffix_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists t hdr,reached Qz15.entry_call start execute_suffix t /\reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_validated_block_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Site & Next & (floor & Ptr & Low & High) & Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & _);destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg).
exists t,hdr;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))]. }
apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _)).
- rewrite <-(f_equal snd Mg:globals last=globals t);exact(run_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms) eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia.
Qed.
End Qzce5.

Module Qzce6.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3c8 Qzc0 Qz1ce Qz112.

Import Qz3cf Qzb0 Qz9b Qz19b Qz1a0 Qz5c8 Qz197.
Import Qz844 Qz7d8 Qz3c6 Qz7d3 Qz7d5 Qz432 Qz382 Qz381 Qzff Qz383 Qz5ca.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition block_factory_name k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition block_factory_floor:=add_arena_routine table_floor_env(strlit "lst_new").
Lemma block_factory_floor_sound {F} low:@credit_env(allocated_through low) F block_factory_floor.
Proof. exact(@extend_credit_env _ (unrelated_heap_floor low) F table_floor_env (strlit "lst_new") (table_floor_env_sound low)). Qed.
Lemma block_factory_frame {F}k(s t:state 64 F)args pc ls sh ret low frame:
mapped s ->Qz1d0.entry_call s(block_factory_name k)args pc ls sh ->allocated_through low(globals s) ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->allocated_through low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs & Args & L & Tick);rewrite(proj1 M)in L.
split.
- apply(block_factory_floor_sound low (block_factory_name k) ltac:(destruct k;vm_compute;reflexivity) vs pc ls sh L (dec_clock s) t ret M Floor Run).
- destruct Floor as(hp & Heap & Lo & Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+ rewrite(allocating_call_memory _ _ _ _ (dec_clock s) t ret L (proj1 M) Run);exact Held.
+ destruct(fresh_constructor_entry ListHeader s args pc ls sh (proj1 M) Call)as(-> & cap & Cap).
exact(fresh_list_frames_heap (set_locals ls(dec_clock s)) t hp cap ret frame (proj1 M) Heap Hi Cap Run Below Held).
+ destruct(fresh_constructor_entry HashTableHeader s args pc ls sh (proj1 M) Call)as(-> & key & cap & Key & Cap).
exact(fresh_table_frames_heap (set_locals ls(dec_clock s)) t hp key cap ret frame (proj1 M) Heap Hi Key Cap Run Below Held).
Qed.
End Qzce6.

Module Qzce7.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz1d4 Qz3bb Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3c8 Qzc0 Qz1ce Qz112.

Import Qz3cf Qzb0 Qz9b Qz19b Qz1a0 Qz5c8 Qz197.
Import Qzce6 Qza02 Qz3c6 Qz432 ProtectedGlobal Qz258.
Definition prior_words (low:N) (m:word_heap):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low; holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition block_output_layout {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals s) /\sponge_block_table s hdr.
Lemma block_factory_globals {F}k(s t:state 64 F)args pc ls sh ret:
code s=guest_table ->Qz1d0.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall key,key=strlit "bo" \/ key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C (vs & _ & L & _) Run key K;rewrite C in L.
refine(preserves_key_sound key 4 (block_factory_name k) _ vs pc ls sh L (set_locals ls(dec_clock s)) t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma factory_output_layout {F} k(s t:state 64 F)args pc ls sh ret hdr bo:
mapped s ->block_output_layout s hdr bo ->Qz1d0.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->block_output_layout t hdr bo.
Proof.
intros M (Bo & Low & Floor & Tab) Call Run.
destruct(block_factory_frame k s t args pc ls sh ret (w2n bo+88) (prior_words (w2n bo+88)(memory s)) M Call Floor ltac:(auto) ltac:(intros a A;reflexivity) Run)as(Ft & Mem).
pose proof(block_factory_globals k s t args pc ls sh ret (proj1 M) Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(sponge_block_table_frame s t hdr hdr Tab (N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma output_store_layout {F}(s t:state 64 F)hdr bo off value:
mapped s ->block_output_layout s hdr bo ->off<88 ->evaluate(Store(gas_addr(strlit "bo")off)value,s)=(None,t) ->block_output_layout t hdr bo.
Proof.
intros M (Bo & Low & Floor & Tab) Off Run;destruct Floor as(hp & H & End & Cap).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold allocated_through;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(store_above s t (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End Qzce7.

Module Qzce8.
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
Import Qzce6 Qzce7 Qz2be Qzcaf.
Definition bal_initialization_site:=checked_suffix "bal_init" output_tail.
Definition output_table_route(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->block_output_layout s hdr bo ->reached p s sysbody sys ->
exists t,reached p s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\block_output_layout t hdr bo.
Lemma output_route_stop:output_table_route bal_initialization_site.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma output_route_store off value q:off<88 ->output_table_route q ->output_table_route(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) (Store(gas_addr(strlit "bo")off)value) _ _ _ (proj1 M) eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo (mapped_preserved _ _ _ _ E M)(output_store_layout _ _ _ _ _ _ M Layout Small E) Tail)as(t & At & Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma output_route_factory k key sh args q:outside_system(block_factory_name k)=true ->output_table_route q ->
output_table_route(DecCall key sh (block_factory_name k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);discriminate.
- lazymatch goal with C:Qz1d0.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(factory_output_layout k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(mapped_preserved _ _ _ _ E M)as Map; lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t & At & Rest) end end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem output_crosses_factories:output_table_route output_tail.
Proof. repeat first[apply output_route_stop|apply output_route_store;[vm_compute;reflexivity|]|apply(output_route_factory BlockAllocate);[reflexivity|]|apply(output_route_factory BlockList);[reflexivity|]]. Qed.
End Qzce8.

Module Qzce9.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Theorem initialized_execute_body_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists en hdr,reached Qz15.entry_call start block_body en /\reached block_body en (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals en) /\sponge_block_table en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_execute_suffix_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Visit & Next & T).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qzce9.

Module Qzcea.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qza02.
Import Qz2be Qzc96 Qz2bb Qzb0d Qzaf Qz428.
Theorem initialize_output_table {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->sponge_block_table s hdr ->
evaluate(allocate_output,s)=(None,a) ->evaluate(clear_output,a)=(None,t) ->
let next:=heap_next hp(n2w 88) in
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\sponge_block_table t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B & Pa & Oa & Room).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Ma.
destruct(allocate_global_layout s a (strlit "bo") 88 hp (proj1 M)(proj1 P)(proj1(proj2 O)) ltac:(vm_compute;reflexivity) Alloc)as(_ & _ & _ & G).
pose proof(allocation_memory s a(strlit "bo")88 (proj1 M) Alloc)as Mem.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & rt & rv & mid & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity) eq_refl (proj1 Ma) L (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next hp(n2w 88)));lia) Body)as(Globals & Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold arena_pointers;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(sponge_block_table_frame s (set_locals(locals a)mid) hdr hdr T (N.le_refl _)).
+ change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+ rewrite(proj2(mapped_preserved _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+ intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End Qzcea.

Module Qzceb.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce9 Qzcea Qz2be Qzc96 Qzce4 Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e.
Theorem initialized_cleared_block_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists t hdr bo hp fp sp,reached Qz15.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached Qz15.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End Qzceb.

Module Qzcec.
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

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c Qz820.
Import Qz847 Qz12c Qz1bd.

Import Qz2c1 Qzc4 Qz257 Qz845 Qz846.
Import Qz84a.
Import Qz84b.
Import Qz848 Qz849.
Import Qz81f Qz819.
Record field_allocation:= { field_spec:record_table; field_start:word 64; field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F) base (lo hi:word 64) plan:Prop:=
match plan with
|[]=>w2n lo<=w2n hi
|f::more=>w2n lo<=w2n(field_start f) /\stored_record_table s base(field_start f)(field_limit f)(field_spec f) /\
w2n(field_limit f)<=w2n hi /\allocated_fields s base(field_limit f)hi more end.
End Qzcec.

Module Qzced.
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
Import Qz2c1 Qz84d Qzd Qzb0 Qzf Qz1a0 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition builder_buffer_tail:prog 64:=Seq(allocated_global "bal_key_buf"(panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma builder_buffer_result {F}(s t:state 64 F) hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(builder_buffer_tail,s)=(Some(panSem.Return ret),t) ->
let stop:=heap_next hp(n2w 64) in heap_ptr_at t stop /\w2n hp+64<=w2n stop<=w2n heap_limit /\
aligned 3 stop /\memory t=memory s /\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold builder_buffer_tail in Run;destruct(returning_sequence(allocated_global "bal_key_buf" _) _ s t ret eq_refl Run) as(u & A & Tail).
destruct(returning_sequence(Assign Global(strlit "bal_index")(panLang.Const(n2w 0))) _ u t ret eq_refl Tail) as(z & Assign & End).
rewrite evaluate_eqn in Assign;cbn [evaluate_body eval] in Assign;destruct(is_valid_value _ _ _ _) in Assign;[injection Assign as <-|discriminate Assign].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
unfold allocated_global in A;rewrite evaluate_eqn in A;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)]) as[[p [ls rt]]|] eqn:L;[|discriminate A].
destruct(clock s=?0) eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s))) as[[r|]fin] eqn:Body;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(heap_alloc_return en fin (n2w 64) v C eq_refl Body) as(h & Hp & Room & Bound & -> & Mem & Gl).
change(heap_ptr_at s h) in Hp;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(HP:heap_ptr_at fin(heap_next hp(n2w 64))) by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP ((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim) Bound)|split;[unfold heap_next;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP ((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzced.

Module Qzcee.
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

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz525 Qz81f.


Import Qzcec Qz848 Qz849 Qz89e Qz847 Qz3d0 Qzaf.
Import Qz83c Qz5ca.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Definition global_table_constructor name size half:prog 64:=
Call(Some(Some(Global,name),None))(strlit "htab_new")(constructor_operands size half).
Lemma global_table_created {F}(s t:state 64 F) name hp size stride half:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
name<>strlit "heap_ptr" ->table_constructor_ok size stride half=true ->
evaluate(global_table_constructor name size half,s)=(None,t) ->
FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,created_table t hp stop size stride) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold global_table_constructor in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body constructor_operands extra.OPT_MMAP eval] in Run.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn [length map combine option.OPTION_BIND] in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0) eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st) in Run end.
destruct(evaluate(builder_new_body,en)) as[[r|]fin] eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _) in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
injection Run as <-.
destruct(returned_record_constructor en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body) as(-> & stop & Ptr & A & Bounds & Tab).
split;[cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+ unfold heap_ptr_at;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+ split;[exact A|split;[exact Bounds|]].
eapply empty_owned_frame;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(fresh_table_keeps_cell en fin hp _ a M H Lim B Body).
Qed.
End Qzcee.

Module Qzcef.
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

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz525 Qz81f.


Import Qzcec Qz848 Qz849 Qz89e Qz847 Qz3d0 Qzaf.
Import Qz83c Qz5ca.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Import Qz84d Qz2c1 Qz99 Qzd7.
Import Qzced Qzcee Qz257 Qz846.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with []=>builder_buffer_tail|r::rs=>
Seq(global_table_constructor(builder_name r)(builder_size r)32)(builder_steps rs) end.
Definition builder_rows:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].


Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with []=>true|r::rs=>
negb(bool_decide(builder_name r=strlit "heap_ptr")) &&table_constructor_ok(builder_size r)(builder_stride r)32 &&
forallb(entry_ok(builder_name r)field_constructors)(functions guestAst) &&
keeps_key(builder_name r)field_constructors(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows builder_rows=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=
match rows with []=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\
w2n lo+88<=w2n stop /\empty_owned_table s stop lo(builder_size r)(builder_stride r)no_segments /\
initialized_builder_tables s stop buf rs end.
Theorem builder_sequence_result {F} rows(s t:state 64 F) hp ret:
check_builder_rows rows=true ->mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->
exists buf stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(builder_buffer_result s t hp ret (proj1 M) H Lim Run) as(P & End & A & Mem & Buf).
exists hp,(heap_next hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn [check_builder_rows] in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok] Closed] Keeps] & More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr") by(intro Bad;apply (proj2(bool_decide_spec _)) in Bad;congruence).
destruct(returning_sequence(global_table_constructor(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run) as(u & E & Tail).
destruct(global_table_created s u _ hp _ (builder_stride row)32 M H Low Lim Al Ne Ok E) as(G & (hi & Ptr & A & Room & Created) & Old).
destruct(IH u hi More (mapped_preserved _ _ _ _ E M) Ptr ltac:(lia) ltac:(lia) A Tail) as(buf & stop & Stop & Align & Heap & BufAl & End & Buf & Layout & Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+ exists hi;split;[rewrite(run_keeps_key _ _ Closed (builder_steps rs,u) (proj1(mapped_preserved _ _ _ _ E M)) Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(empty_owned_frame u t hi hi hp _ _ _ Created (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail)) Frame).
+ intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem builder_initialization {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(function_body guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->
exists buf stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf builder_rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(builder_sequence_result builder_rows s t hp ret builder_rows_checked). Qed.
End Qzcef.

Module Qzcf0.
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
Import Qz2c1 Qza16 Qz351 Qzcaa.
Import Qz846 Qz84d Qzce7 Qzce8 Qzcef Qzce4 Qz208 Qzc98 Qzaf Qzcae Qzcad Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e.
Definition beacon_call_site:=checked_suffix "process_unchecked_system_transaction" bal_initialization_site.
Definition bal_call:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:bal_initialization_site=Seq bal_call(Seq panLang.Skip beacon_call_site).
Proof. reflexivity. Qed.
Lemma bal_site_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start bal_initialization_site s ->lower<=clock s ->guest_arenas s.
Proof. intros M B Prior Saved At Cut;eapply(paired_source_arena (before_call "bal_init") start s bal_initialization_site lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma returning_bal_table {F}(s t:state 64 F)hdr bo:
mapped s ->guest_arenas s ->block_output_layout s hdr bo ->evaluate(bal_call,s)=(None,t) ->block_output_layout t hdr bo.
Proof.
intros M (hp & fp & sp & P & O) (Bo & Low & (floor & Ptr & End & Hi) & Tab) Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(builder_initialization en mid hp rv M (proj1 P)(proj1 O) Hi (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)as(buf & stop & Stop & Al & Lo & _ & Space & _ & _ & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,en) (proj1 M) _ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(sponge_block_table_frame s (set_locals(locals s)mid) hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qzcf0.

Module Qzcf1.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce9 Qzcea Qz2be Qzce4 Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e.
Import Qz2bb Qzd9 Qz2bd Qz318 Qz96 Qz9b Qzc96 Qz1bd.
Import alignment.
Lemma output_request_count_zero {F} (s t:state 64 F) bo:
code s=guest_table ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->
evaluate(clear_output,s)=(None,t) ->
gas_cell t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
destruct(clear_word_call s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look A Room Body) as (G & _).
unfold lookup_code in Look;rewrite C,memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(zeroed_word_range 88 st mid bo ret ltac:(vm_compute;reflexivity) eq_refl eq_refl eq_refl A Room Body) as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.


Theorem initialized_request_count_zero input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists t hdr bo hp fp sp,reached Qz15.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\leaf_table_slot t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached Qz15.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(heap_next bo(n2w 88)));lia).
assert(Z:gas_cell t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(allocate_output,s)=(None,?allocated),Clear:evaluate(clear_output,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(output_request_count_zero allocated t bo (proj1(mapped_preserved _ _ _ _ A Ms)) G Al Range Clear)end. }
assert(Word:leaf_table_slot t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;lia).
apply heap_word_access;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End Qzcf1.

Module Qzcf2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzb Qza0 Qz1d1 Qz1d0 Qzb0 Qzf Qz1dd Qz9a8 Qz2c1 Qz9aa Qz9cb Qz1e3 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import Qzb00 Qz9d8 Qza27 Qz9b Qz508 Qz432 Qz1a0 Qz30f Qz1dd.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Example account_heap_checked:tx_heap_env(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst guest_table tx_heap_env.
End Qzcf2.

Module Qzcf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz81e Qz83c Qz3d0 Qz9ab Qz9ca Qz1dd Qzaf.
Import Qza03 Qza02.
Lemma block_read_owner_frame {F}(s t:state 64 F)base bs tab:
block_read_layout s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->block_read_layout t base bs tab.
Proof.
intros(Bs & Slot & B & Gap & TEnd & Shape) Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Same;[exact(proj2 Slot)|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Ready & Count & Twice & Min & Ak & An & Ao & End)].
+ left;apply(empty_header_transport s t base base tab _ _ _ Empty (N.le_refl _) Dom).
intros off O;unfold gas_cell;rewrite Same;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia].
+ right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Low & High).
pose proof Ready as ((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
destruct Member as[(-> & _)|[(-> & _)|[(-> & _)|(-> & _)]]];lia.
Qed.
End Qzcf3.

Module Qzcf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza03.
Import Qz83c.
Lemma block_read_layout_larger {F}(s:state 64 F)hp next bs tab:block_read_layout s hp bs tab ->w2n hp<=w2n next ->block_read_layout s next bs tab.
Proof.
intros(B & Slot & Low & Gap & Fit & [Empty|Live]) H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(empty_owned_frame s s hp next tab 20 24 no_segments Empty H eq_refl);auto.
- right;destruct Live as(ks & ns & ord & half & pos & n & Ready & Lim & Count & Min & Ak & An & Ao & Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Qzcf4.

Module Qzcf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz432.
Import Qz257 Qzafe Qza03 Qzcf3 Qzcf4 Qzc81 Qz382.
Theorem optional_return_block_slice {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp limit bs tab,heap_ptr_at z hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout z limit bs tab ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\block_read_layout t limit bs tab.
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(block_read_layout u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
apply(block_read_owner_frame b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia].
exact(run_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End Qzcf5.

Module Qzcf6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz432.
Import Qz257 Qzafe Qza03 Qzcf3 Qzcf4 Qzc81 Qz382.
Import Qzb1b.
Theorem optional_return_memory_frame {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,heap_ptr_at z hp ->w2n hp<=w2n heap_limit ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z /\be t=be z /\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End Qzcf6.

Module Qzcf7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzb Qza0 Qz1d1 Qz1d0 Qzb0 Qzf Qz1dd Qz9a8 Qz2c1 Qz9aa Qz9cb Qz1e3 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import Qzb00 Qz9d8 Qza27 Qz9b Qz508 Qz432 Qz1a0 Qz30f Qz1dd.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Import Qzcf2 Qzcf5 Qza03.
Local Opaque guestAst guest_table tx_heap_env.
Import Qzcf6.
Lemma ext_return_code_memory {F} root (start ex ef:state 64 F) target ev:
reached root start ext ex ->code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\reached root start opttail after /\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup /\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
has_word lookup(strlit "addr")target /\state_frame ef=state_frame codefin /\
(forall low,mapped ex ->allocated_through low(globals ex) ->allocated_through low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->
code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & acc & endget & endext & A & L & GetAt & Get & Post & Tail & ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in * end.
assert(B:has_word get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(function_body guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args & pc & ls & rt & v & z & last & Args & Lk & OptAt & Body & _).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in * end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(after & Mark & OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
assert(Ac:has_word caller(strlit "addr")target)by(unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual & f & locs & sh & cv & fin & lastc & Ar & Look & CodeAt & Code & TailAt & TailEnd & TailExit).
assert(Cc:code caller=guest_table)by(change(code endget=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller (panLang.Load One(panLang.Op asm.Add [Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as <-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(direct_return_frame _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(tx_heap_env_sound low (strlit "get_account") account_heap_checked _ _ _ _ FirstLookup (dec_clock ex) endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(optional_return_block_slice get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(optional_return_memory_frame get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(code_row_from_account_return get endget hp acc M H Fit Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry owner tab stop O T Row).
Qed.
End Qzcf7.

Module Qzcf8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzb Qza0 Qz1d1 Qz1d0 Qzb0 Qzf Qz1dd Qz9a8 Qz2c1 Qz9aa Qz9cb Qz1e3 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz432 Qzcf2 Qz9d8 Qz9b Qz1a0 Qz9e8 Qz5e2 Qz15 Qz350 Qz351 Qz1d6 Qz4b6 Qz34e Qz822 Qz8a.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qza03.

Import Qzcf7.
Theorem reached_system_code_memory {F}(start wrapper:state 64 F):
code start=guest_table ->reached Qz15.entry_call start system_route wrapper ->
exists sys mid ex ef target ev mark after,
reached Qz15.entry_call start system_body sys /\follows_route(seq_second::binding_tail::path_after_ext)system_body sys system_route wrapper /\evaluate(Qz9aa.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
reached system_body sys (after_account_mark(function_body guestFn_get_account_optional)) after /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result /\
exists lookup codefin cv,reached system_body sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
(exists ready,reached system_body sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\state_frame ready=state_frame codefin) /\
(forall low,mapped ex ->allocated_through low (globals ex) ->allocated_through low (globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros C Site;destruct(recover_route _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::path_after_ext)
(Seq Qz9aa.fresh_tx_call system_after_new)sys system_route wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_root system_body sys) First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)
mid system_ext_tail z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof E as EntryCall;destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached system_body sys (function_body guestFn_ext_code_of) entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(ext_return_code_memory _ entry entry fin target v (reached_root _ _) Cm eq_refl E)as(mark & after & result & suffixVal & lookup & codefin & cv & K & Same & Mark & LocalSuffix & Tail & LookupVisit & CodeRun & CodeKey & ExitFrame & Credit & Slice & Memory & Carry);
pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(function_body guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin)) in E;
pose proof(inner_exit_after_outer _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(lexical_clock _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End Qzcf8.

Module Qzcf9.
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
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Definition beacon_call:=match beacon_call_site with Seq p _=>p|_=>panLang.Skip end.
Definition after_beacon:=match beacon_call_site with Seq _ p=>p|_=>panLang.Skip end.
Definition beacon_args:=match beacon_call with panLang.Call _ _ args=>args|_=>[] end.
Example beacon_call_shape:beacon_call_site=Seq beacon_call after_beacon /\beacon_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")beacon_args.
Proof. split;reflexivity. Qed.
Lemma system_body_same_entry {F}(s t:state 64 F):code s=guest_table ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & H)|(p & u & E & Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(excluded_reach _ _ (proj1 header_excludes_system) q st _ _ (child_code _ _ _ _ C E) eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition after_beacon_return {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\
memory t=memory mid /\globals t=globals mid /\reached after_beacon t sysbody sys.
Theorem beacon_system_entry {F}(b sys:state 64 F):mapped b ->reached beacon_call_site b sysbody sys ->
exists en,reached beacon_call_site b sysbody en /\globals en=globals b /\memory en=memory b /\memaddrs en=memaddrs b /\(en=sys \/after_beacon_return en sys).
Proof.
intros M R;destruct beacon_call_shape as(S & A);rewrite S in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)]]].
- match goal with H:evaluate(beacon_call,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End Qzcf9.

Module Qzcfa.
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
Import Qzcf9 Qzcf0 Qza1 Qza2 Qz2e3.
Definition history_call_site:=checked_suffix "process_unchecked_system_transaction" after_beacon.
Definition choose_history_hash:=match after_beacon with Dec _ _ _ (Seq g _)=>g|_=>panLang.Skip end.
Definition history_hash_init:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:
after_beacon=Dec(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site) /\
excludes_site system_body_marker outside_system choose_history_hash=true /\read_only no_reads choose_history_hash=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma history_table_path {F}(s sys:state 64 F):mapped s ->reached after_beacon s sysbody sys ->
exists at_history,reached after_beacon s history_call_site at_history /\reached history_call_site at_history sysbody sys /\
memory at_history=memory s /\globals at_history=globals s /\memaddrs at_history=memaddrs s /\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S & No & Read);rewrite S in R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & E & Rest)];[discriminate Bad|];inversion E;subst.
destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(q & t & E2 & Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) choose_history_hash (set_var(strlit "lasth")val s) _ _ (proj1 M) No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(choose_history_hash,_)=(None,_) |- _=>pose proof(read_only_sound _ (@no_reads_sound F) _ Read (set_var(strlit "lasth")val s) _ _ (proj1 M) H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom & _ & Byte & _)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End Qzcfa.

Module Qzcfb.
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
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcf9 Qzcfa Qza0.
Definition after_system_return {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\state_frame t=state_frame mid /\clock t=clock mid /\reached (Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t /\reached tail t sysbody sys.
Theorem direct_system_entry {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en /\state_frame en=state_frame b /\(en=sys \/after_system_return args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached (Seq call q) b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition history_call:=match history_call_site with Seq p _=>p|_=>panLang.Skip end.
Definition after_history:=match history_call_site with Seq _ q=>q|_=>panLang.Skip end.
Definition history_args:=match history_call with panLang.Call _ _ args=>args|_=>[] end.
End Qzcfb.

Module Qzcfc.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Theorem initialized_beacon_call_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists b hdr bo,reached Qz15.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_cleared_block_output input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & At & From & Bo & Low & Room & P & O & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(output_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End Qzcfc.

Module Qzcfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz459 Qze Qz1d0 Qz1dd Qzd Qzf Qz1e3 Qz5d2 Qz5d1 Qz5d3 Qz248 Qz15 Qz45f Qz1e Qz1e2 Qz822 Qza0 Qz2c4 Qz20e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz9d4 Qz9e1 Qz9d1.
Local Abbreviation site:=block_creation.
Example block_before_fork_check:forallb(excluded_entry block_allocation_mark fork_startup)(functions guestAst)=true /\
init_spine block_allocation_mark fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\block_allocation_mark site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_creation_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start site s ->
exists u v ret last,reached Qz15.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last site s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main site s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz15.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal (@globals 64 F) Frame)|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qz257 Qz30a Qz9d4 Qz9d1 Qz5d1 Qzd Qzf Qz15 Qz1e Qz1d0 Qz248 Qz5d8 Qz5d7 Qz307 Qz5d6 Qz5d5 Qz5d4 Qz306 Qz30f Qz30c Qz308 ProtectedGlobal Qz9b Qz432.
Example block_target_heap_checks:
forallb(excluded_entry block_allocation_mark Qz5d5.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine post_fork=true /\check_marks [] post_fork=true /\writes_other_heap post_fork=true /\
forallb(fun k=>keeps_key k after_fork_routine post_fork)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_creation_target {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start site s ->
List.In key system_target_globals ->allocated_target key s.
Proof.
intros M B At Member;destruct(block_creation_after_fork start s (proj1 M) At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(returned_fork_target start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct block_target_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C ((proj1(forallb_forall _ _))All key Member) Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(runtime_heap_floor post_fork last (w2n ptr+24) C _ block_allocation_mark Table Marks Pure _ _ _ Post (proj2(proj2(proj2 block_before_fork_check)))).
+ intros p u args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(allocated_through(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End Qzcfd.

Module Qzcfe.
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

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz2c1 Qzc4 Qz849 Qz257 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820 Qz12c.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311 Qz1d1 Qz428 Qzaf Qzed.

Import Qz9e2 Qz9fa Qz9e1 Qz9af Qz45e Qz2ef Qz4b6 Qz432.
Import Qz9fb Qzc2c Qz7a5.
Import Qzcfd Qz9d1 Qz5d1 Qz9d5.
Definition target_functions key:=forallb(Qz257.entry_ok key after_fork_routine)(functions guestAst).
Example target_functions_all:forallb target_functions system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_fields key:=keeps_key key after_fork_routine block_state_fields.
Example target_fields_all:forallb target_fields system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_attempt key:=keeps_key key after_fork_routine initialized_attempt_tail.
Example target_attempt_all:forallb target_attempt system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_not_bs key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb target_not_bs system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_not_heap key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb target_not_heap system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Lemma negb_target_neq a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qz257.entry_ok functions keeps_key after_fork_routine block_state_fields initialized_attempt_tail system_target_globals.
Lemma system_target_frames key:List.In key system_target_globals ->
forallb(Qz257.entry_ok key after_fork_routine)(functions guestAst)=true /\
keeps_key key after_fork_routine block_state_fields=true /\keeps_key key after_fork_routine initialized_attempt_tail=true /\
key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall target_functions system_target_globals)) target_functions_all key Member)|split;[exact((proj1(forallb_forall target_fields system_target_globals)) target_fields_all key Member)|split;[exact((proj1(forallb_forall target_attempt system_target_globals)) target_attempt_all key Member)|split;[exact(negb_target_neq key(strlit "bs") ((proj1(forallb_forall target_not_bs system_target_globals)) target_not_bs_all key Member))|exact(negb_target_neq key(strlit "heap_ptr") ((proj1(forallb_forall target_not_heap system_target_globals)) target_not_heap_all key Member))]]]].
Qed.
Lemma other_global_alloc_key (gs:fmap varname(v 64))key (hp bs:word 64):
key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End Qzcfe.

Module Qzcff.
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

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz2c1 Qzc4 Qz849 Qz257 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820 Qz12c.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311 Qz1d1 Qz428 Qzaf Qzed.

Import Qz9e2 Qz9fa Qz9e1 Qz9af Qz45e Qz2ef Qz4b6 Qz432.
Import Qz9fb Qzc2c Qz7a5.
Import Qzcfd Qz9d1 Qz5d1 Qz9d5.
Import Qzcfe.
Definition older_system_target {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qz257.entry_ok after_fork_routine forallb.
Theorem state_init_after_system_target {F}(start s t:state 64 F) ret key:
mapped start ->base_addr start=n2w sourceBase ->List.In key system_target_globals ->reached Qz15.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->older_system_target t key.
Proof.
intros M Base Member Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_creation_target start u key M Base Visit Member)as(ptr & W & Low & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(system_target_frames key Member)as(Stable & Kept & _ & NB & NH).
exists bs,ptr;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(run_keeps_key _ _ Stable (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) Kept _ _ Init);cbn[snd];rewrite G,(other_global_alloc_key _ _ _ _ NB NH);exact W.
Qed.
End Qzcff.
